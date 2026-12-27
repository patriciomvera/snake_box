import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s25347 : Store4 := (node (node (node (node (node (node (lf 1161938600137375748) (lf 6862945483724127797272) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 132504104607913) (lf 139651399532616) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510223433) (lf 7231979437793722482700) (lf 6510223433) (lf 6510223433)) (lf 132507192074449)) (node (node (lf 11476770955) (lf 9298059816646293913624) (lf 11476770955) (lf 11476770955)) (node (lf 34638710399003) (lf 9371810782835944980538) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510288969) (lf 12617908284) (lf 6510288969) (lf 6510288969)) (lf 136905775554745)) (node (node (lf 1253401) (lf 9298167911833444024360) (lf 1253401) (lf 1253401)) (node (lf 12953575609) (lf 9371873840927309676616) (lf 12953575609) (lf 12953575609)) (lf 7047258181) (lf 3375377)) (node (node (lf 31338833174565) (lf 123158187999296) (lf 31338833174565) (lf 31338833174565)) (node (lf 15772278987) (lf 1826992) (lf 15772278987) (lf 15772278987)) (lf 16846282987) (lf 3342667))) (node (node (node (lf 4630814725) (lf 109961363914776) (lf 4630814725) (lf 4630814725)) (node (lf 34638441930803) (lf 136353669906516) (lf 34638441930803) (lf 34638441930803)) (node (lf 1080987069898670280) (lf 103363622961166) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16443662515)) (node (node (lf 13758734477) (lf 8855446045267516456984) (lf 13758734477) (lf 13758734477)) (node (lf 1548349) (lf 9371873833230728282170) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 107764488110136) (lf 761931) (lf 761931)) (lf 17114833147)) (node (node (lf 221195) (lf 113261241024556) (lf 221195) (lf 221195)) (node (lf 125908377215173) (lf 9371954907919625748556) (lf 125908377215173) (lf 125908377215173)) (lf 7047274567) (lf 3522841)) (node (node (lf 128104984289417) (lf 139651802185806) (lf 128104984289417) (lf 128104984289417)) (node (lf 114912724082885) (lf 6124958618387998687240) (lf 114912724082885) (lf 114912724082885)) (lf 139104396091627) (lf 3318163))) (node (node (node (lf 9597689991) (lf 131951596797976) (lf 9597689991) (lf 9597689991)) (node (lf 9076653869361651925142) (lf 9297996782744185028662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1098997070630109380) (lf 6789167521225479897124) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 136905641205973)) (node (node (lf 149538950201352) (lf 139649252048936) (lf 149538950201352) (lf 149538950201352)) (node (lf 16980123837) (lf 8855337980866691924032) (lf 16980123837) (lf 16980123837)) (node (lf 1663131) (lf 9002947964452679057476) (lf 1663131) (lf 1663131)) (lf 114852565098911132447113276)) (node (node (lf 1812127759) (lf 1572928) (lf 1812127759) (lf 1812127759)) (node (lf 15503843527) (lf 9298239993616737894484) (lf 15503843527) (lf 15503843527)) (lf 66528037642313) (lf 3195187)) (node (node (lf 33538124898341) (lf 116560447045686) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322920481182758551566) (lf 129751499767816) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 9298240007368016167084) (lf 3162479))) (node (node (node (lf 4899282953) (lf 7600896311467144855576) (lf 4899282953) (lf 4899282953)) (node (lf 106115288719513) (lf 9298086854736732602422) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777863) (lf 9003083054849314373668) (lf 1777863) (lf 1777863)) (lf 16712130743)) (node (node (lf 14295441557) (lf 9297978760649094119464) (lf 14295441557) (lf 14295441557)) (node (lf 140200686117047) (lf 9298113881832055013440) (lf 140200686117047) (lf 140200686117047)) (lf 193520556802128) (lf 140204578824383)) (node (node (lf 94569275629700) (lf 131953610063926) (lf 94569275629700) (lf 94569275629700)) (node (lf 110514274869385) (lf 1004406080392364044) (lf 110514274869385) (lf 110514274869385)) (lf 136905372803273) (lf 3522881)) (node (node (lf 97318390243469) (lf 109964048269376) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535523156041) (lf 792727002301153292) (lf 44535523156041) (lf 44535523156041)) (lf 140203773485263) (lf 3187075)))) (node (node (node (node (lf 1138823) (lf 9150341748868272947224) (lf 1138823) (lf 1138823)) (node (lf 131954281685160) (lf 131955086458956) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573325) (lf 9002893890470824935436) (lf 123709085573325) (lf 123709085573325)) (lf 132507057856689)) (node (node (lf 13624270987) (lf 8855355973274968883224) (lf 13624270987) (lf 13624270987)) (node (lf 138001528627387) (lf 9298059835337991585850) (lf 138001528627387) (lf 138001528627387)) (node (lf 5973286937) (lf 13960085584) (lf 5973286937) (lf 5973286937)) (lf 1121531563521933496)) (node (node (lf 10330573028832560988180) (lf 9372080988917983051816) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 12953526449) (lf 9371900862525073948744) (lf 12953526449) (lf 12953526449)) (lf 15906709733) (lf 3522833)) (node (node (lf 57727112241161) (lf 139650862661696) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928551710789) (lf 14161576004) (lf 59928551710789) (lf 59928551710789)) (lf 15772246187) (lf 3408207))) (node (node (node (lf 13221568645) (lf 131951596797976) (lf 13221568645) (lf 13221568645)) (node (lf 105015777091763) (lf 136354475212896) (lf 105015777091763) (lf 105015777091763)) (node (lf 679955) (lf 129751902421006) (lf 679955) (lf 679955)) (lf 2007157)) (node (node (lf 122887) (lf 9298239960631389061144) (lf 122887) (lf 122887)) (node (lf 68723839311917) (lf 9371900854828492554298) (lf 68723839311917) (lf 68723839311917)) (node (lf 1007699) (lf 129754720993336) (lf 1007699) (lf 1007699)) (lf 17114816755)) (node (node (lf 1532059) (lf 138550008840236) (lf 1532059) (lf 1532059)) (node (lf 1026937276964864197) (lf 9298276018015710412876) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16577798375) (lf 3473695)) (node (node (lf 8560118009301034123400) (lf 139652204838996) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306155323589) (lf 90169080578056) (lf 130306155323589) (lf 130306155323589)) (lf 139104127639725) (lf 3473761))) (node (node (node (lf 10134610055) (lf 6863008534118911098904) (lf 10134610055) (lf 10134610055)) (node (lf 1515577) (lf 8855301946572114755638) (lf 1515577) (lf 1515577)) (node (lf 729171) (lf 93469494558756) (lf 729171) (lf 729171)) (lf 1117027414004498644)) (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (node (lf 4362592315) (lf 7600977398250670227520) (lf 4362592315) (lf 4362592315)) (node (lf 6510321741) (lf 127557308317776) (lf 6510321741) (lf 6510321741)) (lf 139105000128748)) (node (node (lf 157234323734542) (lf 1736788) (lf 157234323734542) (lf 157234323734542)) (node (lf 1646665) (lf 9372081013107238862932) (lf 1646665) (lf 1646665)) (lf 108807456308923179341512744) (lf 3359035)) (node (node (lf 59927477723179) (lf 138550679928886) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858300559) (lf 792714907673067532) (lf 114912858300559) (lf 114912858300559)) (lf 1957999) (lf 3408241))) (node (node (node (lf 110512261243017) (lf 9297996766251510611992) (lf 110512261243017) (lf 110512261243017)) (node (lf 136901614297241) (lf 9371900852629469298742) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023635) (lf 1062946280492073002) (lf 2023635) (lf 2023635)) (lf 17114783927)) (node (node (lf 1237015) (lf 7379562412976084877352) (lf 1237015) (lf 1237015)) (node (lf 139650863194298) (lf 9372026958916594040896) (lf 139650863194298) (lf 139650863194298)) (lf 942183) (lf 1148555359906676926)) (node (node (lf 125355869642884) (lf 109963645616186) (lf 125355869642884) (lf 125355869642884)) (node (lf 7969930299079227113608) (lf 14966423564) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9150666052579048063176) (lf 3260741)) (node (node (lf 130304007577741) (lf 123158187999296) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 8707628891700623392780) (lf 53331750412361) (lf 53331750412361)) (lf 1144046262788374734) (lf 3416479)))) (node (node (node (node (lf 872488965) (lf 7379472332187444281368) (lf 872488965) (lf 872488965)) (node (lf 1378164162030886930) (lf 116562057658446) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 132506252353743) (lf 129751768203276) (lf 132506252353743) (lf 132506252353743)) (lf 1085498367919587504)) (node (node (lf 5167489029) (lf 7822347312344609701912) (lf 5167489029) (lf 5167489029)) (node (lf 105015911211163) (lf 8855355991966666555450) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711885013) (lf 16376004724) (lf 16711885013) (lf 16711885013)) (lf 1121530463204868280)) (node (node (lf 12416393365) (lf 113261241024556) (lf 12416393365) (lf 12416393365)) (node (lf 55531042086981) (lf 9298276015816687157320) (lf 55531042086981) (lf 55531042086981)) (lf 16443613413) (lf 3277077)) (node (node (lf 128104447402149) (lf 139651399532616) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162573) (lf 15570985064) (lf 59928820162573) (lf 59928820162573)) (lf 62129722712141) (lf 3375445))) (node (node (node (lf 11074183301) (lf 100065759117336) (lf 11074183301) (lf 11074183301)) (node (lf 101717107859607) (lf 138554572243056) (lf 101717107859607) (lf 101717107859607)) (node (lf 1744981) (lf 101165002326036) (lf 1744981) (lf 1744981)) (lf 68727597867093)) (node (node (lf 13825597578) (lf 9372080980121890029592) (lf 13825597578) (lf 13825597578)) (node (lf 106115557187757) (lf 9150666026733141884986) (lf 106115557187757) (lf 106115557187757)) (node (lf 1007643) (lf 9002893916859104002108) (lf 1007643) (lf 1007643)) (lf 16846250171)) (node (node (lf 1269901) (lf 9371783753541599313964) (lf 1269901) (lf 1269901)) (node (lf 1026937276964839556) (lf 9150539936938691559502) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 16040911047) (lf 3260709)) (node (node (lf 102815948431499) (lf 138555109113976) (lf 102815948431499) (lf 102815948431499)) (node (lf 1062963875027697804) (lf 11812274184) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 139104396091597) (lf 3162467))) (node (node (node (lf 13356032135) (lf 7822239225953552613400) (lf 13356032135) (lf 13356032135)) (node (lf 31339772715033) (lf 8855337975369133785142) (lf 31339772715033) (lf 31339772715033)) (node (lf 680007) (lf 8707691955289546227748) (lf 680007) (lf 680007)) (lf 8121147507)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (node (lf 8523358271) (lf 9371864829330008408128) (lf 8523358271) (lf 8523358271)) (lf 8389369933) (lf 139104597409980)) (node (node (lf 1843353) (lf 2064508) (lf 1843353) (lf 1843353)) (node (lf 57729796874309) (lf 9372063005305799114848) (lf 57729796874309) (lf 57729796874309)) (lf 136904835915977) (lf 3277117)) (node (node (lf 59926403915789) (lf 112162668904506) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 6272631652368769122316) (lf 131405532717199) (lf 131405532717199)) (lf 69826572574799) (lf 3252619))) (node (node (node (lf 900812294652502150) (lf 7600923333064909127704) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 136901614182553) (lf 9372062982216054931510) (lf 136901614182553) (lf 136901614182553)) (node (lf 1630359) (lf 8707709972986590625834) (lf 1630359) (lf 1630359)) (lf 66528306077753)) (node (node (lf 188423) (lf 9150485872852442087464) (lf 188423) (lf 188423)) (node (lf 35738356260921) (lf 7822338331533634011208) (lf 35738356260921) (lf 35738356260921)) (lf 1925349) (lf 3227907)) (node (node (lf 127005875314855) (lf 123157785346106) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443753096) (lf 1004406082002976804) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9150666052578913616040) (lf 3211591)) (node (node (lf 8707709976289488486564) (lf 139650862661696) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7583965263) (lf 1098975075497836556) (lf 7583965263) (lf 7583965263)) (lf 62129856946281) (lf 3408255)))) (node (node (node (node (lf 2483134469) (lf 1245208) (lf 2483134469) (lf 2483134469)) (node (lf 133053390700723) (lf 138552290541646) (lf 133053390700723) (lf 133053390700723)) (node (lf 132506252353737) (lf 1062946278613024782) (lf 132506252353737) (lf 132506252353737)) (lf 1085497268139327664)) (node (node (lf 13758472331) (lf 9371873814539030609944) (lf 13758472331) (lf 13758472331)) (node (lf 9224227824150620029098) (lf 7822347331036307374138) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101272217) (lf 103366441533496) (lf 15101272217) (lf 15101272217)) (lf 8389615675)) (node (node (lf 14564139161) (lf 100067101294636) (lf 14564139161) (lf 14564139161)) (node (lf 11953940565910847266820) (lf 9298086866831360507980) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16443547813) (lf 3408153)) (node (node (lf 128104984289445) (lf 116562057658446) (lf 128104984289445) (lf 128104984289445)) (node (lf 100344827885064449117683724) (lf 16376291444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 68727060930605) (lf 3359063))) (node (node (node (lf 1006706695) (lf 112160387203096) (lf 1006706695) (lf 1006706695)) (node (lf 135802505322675) (lf 139654889193596) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974726248130400632852) (lf 129752305074196) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905641320661)) (node (node (lf 5435940873) (lf 102265856147496) (lf 5435940873) (lf 5435940873)) (node (lf 139100906021037) (lf 9372080998813587701818) (lf 139100906021037) (lf 139100906021037)) (node (lf 1728715) (lf 129754989428796) (lf 1728715) (lf 1728715)) (lf 14020088513050675347548)) (node (node (lf 1548437) (lf 9150512896649229615148) (lf 1548437) (lf 1548437)) (node (lf 5302181895) (lf 9298239990318203011150) (lf 5302181895) (lf 5302181895)) (lf 9076870068535266164902) (lf 3195179)) (node (node (lf 128654404575370) (lf 105565330604086) (lf 128654404575370) (lf 128654404575370)) (node (lf 61028331806735) (lf 104462731952136) (lf 61028331806735) (lf 61028331806735)) (lf 139104127590573) (lf 3178857))) (node (node (node (lf 1677795333) (lf 9371765728147973521432) (lf 1677795333) (lf 1677795333)) (node (lf 66524816023577) (lf 9371864823832450269238) (lf 66524816023577) (lf 66524816023577)) (node (lf 974871) (lf 8707718976887310499876) (lf 974871) (lf 974871)) (lf 8523800631)) (node (node (lf 1243039678052057092) (lf 6863008542915004121128) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8523341879) (lf 9298086860234290741312) (lf 8523341879) (lf 8523341879)) (lf 1843297) (lf 1720444884832075838)) (node (node (lf 10773348923201055662084) (lf 112162400469046) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 99135164195684672269221896) (lf 14161084424) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132506789388457) (lf 3408193)) (node (node (lf 97318390292621) (lf 131953878499386) (lf 97318390292621) (lf 97318390292621)) (node (lf 8781650092566125297806) (lf 7010501415318493364236) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192090831) (lf 3449251))) (node (node (node (lf 2885787659) (lf 7527172385566955733016) (lf 2885787659) (lf 2885787659)) (node (lf 1116994424628641944) (lf 7822284280641524072506) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 6510288981) (lf 129753781469226) (lf 6510288981) (lf 6510288981)) (lf 113643491687329514818043960)) (node (node (lf 12282175639) (lf 8855364989270316662824) (lf 12282175639) (lf 12282175639)) (node (lf 175926223028280) (lf 7822347338732888768584) (lf 175926223028280) (lf 175926223028280)) (lf 1990891) (lf 3318163)) (node (node (lf 126455112851590) (lf 109964048269376) (lf 126455112851590) (lf 126455112851590)) (node (lf 12175328513094859710474) (lf 116011094638652) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 16040960235) (lf 3408201)) (node (node (lf 8707709976289488437388) (lf 123158724870216) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 62128917192781) (lf 8707691942095406694412) (lf 62128917192781) (lf 62128917192781)) (lf 1657386792527921232) (lf 3539327))))) (node (node (node (node (node (lf 1106053) (lf 7084306412609045069848) (lf 1106053) (lf 1106053)) (node (lf 105564995944616) (lf 113263388508236) (lf 105564995944616) (lf 105564995944616)) (node (lf 7583965257) (lf 8707718963693170966540) (lf 7583965257) (lf 7583965257)) (lf 132507192074417)) (node (node (lf 13624254603) (lf 9371846792941266337816) (lf 13624254603) (lf 13624254603)) (node (lf 33539064487979) (lf 7600959380553625829434) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120967257) (lf 1062953977476120638) (lf 8120967257) (lf 8120967257)) (lf 136905641238745)) (node (node (lf 13745439023113) (lf 9150666016837537234984) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575601) (lf 8855392028460266979400) (lf 12953575601) (lf 12953575601)) (lf 7047258149) (lf 3408145)) (node (node (lf 22542605918217) (lf 131954281152576) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893197963) (lf 12348710968) (lf 13893197963) (lf 13893197963)) (lf 16040943819) (lf 3391821))) (node (node (node (lf 9463472261) (lf 112160387203096) (lf 9463472261) (lf 9463472261)) (node (lf 93696104730989123407855638) (lf 138552693194836) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1080987069898653896) (lf 7674701296663068655630) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16577880243)) (node (node (lf 918828891447050372) (lf 9150593950447406153752) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35738222026797) (lf 8855392020763685584954) (lf 35738222026797) (lf 35738222026797)) (node (lf 1007709) (lf 9002947957855609290808) (lf 1007709) (lf 1007709)) (lf 16980599027)) (node (node (lf 483355) (lf 116559775957036) (lf 483355) (lf 483355)) (node (lf 117111478853765) (lf 9150666036628746534988) (lf 117111478853765) (lf 117111478853765)) (lf 7047274535) (lf 3359007)) (node (node (lf 8560118009301034123428) (lf 123159530176596) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 130305886871749) (lf 8559928836122088685576) (lf 130305886871749) (lf 130305886871749)) (lf 132507057873101) (lf 3375457))) (node (node (node (lf 10134560903) (lf 136349643374616) (lf 10134560903) (lf 10134560903)) (node (lf 9076626847213796245654) (lf 9371783759039157452854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 972894631594852500) (lf 6936741473815424745508) (lf 972894631594852500) (lf 972894631594852500)) (lf 139104664461525)) (node (node (lf 149538950184968) (lf 100066832859176) (lf 149538950184968) (lf 149538950184968)) (node (lf 16980091053) (lf 9150485886046581620800) (lf 16980091053) (lf 16980091053)) (node (lf 2056347) (lf 114362363281476) (lf 2056347) (lf 2056347)) (lf 14020088509751603462204)) (node (node (lf 4228079631) (lf 1638472) (lf 4228079631) (lf 4228079631)) (node (lf 13893165191) (lf 9372026969911710318676) (lf 13893165191) (lf 13893165191)) (lf 66528037642281) (lf 3359031)) (node (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920481182758518798) (lf 134149546344456) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 8855504637150434525356) (lf 3211631))) (node (node (node (lf 92919001325703) (lf 7822257240352062128152) (lf 92919001325703) (lf 92919001325703)) (node (lf 136902151184567) (lf 9371873831031705026614) (lf 136902151184567) (lf 136902151184567)) (node (lf 2023641) (lf 11812519974) (lf 2023641) (lf 2023641)) (lf 17114783987)) (node (node (lf 117108257235077) (lf 9371765736944066543656) (lf 117108257235077) (lf 117108257235077)) (node (lf 140200551866551) (lf 9371900858127027437632) (lf 140200551866551) (lf 140200551866551)) (lf 193520556769360) (lf 140204310388927)) (node (node (lf 125355869667493) (lf 138550679928886) (lf 125355869667493) (lf 125355869667493)) (node (lf 128107132035269) (lf 950363984375562252) (lf 128107132035269) (lf 128107132035269)) (lf 136905372803241) (lf 3547567)) (node (node (lf 130304007577765) (lf 112163071557696) (lf 130304007577765) (lf 130304007577765)) (node (lf 53331750412365) (lf 6789167508031340363788) (lf 53331750412365) (lf 53331750412365)) (lf 140203773452495) (lf 3219847)))) (node (node (node (node (lf 1204359) (lf 9297915701458217795608) (lf 1204359) (lf 1204359)) (node (lf 1080969475564863656) (lf 136353133035596) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 132505178595533) (lf 107761535320076) (lf 132505178595533) (lf 132505178595533)) (lf 132507057660081)) (node (node (lf 13624500363) (lf 9150503878454858579992) (lf 13624500363) (lf 13624500363)) (node (lf 138001394393259) (lf 9371846811632964010042) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901657) (lf 15570698344) (lf 8120901657) (lf 8120901657)) (lf 1121531563521802424)) (node (node (lf 10330573028832560988168) (lf 1409068) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 869299194305118384) (lf 8855446071655795523656) (lf 869299194305118384) (lf 869299194305118384)) (lf 16443580645) (lf 3178773)) (node (node (lf 31338833158153) (lf 113263120072776) (lf 31338833158153) (lf 31338833158153)) (node (lf 42336231399437) (lf 13959323728) (lf 42336231399437) (lf 42336231399437)) (lf 9224444023324234301610) (lf 3440975))) (node (node (node (lf 10000375941) (lf 136349643374616) (lf 10000375941) (lf 10000375941)) (node (lf 101717107957911) (lf 138553498501216) (lf 101717107957911) (lf 101717107957911)) (node (lf 1745107) (lf 134149948997646) (lf 1745107) (lf 1745107)) (lf 68727597867123)) (node (node (lf 647183) (lf 9372026936926361485336) (lf 647183) (lf 647183)) (node (lf 1423172670715281452) (lf 9150593969139103825978) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 679963) (lf 130854232637496) (lf 679963) (lf 679963)) (lf 17114816747)) (node (node (lf 12550627475) (lf 139649520484396) (lf 12550627475) (lf 12550627475)) (node (lf 954875284611965060) (lf 9372062994310682837068) (lf 954875284611965060) (lf 954875284611965060)) (lf 15638257863) (lf 3490079)) (node (node (lf 8560118009301034107016) (lf 131956428636256) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 114912724033677) (lf 91268592222216) (lf 114912724033677) (lf 114912724033677)) (lf 139104396091621) (lf 3490145))) (node (node (node (lf 11208351879) (lf 7379517368183718068248) (lf 11208351879) (lf 11208351879)) (node (lf 35737953558569) (lf 9150449851752004452406) (lf 35737953558569) (lf 35737953558569)) (node (lf 729159) (lf 846773497975242788) (lf 729159) (lf 729159)) (lf 1135041812513980628)) (node (node (lf 12013707411) (lf 112161460944936) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 8855355995265201438784) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389402717) (lf 129756331606096) (lf 8389402717) (lf 8389402717)) (lf 139105000128700)) (node (node (lf 157234323701774) (lf 1835104) (lf 157234323701774) (lf 157234323701774)) (node (lf 57729259987013) (lf 9298240000213807661152) (lf 57729259987013) (lf 57729259987013)) (lf 108807751456828358694338600) (lf 3391803)) (node (node (lf 59926403964941) (lf 139650191573046) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912858267791) (lf 7010429357724455305228) (lf 114912858267791) (lf 114912858267791)) (lf 69826572574827) (lf 3457393))) (node (node (node (lf 756688309476966532) (lf 9371783742546483036184) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106115288604825) (lf 9298167919530025418806) (lf 106115288604825) (lf 106115288604825)) (node (lf 1728663) (lf 11812552746) (lf 1728663) (lf 1728663)) (lf 16577781943)) (node (node (lf 204823) (lf 9150449844055423057960) (lf 204823) (lf 204823)) (node (lf 139650863194294) (lf 9298276011418640646208) (lf 139650863194294) (lf 139650863194294)) (lf 942187) (lf 1148553160883421374)) (node (node (lf 1368103) (lf 112162668904506) (lf 1368103) (lf 1368103)) (node (lf 8560226109437932765320) (lf 14966439950) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 8855486620552901755048) (lf 3293509)) (node (node (lf 130304812884133) (lf 131954281152576) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436465225) (lf 93467883945996) (lf 5436465225) (lf 5436465225)) (lf 1144046262788341966) (lf 3539325)))) (node (node (node (node (lf 1409359877) (lf 7600833261072361553944) (lf 1409359877) (lf 1409359877)) (node (lf 102816619585683) (lf 123159127523406) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085556937) (lf 134149814779916) (lf 123709085556937) (lf 123709085556937)) (lf 8892402629997261095088)) (node (node (lf 5167751181) (lf 8855364980474223640600) (lf 5167751181) (lf 5167751181)) (node (lf 138001528610987) (lf 9150503897146556252218) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564368537) (lf 9002947954557074407474) (lf 14564368537) (lf 14564368537)) (lf 2056315)) (node (node (lf 14563877013) (lf 116559775957036) (lf 14563877013) (lf 14563877013)) (node (lf 46734412128261) (lf 9372062992111659581512) (lf 46734412128261) (lf 46734412128261)) (lf 15906676933) (lf 3293461)) (node (node (lf 97318121824393) (lf 113263388508236) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928551661581) (lf 15838576723) (lf 59928551661581) (lf 59928551661581)) (lf 68726792478797) (lf 3391829))) (node (node (node (lf 13221666949) (lf 102264782405656) (lf 13221666949) (lf 13221666949)) (node (lf 135802102669479) (lf 139654083887216) (lf 135802102669479) (lf 135802102669479)) (node (lf 64327135043605) (lf 107762072190996) (lf 64327135043605) (lf 64327135043605)) (lf 66528306045013)) (node (node (lf 13825597574) (lf 94569274638376) (lf 13825597574) (lf 13825597574)) (node (lf 12953559227) (lf 9298239979323086733370) (lf 12953559227) (lf 12953559227)) (node (lf 12765696388744587329562) (lf 107764756545596) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 9372081034555501134010)) (node (node (lf 1548443) (lf 7822320301741961707564) (lf 1548443) (lf 1548443)) (node (lf 1630279) (lf 9298113889528636407886) (lf 1630279) (lf 1630279)) (lf 16040911015) (lf 3326245)) (node (node (lf 129205167038635) (lf 139654620758136) (lf 129205167038635) (lf 129205167038635)) (node (lf 1062962225558880396) (lf 7010591485112017682440) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 139104396091565) (lf 3195235))) (node (node (node (lf 7305658333200028598407) (lf 8264961083723387158552) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 66524279136281) (lf 9298059833138968330294) (lf 66524279136281) (lf 66524279136281)) (node (lf 679959) (lf 101166076067876) (lf 679959) (lf 679959)) (lf 8523817079)) (node (node (lf 46730922074131) (lf 136350717116456) (lf 46730922074131) (lf 46730922074131)) (node (lf 4228341815) (lf 7822347334334842257472) (lf 4228341815) (lf 4228341815)) (lf 1843423) (lf 2089087)) (node (node (lf 1843393) (lf 2080894) (lf 1843393) (lf 1843393)) (node (lf 57729259970569) (lf 9372081019704308629600) (lf 57729259970569) (lf 57729259970569)) (lf 136904835915945) (lf 3244351)) (node (node (lf 59927477723149) (lf 113262180548666) (lf 59927477723149) (lf 59927477723149)) (node (lf 131405532684431) (lf 792723703766220812) (lf 131405532684431) (lf 131405532684431)) (lf 110621361578709332567834702) (lf 3375481))) (node (node (node (lf 900812294652502148) (lf 8855301930079440338968) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 864792845495894168) (lf 9372080996614564446262) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 2023575) (lf 103365502009386) (lf 2023575) (lf 2023575)) (lf 13872496543863466164312)) (node (node (lf 450583) (lf 8855355982071061905448) (lf 450583) (lf 450583)) (node (lf 1441187619047702584) (lf 8265060189303468556360) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1990885) (lf 3252619)) (node (node (lf 127005875298439) (lf 136351925076026) (lf 127005875298439) (lf 127005875298439)) (node (lf 1663051) (lf 1062972118612672548) (lf 1663051) (lf 1663051)) (lf 7315742795) (lf 3293511)) (node (node (lf 8707655931444491223180) (lf 112163608428616) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750395977) (lf 11812306956) (lf 53331750395977) (lf 53331750395977)) (lf 62129722695761) (lf 3441023)))) (node (node (node (node (lf 4630618117) (lf 100065759117336) (lf 4630618117) (lf 4630618117)) (node (lf 133053122240658) (lf 139651802185806) (lf 133053122240658) (lf 133053122240658)) (node (lf 1008921229322191048) (lf 11812323342) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 7852679219)) (node (node (lf 112711552835723) (lf 8265096191712208519192) (lf 112711552835723) (lf 112711552835723)) (node (lf 9224227824150620029082) (lf 8855364999165921312826) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16711885001) (lf 7674701319752812838968) (lf 16711885001) (lf 16711885001)) (lf 8523833459)) (node (node (lf 7969822186296669536392) (lf 105564659515436) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747322053) (lf 9371873843126332932172) (lf 117111747322053) (lf 117111747322053)) (lf 15369543845) (lf 3424537)) (node (node (lf 128104447385737) (lf 123159127523406) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114947084) (lf 7231754255613330292744) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129722466349) (lf 3424599))) (node (node (node (lf 2617319431) (lf 113259898847256) (lf 2617319431) (lf 2617319431)) (node (lf 105015642742935) (lf 7084387493895012302902) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704738771141) (lf 134150351650836) (lf 134704738771141) (lf 134704738771141)) (lf 139104664576213)) (node (node (lf 5435924489) (lf 109962437656616) (lf 5435924489) (lf 5435924489)) (node (lf 16980091067) (lf 7527172407557188288576) (lf 16980091067) (lf 16980091067)) (node (lf 2056403) (lf 107764890763326) (lf 2056403) (lf 2056403)) (lf 14020088513050675347516)) (node (node (lf 1548429) (lf 9371900847131911159852) (lf 1548429) (lf 1548429)) (node (lf 12027736546106405347334) (lf 9372026966613175435342) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 1908841) (lf 3244331)) (node (node (lf 1053944578930204810) (lf 109963377180726) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 43435743043599) (lf 107761266884616) (lf 43435743043599) (lf 43435743043599)) (lf 130307497500845) (lf 3211625))) (node (node (node (lf 40133852209157) (lf 7084387477402337886232) (lf 40133852209157) (lf 40133852209157)) (node (lf 66524279021593) (lf 7822347328837284118582) (lf 66524279021593) (lf 66524279021593)) (node (lf 12618104419557378146326) (lf 104464611000356) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 16712130803)) (node (node (lf 10268876947) (lf 7084369471799921393704) (lf 10268876947) (lf 10268876947)) (node (lf 11732696719620923932726) (lf 9371873836529263165504) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 1585320401323098192) (lf 1720444884563640382)) (node (node (lf 1315106069726666756) (lf 113261912113206) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 99135754527527676485877768) (lf 14966390792) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 136904835899593) (lf 3440961)) (node (node (lf 130304007577771) (lf 136351925076026) (lf 130304007577771) (lf 130304007577771)) (node (lf 8781650092566125265038) (lf 7231862344203410636812) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 140203907735783) (lf 3473785))) (node (node (node (lf 5033517067) (lf 7600959361861928157208) (lf 5033517067) (lf 5033517067)) (node (lf 9150449853405433495704) (lf 8855301948771138011194) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 5973385289) (lf 855785096081817656) (lf 5973385289) (lf 5973385289)) (lf 13872496543862660726840)) (node (node (lf 12282159251) (lf 9150512894450206359592) (lf 12282159251) (lf 12282159251)) (node (lf 175926223011896) (lf 8855365006862502707272) (lf 175926223011896) (lf 175926223011896)) (lf 133056612319460) (lf 3326211)) (node (node (lf 1035927981128999046) (lf 112163071557696) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893214411) (lf 122608164405308) (lf 13893214411) (lf 13893214411)) (lf 16846266603) (lf 3424585)) (node (node (lf 106114751766697) (lf 131954818023496) (lf 106114751766697) (lf 106114751766697)) (node (lf 6510223437) (lf 101164465455116) (lf 6510223437) (lf 6510223437)) (lf 132507192107241) (lf 92369177608216))))) (node (node (node (node (node (lf 1138821) (lf 7527028270378879615000) (lf 1138821) (lf 1138821)) (node (lf 131953275011240) (lf 116561923440716) (lf 131953275011240) (lf 131953275011240)) (node (lf 7584096337) (lf 9002866868873060663308) (lf 7584096337) (lf 7584096337)) (lf 132507191877809)) (node (node (lf 10403045515) (lf 7600977376260437671960) (lf 10403045515) (lf 10403045515)) (node (lf 94905178124558541550600218) (lf 7822320309438543102010) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288921) (lf 12752126014) (lf 6510288921) (lf 6510288921)) (lf 136905641238713)) (node (node (lf 31337759285257) (lf 9298275998224501112872) (lf 31337759285257) (lf 31337759285257)) (node (lf 12953559225) (lf 9150539933640156676168) (lf 12953559225) (lf 12953559225)) (lf 7852564549) (lf 3440913)) (node (node (lf 57727112241189) (lf 136352327729216) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576194228362) (lf 1062972120223285308) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 16040943787) (lf 3457357))) (node (node (node (lf 10000343173) (lf 113259898847256) (lf 10000343173) (lf 10000343173)) (node (lf 93696104703966975552176150) (lf 139652204838996) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 696403) (lf 104463134605326) (lf 696403) (lf 696403)) (lf 16846315699)) (node (node (lf 1171471) (lf 9298167903037351002136) (lf 1171471) (lf 1171471)) (node (lf 68723839311931) (lf 9150539925943575281722) (lf 68723839311931) (lf 68723839311931)) (node (lf 761883) (lf 114361557975096) (lf 761883) (lf 761883)) (lf 16980599019)) (node (node (lf 1269907) (lf 131952938975276) (lf 1269907) (lf 1269907)) (node (lf 125908377247941) (lf 9298239989218691383372) (lf 125908377247941) (lf 125908377247941)) (lf 7449927719) (lf 3408159)) (node (node (lf 8560081976655523119240) (lf 131955623329876) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 112713566560397) (lf 78074452492296) (lf 112713566560397) (lf 112713566560397)) (lf 132507057873069) (lf 3408225))) (node (node (node (lf 11208302727) (lf 138548666662936) (lf 11208302727) (lf 11208302727)) (node (lf 9076653869361651826838) (lf 7600923349557583544374) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098997070630109332) (lf 7010528450110397169700) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1135043461982863588)) (node (node (lf 1204243) (lf 102265856147496) (lf 1204243) (lf 1204243)) (node (lf 1135012671898730668) (lf 9298059838636526469184) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1126021966727823514) (lf 9003074065242245660740) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 139105067180221)) (node (node (lf 157231907782670) (lf 1671244) (lf 157231907782670) (lf 157231907782670)) (node (lf 15503777927) (lf 9298276022413756923988) (lf 15503777927) (lf 15503777927)) (lf 66527500509225) (lf 3424567)) (node (node (lf 59926403964965) (lf 131953610063926) (lf 59926403964965) (lf 59926403964965)) (node (lf 12322920480632667160590) (lf 6936615359831718608908) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 9298240007368015970476) (lf 3285391))) (node (node (node (lf 110511187370119) (lf 8855274908481676066840) (lf 110511187370119) (lf 110511187370119)) (node (lf 101717107875993) (lf 8855392018564662329398) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777815) (lf 101166210285606) (lf 1777815) (lf 1777815)) (lf 16577880247)) (node (node (lf 14295408773) (lf 7379535391378320605224) (lf 14295408773) (lf 14295408773)) (node (lf 105565935583414) (lf 9150666030031676768320) (lf 105565935583414) (lf 105565935583414)) (lf 15101272273) (lf 1148555360443678942)) (node (node (lf 1026915284316102788) (lf 139650191573046) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 114912455598217) (lf 1062972117002059788) (lf 114912455598217) (lf 114912455598217)) (lf 132506789159081) (lf 3178821)) (node (node (lf 103915728511117) (lf 113262583201856) (lf 103915728511117) (lf 103915728511117)) (node (lf 62127843434573) (lf 6936741460621285212172) (lf 62127843434573) (lf 62127843434573)) (lf 1144046262788374758) (lf 3375485)))) (node (node (node (node (lf 1204363) (lf 9371702677753190219800) (lf 1204363) (lf 1204363)) (node (lf 1466419) (lf 138552156323916) (lf 1466419) (lf 1466419)) (node (lf 123709085573321) (lf 114358605185036) (lf 123709085573321) (lf 123709085573321)) (lf 132506789224625)) (node (node (lf 1155085) (lf 9298077831044803428376) (lf 1155085) (lf 1155085)) (node (lf 105015911276715) (lf 7600977394952135344186) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101272277) (lf 15839133804) (lf 15101272277) (lf 15101272277)) (lf 9187586568371679461560)) (node (node (lf 10268893333) (lf 100067101294636) (lf 10268893333) (lf 10268893333)) (node (lf 1613893) (lf 9150666034429723279432) (lf 1613893) (lf 1613893)) (lf 15638241477) (lf 3195157)) (node (node (lf 57727112224777) (lf 136352864600136) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 14161674320) (lf 59928820162629) (lf 59928820162629)) (lf 1941613) (lf 3457359))) (node (node (node (lf 11074117765) (lf 138548666662936) (lf 11074117765) (lf 11074117765)) (node (lf 105015777091735) (lf 139653010145376) (lf 105015777091735) (lf 105015777091735)) (node (lf 1990867) (lf 7231862348601457147924) (lf 1990867) (lf 1990867)) (lf 68727329415253)) (node (node (lf 9597698182) (lf 9298275989428408090648) (lf 9597698182) (lf 9597698182)) (node (lf 1423205656265465914) (lf 9298167921729048674362) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1007691) (lf 134152767569976) (lf 1007691) (lf 1007691)) (lf 17114816699)) (node (node (lf 12550627467) (lf 6863008545114027376684) (lf 12550627467) (lf 12550627467)) (node (lf 1026932878649892996) (lf 9372081008709192351820) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15638257831) (lf 3522847)) (node (node (lf 1342104577746755594) (lf 136354475212896) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 1062963875027697860) (lf 93467615510536) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 132507057823949) (lf 3514795))) (node (node (node (lf 13355835527) (lf 7527091320773662916632) (lf 13355835527) (lf 13355835527)) (node (lf 35737953558553) (lf 9298023804341949300790) (lf 35737953558553) (lf 35737953558553)) (node (lf 974937) (lf 1062946280089419812) (lf 974937) (lf 974937)) (lf 1135043461982748884)) (node (node (lf 12013723795) (lf 113260972589096) (lf 12013723795) (lf 12013723795)) (node (lf 4362592311) (lf 9150503900445091135552) (lf 4362592311) (lf 4362592311)) (node (lf 6241820749) (lf 134154378182736) (lf 6241820749) (lf 6241820749)) (lf 139105000063164)) (node (node (lf 1288063580033433614) (lf 1966192) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 57729796874311) (lf 9372026976508780085344) (lf 57729796874311) (lf 57729796874311)) (lf 136905372803303) (lf 3178813)) (node (node (lf 33538124849165) (lf 105565599039546) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967695) (lf 7231790286609372577804) (lf 131405666967695) (lf 131405666967695)) (lf 62129856929871) (lf 3482023))) (node (node (node (lf 900803497552822404) (lf 7379562404179991855128) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 136902151184553) (lf 9371954895824997842998) (lf 136902151184553) (lf 136902151184553)) (node (lf 1827015) (lf 8707691958588081111082) (lf 1827015) (lf 1827015)) (lf 2039929)) (node (node (lf 3691192343) (lf 7527172394363048755240) (lf 3691192343) (lf 3691192343)) (node (lf 139650796044470) (lf 9372081002112122585152) (lf 139650796044470) (lf 139650796044470)) (lf 1594336947366314084) (lf 9408965512754617893054)) (node (node (lf 1324114368224616454) (lf 113262180548666) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 8560262138234951729288) (lf 116010289233956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 9150634525732254580904) (lf 3342661)) (node (node (lf 130303739076749) (lf 136352327729216) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192783) (lf 846773496364630028) (lf 62128917192783) (lf 62128917192783)) (lf 1144045712696983758) (lf 3359103)))) (node (node (node (node (lf 2483101701) (lf 8855211858086892765208) (lf 2483101701) (lf 2483101701)) (node (lf 133603213631667) (lf 131955220676686) (lf 133603213631667) (lf 133603213631667)) (node (lf 132505178579145) (lf 846773496498847758) (lf 132505178579145) (lf 132505178579145)) (lf 1085498367919390896)) (node (node (lf 9887797121270128132100) (lf 9150512885654113337368) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 138001260109995) (lf 9298077849736501100602) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101272265) (lf 114361155321906) (lf 15101272265) (lf 15101272265)) (lf 8523849851)) (node (node (lf 12416393353) (lf 131952938975276) (lf 12416393353) (lf 12416393353)) (node (lf 11953868503918762827780) (lf 9372081006510169096264) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 15906676901) (lf 3326229)) (node (node (lf 128104984289447) (lf 136353133035596) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344827939109294114947140) (lf 15839420524) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129722662989) (lf 3424597))) (node (node (node (lf 13221798021) (lf 105563317338136) (lf 13221798021) (lf 13221798021)) (node (lf 105015642841255) (lf 138555109113976) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 9002947938064399990804) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 13724936101522781798484)) (node (node (lf 1006739465) (lf 1376296) (lf 1006739465) (lf 1006739465)) (node (lf 139101174472891) (lf 9372026955618059157562) (lf 139101174472891) (lf 139101174472891)) (node (lf 1827019) (lf 114361826410556) (lf 1827019) (lf 1827019)) (lf 2072701)) (node (node (lf 12684845205) (lf 9371846803936382615596) (lf 12684845205) (lf 12684845205)) (node (lf 5302198343) (lf 9371900865823608832078) (lf 5302198343) (lf 5302198343)) (lf 16577781927) (lf 3211559)) (node (node (lf 102266125508746) (lf 139654889193596) (lf 102266125508746) (lf 102266125508746)) (node (lf 1062963875027648652) (lf 101164197019656) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 132507057627309) (lf 3228003))) (node (node (node (lf 1122313) (lf 9150404799263056248856) (lf 1122313) (lf 1122313)) (node (lf 35737953443865) (lf 8855355989767643299894) (lf 35737953443865) (lf 35737953443865)) (node (lf 974919) (lf 8707709969688055742500) (lf 974919) (lf 974919)) (lf 8121147495)) (node (node (lf 46730922074117) (lf 138549740404776) (lf 46730922074117) (lf 46730922074117)) (node (lf 69823216705591) (lf 8855365002464456196160) (lf 69823216705591) (lf 69823216705591)) (lf 1827023) (lf 1720444884832141422)) (node (node (lf 15033958552) (lf 102266795671606) (lf 15033958552) (lf 15033958552)) (node (lf 57729796874249) (lf 9298276037806919712880) (lf 57729796874249) (lf 57729796874249)) (lf 136905372803301) (lf 3350935)) (node (node (lf 97318390292645) (lf 116560715481146) (lf 97318390292645) (lf 97318390292645)) (node (lf 8781650092566125297862) (lf 6789140486433576091660) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 13503584176538450182222) (lf 3408249))) (node (node (node (lf 1138699) (lf 9298023787849274884120) (lf 1138699) (lf 1138699)) (node (lf 1116998273120780456) (lf 7379562422871689527354) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 9076798002143725928598) (lf 8707718980185845383210) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 13872496543863466164280)) (node (node (lf 10268893331) (lf 9150503887250951602216) (lf 10268893331) (lf 10268893331)) (node (lf 1441187619047702584) (lf 8855355999663247949896) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925351) (lf 3260675)) (node (node (lf 100066833784966) (lf 138550948364346) (lf 100066833784966) (lf 100066833784966)) (node (lf 5302231115) (lf 14161330214) (lf 5302231115) (lf 5302231115)) (lf 7449960491) (lf 3342663)) (node (node (lf 8707709976289488486540) (lf 113263120072776) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418185) (lf 7010564465713276665868) (lf 62127843418185) (lf 62127843418185)) (lf 1657386792662171728) (lf 3473791)))) (node (node (node (node (lf 2483200005) (lf 102264782405656) (lf 2483200005) (lf 2483200005)) (node (lf 133053390676114) (lf 123159530176596) (lf 133053390676114) (lf 133053390676114)) (node (lf 1080978823360118984) (lf 101164599672846) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16577896691)) (node (node (lf 11610988677) (lf 9150539907251877609496) (lf 11610988677) (lf 11610988677)) (node (lf 9224227824150619963546) (lf 9150512904345811009594) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14564270233) (lf 104465953177656) (lf 14564270233) (lf 14564270233)) (lf 8523833451)) (node (node (lf 1269787) (lf 109962706092076) (lf 1269787) (lf 1269787)) (node (lf 125907840344261) (lf 8855446073854818779212) (lf 125907840344261) (lf 125907840344261)) (lf 9003074085041038983332) (lf 3473689)) (node (node (lf 101716705222793) (lf 136353267253326) (lf 101716705222793) (lf 101716705222793)) (node (lf 100344827939107644646129676) (lf 76974940848136) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 68726792429645) (lf 3359067))) (node (node (node (lf 4764803079) (lf 116558433779736) (lf 4764803079) (lf 4764803079)) (node (lf 7010591510958326464662) (lf 7822257256844736544822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704738771093) (lf 91270471270436) (lf 134704738771093) (lf 134704738771093)) (lf 139104933028069)) (node (node (lf 1225023080049508360) (lf 113260972589096) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12953559213) (lf 7600959383852160712768) (lf 12953559213) (lf 12953559213)) (node (lf 1728667) (lf 114361960628286) (lf 1728667) (lf 1728667)) (lf 14020088513050675216444)) (node (node (lf 12684796045) (lf 1490998) (lf 12684796045) (lf 12684796045)) (node (lf 13893181639) (lf 9372062995410194464846) (lf 13893181639) (lf 13893181639)) (lf 66528037642343) (lf 3326251)) (node (node (lf 128655344099466) (lf 112162400469046) (lf 128655344099466) (lf 128655344099466)) (node (lf 12322920481182758551622) (lf 114358336749576) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 139104127393965) (lf 3228009))) (node (node (node (lf 2751668233) (lf 7379535382582227583000) (lf 2751668233) (lf 2751668233)) (node (lf 11511308769138242404392) (lf 8855364996966898057270) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1777875) (lf 114360215797796) (lf 1777875) (lf 1777875)) (lf 17114800375)) (node (node (lf 14295408787) (lf 8264961092519480180776) (lf 14295408787) (lf 14295408787)) (node (lf 106115691405495) (lf 8855392024062220468288) (lf 106115691405495) (lf 106115691405495)) (lf 1585320401323098192) (lf 14093884496544902529086)) (node (node (lf 125905692598437) (lf 116560447045686) (lf 125905692598437) (lf 125905692598437)) (node (lf 99135754527527676485861384) (lf 1004392886252634124) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136904835899561) (lf 3473729)) (node (node (lf 130303739125901) (lf 138550948364346) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092016033906830) (lf 8707601870102859120652) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 132507192058063) (lf 3506553))) (node (node (node (lf 9597722763) (lf 7822320290746845429784) (lf 9597722763) (lf 9597722763)) (node (lf 1116998273120665752) (lf 9150449853951027707962) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 8120901717) (lf 12349472824) (lf 8120901717) (lf 8120901717)) (lf 13872496542763149099064)) (node (node (lf 12282159239) (lf 9298086847040151207976) (lf 12282159239) (lf 12282159239)) (node (lf 106115691421881) (lf 9150512912042392404040) (lf 106115691421881) (lf 106115691421881)) (lf 1876069) (lf 3547567)) (node (node (lf 126456052375686) (lf 113262583201856) (lf 126456052375686) (lf 126456052375686)) (node (lf 15772262603) (lf 129756533489772) (lf 15772262603) (lf 15772262603)) (lf 15906726091) (lf 3457353)) (node (node (lf 132503030833321) (lf 136352864600136) (lf 132503030833321) (lf 132503030833321)) (node (lf 7583965261) (lf 8707709956493916209164) (lf 7583965261) (lf 7583965261)) (lf 132507192107217) (lf 92369177608216))))) (node (node (node (node (node (lf 1204357) (lf 7822176175558769311768) (lf 1204357) (lf 1204357)) (node (lf 131954281685164) (lf 123158993305676) (lf 131954281685164) (lf 131954281685164)) (node (lf 114912858317001) (lf 104463000387596) (lf 114912858317001) (lf 114912858317001)) (lf 132507057856721)) (node (node (lf 11476787339) (lf 8265060162915189489688) (lf 11476787339) (lf 11476787339)) (node (lf 105016045559987) (lf 9150485882748046737466) (lf 105016045559987) (lf 105016045559987)) (node (lf 8120901705) (lf 13154779204) (lf 8120901705) (lf 8120901705)) (lf 1121531563521933528)) (node (node (lf 10330573011789929414664) (lf 9372062974519473537064) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953559217) (lf 9298113886230101524552) (lf 12953559217) (lf 12953559217)) (lf 6778560549) (lf 3457297)) (node (node (lf 31338833174537) (lf 138551351017536) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 13154017348) (lf 1679437) (lf 1679437)) (lf 16846250155) (lf 3359055))) (node (node (node (lf 11074084997) (lf 116558433779736) (lf 11074084997) (lf 11074084997)) (node (lf 93696104730989123407757334) (lf 131956428636256) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942163) (lf 114358739402766) (lf 942163) (lf 942163)) (lf 9224480056519836713138)) (node (node (lf 122891) (lf 9150666008041444212760) (lf 122891) (lf 122891)) (node (lf 68723570860077) (lf 9298113878533520130106) (lf 68723570860077) (lf 68723570860077)) (node (lf 680011) (lf 127555697705016) (lf 680011) (lf 680011)) (lf 16980598971)) (node (node (lf 1269899) (lf 136350985551916) (lf 1269899) (lf 1269899)) (node (lf 117111747289221) (lf 9372026965513663807564) (lf 117111747289221) (lf 117111747289221)) (lf 16040927463) (lf 3440927)) (node (node (lf 8560118005452542083208) (lf 136353669906516) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 130305886871693) (lf 81372987424776) (lf 130305886871693) (lf 130305886871693)) (lf 139104127639757) (lf 3440993))) (node (node (node (lf 13355786375) (lf 139648178307096) (lf 13355786375) (lf 13355786375)) (node (lf 9076653868811560468630) (lf 7822284278442500816950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1098995421161226388) (lf 8707628904894762926116) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1135043461982863572)) (node (node (lf 1812111379) (lf 105564391079976) (lf 1812111379) (lf 1812111379)) (node (lf 1564735) (lf 9371846814931498893376) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 129755526299716) (lf 6510321749) (lf 6510321749)) (lf 139104664527037)) (node (node (lf 157234323734550) (lf 1687630) (lf 157234323734550) (lf 157234323734550)) (node (lf 1035941177416278150) (lf 9372062998708729348180) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 108807751488355205487820840) (lf 3227961)) (node (node (lf 33538124898317) (lf 136351656640566) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967755) (lf 6051198665889813790732) (lf 131405666967755) (lf 131405666967755)) (lf 9298240007367613317292) (lf 3375473))) (node (node (node (lf 110512261111941) (lf 9150422813661565763608) (lf 110512261111941) (lf 110512261111941)) (node (lf 136901614297257) (lf 9298113876334496874550) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728711) (lf 846773498377895978) (lf 1728711) (lf 1728711)) (lf 17114783975)) (node (node (lf 954846693886673028) (lf 9371783751342576058408) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019871287689398) (lf 9298239982621621616704) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 123709958062288) (lf 1148555360443547838)) (node (node (lf 125355601207428) (lf 105565599039546) (lf 125355601207428) (lf 125355601207428)) (node (lf 8560262142083443769540) (lf 14161117196) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136904835670185) (lf 3195205)) (node (node (lf 130304812916909) (lf 116561118134336) (lf 130304812916909) (lf 130304812916909)) (node (lf 5436465229) (lf 7010528436916257636364) (lf 5436465229) (lf 5436465229)) (lf 1080995317913796814) (lf 3391869)))) (node (node (node (node (lf 80273610948740) (lf 94568200896536) (lf 80273610948740) (lf 80273610948740)) (node (lf 1378164161762451474) (lf 139651667968076) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 132505178595529) (lf 127552744914956) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919587536)) (node (node (lf 5167489035) (lf 9371864807339775852568) (lf 5167489035) (lf 5167489035)) (node (lf 138001528610995) (lf 7822338323837052616762) (lf 138001528610995) (lf 138001528610995)) (node (lf 14564368585) (lf 15973351534) (lf 14564368585) (lf 14564368585)) (lf 1121531562716496056)) (node (node (lf 10268876937) (lf 109962706092076) (lf 10268876937) (lf 10268876937)) (node (lf 46734412161093) (lf 9298239987019668127816) (lf 46734412161093) (lf 46734412161093)) (lf 15638241445) (lf 3227925)) (node (node (lf 97318121824421) (lf 138551887888456) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 14966980688) (lf 44535388872717) (lf 44535388872717)) (lf 68727060930667) (lf 3539279))) (node (node (node (lf 13221601413) (lf 139648178307096) (lf 13221601413) (lf 13221601413)) (node (lf 135802505339063) (lf 136355548954736) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728659) (lf 93468420816916) (lf 1728659) (lf 1728659)) (lf 68727597867109)) (node (node (lf 113259295359110) (lf 9372062965723380514840) (lf 113259295359110) (lf 113259295359110)) (node (lf 1423205656064114732) (lf 9371954898024021098554) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 614427) (lf 104466221613116) (lf 614427) (lf 614427)) (lf 16846315707)) (node (node (lf 1269909) (lf 7600878308063751618604) (lf 1269909) (lf 1269909)) (node (lf 1026937276696404100) (lf 8855392031758801862734) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 16577847527) (lf 3227941)) (node (node (lf 1342130966025822218) (lf 139654083887216) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 936861435992506508) (lf 846773496096194568) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507057823917) (lf 3539297))) (node (node (node (lf 11208417415) (lf 7600878297068635340824) (lf 11208417415) (lf 11208417415)) (node (lf 66524816023607) (lf 9371810780636921724982) (lf 66524816023607) (lf 66524816023607)) (node (lf 729111) (lf 11812503588) (lf 729111) (lf 729111)) (lf 2023543)) (node (node (lf 7748434236364146507923) (lf 123156577386536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956087) (lf 9298077853035035983936) (lf 69823350956087) (lf 69823350956087)) (node (lf 8389369941) (lf 129757942218856) (lf 8389369941) (lf 8389369941)) (lf 1139548161054703804)) (node (node (lf 1581209) (lf 2031736) (lf 1581209) (lf 1581209)) (node (lf 57729259986953) (lf 9298276029010826690656) (lf 57729259986953) (lf 57729259986953)) (lf 132506789404841) (lf 3244349)) (node (node (lf 59927477723173) (lf 109963645616186) (lf 59927477723173) (lf 59927477723173)) (node (lf 113813078204559) (lf 9002677717688710758412) (lf 113813078204559) (lf 113813078204559)) (lf 69826572574823) (lf 3309941))) (node (node (node (lf 900812293645844612) (lf 7527136356769936703512) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 136902151184537) (lf 9298239977124063477814) (lf 136902151184537) (lf 136902151184537)) (node (lf 2023623) (lf 101166478721066) (lf 2023623) (lf 2023623)) (lf 66528440295481)) (node (node (lf 188435) (lf 7822320299542938452008) (lf 188435) (lf 188435)) (node (lf 1581121) (lf 7600977402648716738632) (lf 1581121) (lf 1581121)) (lf 1892581) (lf 3162371)) (node (node (lf 100616656707719) (lf 116560715481146) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560262142083443769480) (lf 122607359000612) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9150666052579047833768) (lf 3162439)) (node (node (lf 6936768500368374268044) (lf 138551351017536) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6510223439) (lf 1062946278478807052) (lf 6510223439) (lf 6510223439)) (lf 1974385) (lf 3383707)))) (node (node (node (node (lf 1409392645) (lf 9371720692151699734552) (lf 1409392645) (lf 1409392645)) (node (lf 102266796662930) (lf 136353267253326) (lf 102266796662930) (lf 102266796662930)) (node (lf 132506252353741) (lf 855780695753605134) (lf 132506252353741) (lf 132506252353741)) (lf 1085498367650955440)) (node (node (lf 11610988683) (lf 9298086838244058185752) (lf 11610988683) (lf 11610988683)) (node (lf 7010609527555859234970) (lf 9371864826031473524794) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16711950553) (lf 9003074055346641010738) (lf 16711950553) (lf 16711950553)) (lf 8389615723)) (node (node (lf 14563877001) (lf 139649520484396) (lf 14563877001) (lf 14563877001)) (node (lf 11953940561512800755716) (lf 8855365009061525962828) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 16443547845) (lf 3375385)) (node (node (lf 97318121808009) (lf 138552156323916) (lf 97318121808009) (lf 97318121808009)) (node (lf 100344237589254090412032012) (lf 15973638254) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727060930637) (lf 3473749))) (node (node (node (lf 7231862348606289805445) (lf 109961363914776) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 105015642841239) (lf 139654620758136) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762089264516544363790356) (lf 114359142055956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104933028083)) (node (node (lf 5435940877) (lf 100066832859176) (lf 5435940877) (lf 5435940877)) (node (lf 12685107373) (lf 9298276008120105762874) (lf 12685107373) (lf 12685107373)) (node (lf 2056415) (lf 127555966140476) (lf 2056415) (lf 2056415)) (lf 68727329366077)) (node (node (lf 1220749) (lf 7822347323339725979692) (lf 1220749) (lf 1220749)) (node (lf 6912860231) (lf 9150593980134220103758) (lf 6912860231) (lf 6912860231)) (lf 15503777959) (lf 3326247)) (node (node (lf 128655344107691) (lf 102266795671606) (lf 128655344107691) (lf 128655344107691)) (node (lf 1695823) (lf 103363220307976) (lf 1695823) (lf 1695823)) (lf 139104127590605) (lf 3309923))) (node (node (node (lf 1677795335) (lf 9297978751853001097240) (lf 1677795335) (lf 1677795335)) (node (lf 66524816023593) (lf 9298077847537477845046) (lf 66524816023593) (lf 66524816023593)) (node (lf 581655) (lf 103365099356196) (lf 581655) (lf 581655)) (lf 8121147447)) (node (node (lf 1243006692703223812) (lf 139649252048936) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 8523341883) (lf 9150512907644345892928) (lf 8523341883) (lf 8523341883)) (lf 2089183) (lf 1720444884832141374)) (node (node (lf 1351717) (lf 105565330604086) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 9372081028500401651824) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 132506789388489) (lf 3375425)) (node (node (lf 103915728511147) (lf 123157785346106) (lf 103915728511147) (lf 103915728511147)) (node (lf 8191291231262545068174) (lf 6936714439023520940044) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 140203907735787) (lf 3424633))) (node (node (node (lf 1006739467) (lf 9371810764144247308312) (lf 1006739467) (lf 1006739467)) (node (lf 1116998273120780440) (lf 7600923351756606799930) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1777753) (lf 114360618450986) (lf 1777753) (lf 1777753)) (lf 13872496543863466033208)) (node (node (lf 10268893319) (lf 9371864816135868874792) (lf 10268893319) (lf 10268893319)) (node (lf 175926223028284) (lf 9298077857433082495048) (lf 175926223028284) (lf 175926223028284)) (lf 1990887) (lf 3293443)) (node (node (lf 126456052383911) (lf 139650460008506) (lf 126456052383911) (lf 126456052383911)) (node (lf 7181279307) (lf 14161362986) (lf 7181279307) (lf 7181279307)) (lf 7181262891) (lf 3375433)) (node (node (lf 8707709974640019669132) (lf 116561655005256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5436448841) (lf 7010591487311040937996) (lf 5436448841) (lf 5436448841)) (lf 1657386792662138960) (lf 3506559)))) (node (node (node (node (lf 4630683653) (lf 105563317338136) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 131955623329876) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670284) (lf 7674692289463813898254) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 16846332147)) (node (node (lf 13758472325) (lf 9371900836136794882072) (lf 13758472325) (lf 13758472325)) (node (lf 9224218816401005428890) (lf 9298086856935755857978) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711884953) (lf 7674728341350577111096) (lf 16711884953) (lf 16711884953)) (lf 8523833403)) (node (node (lf 221203) (lf 112161729380396) (lf 221203) (lf 221203)) (node (lf 112713432342661) (lf 9150593979034708475980) (lf 112713432342661) (lf 112713432342661)) (lf 7449944167) (lf 3490073)) (node (node (lf 128105521225897) (lf 138552290541646) (lf 128105521225897) (lf 128105521225897)) (node (lf 100344827939109294114897932) (lf 6051171642093026263048) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68726792233005) (lf 3391835))) (node (node (node (lf 4764852231) (lf 123155503644696) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925158) (lf 8264979114614571089974) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 792727003911766052) (lf 134704470204565) (lf 134704470204565)) (lf 139104933028053)) (node (node (lf 149538950201356) (lf 138549740404776) (lf 149538950201356) (lf 149538950201356)) (node (lf 139101174472877) (lf 7822320312737077985344) (lf 139101174472877) (lf 139101174472877)) (node (lf 2056395) (lf 127556100358206) (lf 2056395) (lf 2056395)) (lf 14020088513050138345532)) (node (node (lf 103364428988556) (lf 1523770) (lf 103364428988556) (lf 103364428988556)) (node (lf 13490512007) (lf 9372081009808703979598) (lf 13490512007) (lf 13490512007)) (lf 66528037642341) (lf 3162419)) (node (node (lf 1417261) (lf 113261912113206) (lf 1417261) (lf 1417261)) (node (lf 12322785372643846045710) (lf 127552476479496) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 9298240007368016167116) (lf 3342697))) (node (node (node (lf 4899151881) (lf 7527109335172172431384) (lf 4899151881) (lf 4899151881)) (node (lf 106115288719529) (lf 9150512902146787754038) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827033) (lf 129753378816036) (lf 1827033) (lf 1827033)) (lf 16712130791)) (node (node (lf 10268876933) (lf 9150404808059149271080) (lf 10268876933) (lf 10268876933)) (node (lf 140200686117051) (lf 9150539929242110165056) (lf 140200686117051) (lf 140200686117051)) (lf 193520556802136) (lf 140204578889919)) (node (node (lf 125905424130181) (lf 123157516910646) (lf 125905424130181) (lf 125905424130181)) (node (lf 114912455614661) (lf 116010289037324) (lf 114912455614661) (lf 114912455614661)) (lf 128108474212521) (lf 3506497)) (node (node (lf 103915728511141) (lf 139650460008506) (lf 103915728511141) (lf 103915728511141)) (node (lf 1712209) (lf 90169349013516) (lf 1712209) (lf 1712209)) (lf 140203907735759) (lf 3539321))) (node (node (node (lf 10403029131) (lf 9150485864056349065240) (lf 10403029131) (lf 10403029131)) (node (lf 1531963) (lf 9298023806540972556346) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 1062952877964492860) (lf 5973385241) (lf 5973385241)) (lf 136905775554793)) (node (node (lf 819738705199775878) (lf 9150593959243499175976) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12953575613) (lf 9298086864632337252424) (lf 12953575613) (lf 12953575613)) (lf 7852597349) (lf 3244301)) (node (node (lf 1384489) (lf 116561118134336) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 1728688) (lf 13758980235) (lf 13758980235)) (lf 15906726059) (lf 3539273)) (node (node (lf 132504104607917) (lf 138551887888456) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 103363488743436) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107185) (lf 6715371531134182948888))))))
set_option maxRecDepth 524288 in
private def p25347 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36ca726cdb50eb1392e16b8cee847f122c11f4e359c6a19da724c0d1020d391e1bd84c49b97132c34a8dca847f04246be8676847b08f4239823e9c2b38543394cef99de051a722c6691c47135c7114e43884a18c421c469185c61a42720c653059636fa71fc1471c7b365417c4e3b879a02c271ccd9305ed38de2f886b89c6b344c3ea4daf8ca636ba6d2c4830996369269fc42b1a7d1d2e3f4874a9c67109418784348e871fbc3a14e318faa19da3ccc7ef0f32116a717c6630cce13ea716c6cb0d9a15e428885c29c5712c46e14e298c5219da713c4d30832125427347618ec61d82712c7f50f1b1f343c64e238d421b9a710c05f0215372e36b8dcb09bd387e2438e1d8a8219ea26dc48107fe136a70dc42d098915ae296856a9c3301fc0074e17885e10ac0734e1588aa0d6a709c6610d15384620b84e69bff0ad46ff4de388ae041a3d6c05f020d1eae240840109b91c8e3ab875f0fde1eb439187ab1bc6051a707cdc101d638363d781470e5b1d8c39647458fb21d12705c1091c131e9c703c7d90e35381632f8e038cb613ea700c6a705761b2a3f3c7e90fce1afa6ffc6a70d9537f63ab875f0fde1eb439187ab028e37ee25284de9b27364c3f64df98bbe0f526fbc0ed05a637da6edcddb0e4537de24281231bd6051a6fac6ab0d5213ea6e8c42d0d52189a395c72b1ba20bda6f9c42b088937c618d84409bdf03cc6d94ded885611026bdc7ad0f5517ee2bc85fb1af537ae67a81089bd303ac6d94de788420ec2039c33f08e901c6038800300e5379635686a10589368e2aa8da29bc7113c26f4de18a7609243474ddf8cba135c31b863d0d421b946eec5d70bb613ea6edc7ef0f45376626f87a31baf1fbc39187ed1b591e4e23f84250f25375667082f51ba71eac6e8c7ad0ebd373e24d85610d1d373634a8ce11b86372e3d18dc98fde1fb26e3c5b10d9937163d18ce09b87196416c86d69b83121426f4dbf8dae1fb43f7875705e936f616884cb1b1e36bc3f3844d0fd236ee3d284de9b7319641678dae81b7037c06d800e9b6f0cf41b74db58fd21f9a6d9c2c90246051a3bcc7e90ef11e563ec87949b63109423c84391a2a33826d7c6951b1e1b5c3f387e90fe11e4e21c81090f261fa438c4dad9a0e051a6d5c6ad0cba36a626b82df0dcd369e29386e49b4b1af426f8d119a221f9a6d1c65d09ae153427d86ab0bae1b926d0c0ab0181367e21586410b0613ea6cec6370c7a13ea6cdc7ad0e5536663d587ad0fb9365e17a8d958e46364e3f787569b2303e433482409b1f1a5435e4d8d89221a2a6c5c33506b1362624784429b0f0c6c2214d8584b2122c0854d838102171a29bc5370a6a11d26c0c5850bc91a4635686690dcd08ce34882331ae711d429b8d728d2305dc13a865f0d2135fe02281789afb1f7438fc7ad0e3d35ee28485c29af315fc0db4d778af207da6adc52d032a356a693c46108c6349a3a8c7c50ea135d624d85670d1935ce02881789ae3021c0dc4d6f8c42086a3b5c7a10ed50e9e1d384c49adb0e942624d6b85ae27326b4c52909f5359e19f800e9acb123c23a46918a6e11d2344c68908c61a423dec7d10f791f3e096812b001d1bbe37780008e1f1c3c3e8874e87470e8c262473f8fc21cfa37ec10b0dfa1c8237cc4bf076118d631a80d90df21f3a6b1c50f02cd358628a81669abf013423a4d5d80a211d26adc04b02f135660658d3c9aaf16fc6aac57b0afa13120b9c4fb001e05cc27d800f0cd6354e07e82449aa314643108169000e086a39cc7350fc61ce26a7c57f0371353600281689a9700d428d832c8e2700d428d832e8df31be43894d498a1e058a3a0c7350fc61d026a3c465048935161bf83b09a87002c19f80e7093a0dba6a0cd17027d34fe24784449a7b188410e4d3b806a146c0b2472f8fa21cba0ddc589011606ea3dac5190c42087400381688de71bcc3da84ec8b8f16140dc45c58b8a13c42e34d398e0234de3f787228167116c39387d90f3502c60588009016534d631086488fff095c12782590ffd34ce421805f13f934c601d852302d934be2b481990a1207da696c08b0989117e22f845d010a02242624d2b8ca619ec17c8d298fae1f643ad4d2789a6139437284bf07a934963e6877c8ae3000c28b832e8adf15c4277856e9a47134c215848d08e93486269840906f60f5a1edc4d507b5347e2c285e69a3b0a7c1b8c6b10d5e13ea1b5c37108c20daa68dc51b02d1160e2c185810989346624e811a9a2f0494093800e9a2b1e94689c7e90f2534463f487a49a1f0dd41cb4d0d87060f72685c4d708ea1b7c2624d09892a134c20684e69a0f116436b4d0589aa0cf41bd840707ad0f6e19e83da9a071ab4374441389a6104c2734d018d4e1b3a67fc37b075933f63568625043933ee2c281bc8bd713dc27c86250bce1bb22f4c5eb09ea17a267cc48b01d609640a58cf7821633d639187ef0e2d33ce33482e899e3048c34f814919df1b5c39587ad0fed33b633584fa853306d40dc81290b0e162426242978532130c14b4ceb8a1615a2674c5a70b6e13ea673c5a90b7213ea672c48b04a619da671c2cd19b5338623c84c709bd337e26483fb09c1337642189ed049a271a66dc0f3028d336626483fb072d335e202848509c5335626483fb0107121426d407f80fe020c2624cd3806205a2668c0cb0435) (q (ReplayFast.packedGroup 6 0x110c314830d1cdd3d86256839a9ebf1e0c3bd8e6e9ebb018c07b8f3c9eb7177c3724e818b563a027acc02f06553d5e26083b09eab02ac0a44f53893e158c138868e9ea3131c23c83f3061e3afa6ddcdbb08713d3e197851307613d3619a8f0c99ff102c67f4f4b85c61bb27a4c65d0d1d3d1e3508f458cba1b92313c2150c4d3d0e230847102353d062ae84fa9e7f18a47004ecb8ef61e0c7654f3d893e09c408d4f3b8a360cc26a2c5b1082a02646a24f398f1a1ea279bc457077d3cd6169812319b53cb62c68f2c9e671744798c3c30782115c797c4af02893cb629d85f89e5715e42e14f2988de0f7271ace3508713c9e0688ee48def1bdc29e87809c17382c26e4f2585ae39f2791c0eb0156041c790ce070f153b662078ed89e3f0cd4055878b1e3b1dec1ad4de386ba0d6c2198de29e370e6c25686b89e331d4437a4ee5891218a4223830d06ba3b941ac4f1788ae042a78ac1710cd614e2789ce291be515f609482bb0d4e15f2788c1231d693bf634a86531df93c3e0758f0d81563a5a785c6ad0dcd3b0609486ad1d813c263568f078dce1b9416385c902960f04782c78d0e5101ce02480729e071dfc262457d8d9a1b2c26285110afa170a780c53b06b53bfe22c86769dfb174436a4efb88de1a3a77cc4bf07623bde1d6802f065d3bd625686d49de712c436b4ef180fe028a72fcd371b9238ae7158e5e9ddf12342734eed870217641ea4eeb9d9a330a774c6530da93b9e012806c9da7026476945c7810e171a3c5c7270f163a5a764c2d91d92370a772c4570ce2042a771ce2f0dc93b8601180a3001201b276fc69f1dbb194c36b4e7b8c5239ea76dc58307a20e12736c2531cd93b6619e83d69daf39543bf86ca9dab0c3c7614ed386fe0eba768c0ed04a6042a767c335077d3b36014832a9d9718c470ac5411c291f0607e87c09d931fdc6cd814a9d8f125c2734ec58d2a1ae2761c4c70c62338468acd1508691b1636284c49b77344c6dd47858f0a1e5a760c6e5078e13120b5c16b03493afe21b8d130f4a137275ec6531d771a5436b4eb98b2e17d275bc53b0d1938c628b832c8c9b0dec1ea46478c9a13cc323479388fe18c426784390f26344c22c8e309d6b1a7c1698cee9d67137468a84389d63160c2f34eaf8dee1e02756c6690dcd3aae286832c9aa705bc6a94e6f9cde19ca754c62919c93a9e377870a9d4b18c46724db19b62042a68dc0351a3536c67038db09d2336642714e6f88aa0d5a6fcc5410cf936c63d384e29b3f05146a1cd370f46138a698c5df1a5f1a843724cf19d061b923f7c37507791fa6019832c8fc716341d847e182721b2a3ecc33d06cd1f5e1288e908fa3009401484428f9b011c23a47c5864a37b23e0c0fb001d1efe31c8d9e8adf34bc2b74441885611023dbc0031a8517ae31185ea8f67048c73747b1898e36c23d0c2d719e11e7e2078df8831306246984439884a10e221ac42508691bc63e886f08e8f1f443a347758fc61dd23b3c7e30ecd1c363f1870c8f0b1f343c247078f9a1c1a22dc7d908b51e0e3ec87d68edf1fa43b747558fd21e0a259c7ef09651d263f7874886f31d541bc46fb8eaa1bea3cec7550f7d1db63aa876c8ee71e843b947118f8a1c42276c7e109d90cee3f0833a8ddf1f84377479b8fc21f02276c7b109d91e063db84ec8eeb1ecc27644b38f3a12ca3b7c79f0965116e3cd845a86f31e041bc433b8ede0cea3b9c77306751dc63b8833a8df71dd419d40018df6000237ac6f500011bc637880009c97194c115c69f0246392a066c621019a08ac10d4df1891e37c2672c65719c9369e26b8da69ce3127c7384d8988563622751c5191a693a862998d1e9a07135c6814d0d89aa3432313c42d0c4d033e21780ce89cf134c27344478856111a221c42b08850f5e26a83d687b313541ec43d589aa0f521eec4d507b91bb626b86ec8dcb135c37246e989ae1ba2373c4d70dcd1bae26b86ea9d3f1a847284e4585c239126e8c6631ba1104e24a84129d3b02340614e9b892218fc3454e9987f2165c6654e97828a3a5625783be9d27002c0734e9181da3a3e242810b1c12020a746c4850dfa3382745c77f1cae0cb2744c37b07611bf637e87ae9d0f126c742c5610d0d394e21586431ca5369e3338da69d07190c31d8ddc9d0316847174e7f89aa0cf423a4e1189a638423bcc3351a1e0d643bc87828efb1f3422a877d06b535f60858d7d0cf539f607581469b27364c17c4e7b81a237ca73cc75705ed1dfe35286a309f51dee3ec877a8ec716ac73c471b8e361f643ad82f48e431c841ac87630efd39e62d084fa9c831a7c72047ed8fde1fb436b4e779b3219ea73ac2490d150b5634f82d50cb21b5a6eccdd91ce7113c2268cee9ce31984134868e9cdf120c34f82d71bb139b632b867a8eef1e1c3bb4437884a10da220c4411be20c842e1491181562442735c5791c5d39a612b82f8888b12442224e678d1e14ac23a4e658cba1a2a37bc0010f421bda731c0eb0211398602e810a9cbf0b6466d469189ae1a426fcc33d1bf11c263b187088f0f1fbc3c34e5d9c0e1d6a222c42b088937c62158df09b0f10ac6c34e5b8ec20bea3e5c7cd0f95396623284730d15395e2d886c89cab197c2a686869ca70c842204e5189ae197437344458c7e1112727c75705f10f6e20783da9b2b0b2407582f51b2a) (ReplayFast.packedGroup 6 0x354069830d00aa040c69b87870eaa36d43c18df90cee19f44dd84550a760dac1ef8f0f137e101c4de859700ee031635c80931ec100f644d84851a6a288c26584df1136097c4e080ed0cae34d4511834d090a09243d187a50f4e1ea469b87831c0e1f2c70e8ce51cda27dc315862f0a7a042c0848377140a03141b984a70f320ccc01e80c714221dc420383d50eea17242c784050be9031e25780ed07760512062c89b090a0d3469a8a2304be270432b80ed0f461e9412487a70f063874672862b0c5e39b429e8e07021604241bb80131b92132c2f7831509da1dd438584390f3200f43b883b71dfa289426b80c70d32275416f80d9018a0acc7c385eb043510e6009842901b10c5644d8d351446132c12f89c101da121434b858f018e10a4502801301b21c543b68315080a2e2c5c983a9170d031e00987990ede00f406380d90e160484377437780261d54265859707f20ddc1ca83190eca1da427687110d2e036421480c70edd0dde253837506ee1e643c0803d0ee50d364a4889b090a09240bf84c719c21e943d38d131b6a1e0c1a686310cee10d421c867d08b2194432a80d50b260d441a98e8e8b2714042a487b90f7613b43b38697062e164c35c434d99c21e9c3c187a50eaa1e8c6e48d37084a226c2428d3504be09240bf89c90cae03b46728e6d0f3218cc687834d08c63cd471589dd14721e763568da8869b0ccc29d84c70f3a27fc1a68d989a1f148451884c707be3a344ff8549081e10543dc8a19141a0ce470580d501a610cc377808f1a1d3a361ef8d99869e3a3a3cec36f00aa3a32399c79d0e65226e1368d3502a609ac12f8249108620fc41e8831108a226c32b86311b3219da69ac26b02a609b475a825f106220fc69a88331f4a20f275ac15304da09ac12f8fb71a6a275c1808f911d691ef63de85489f6f09b412f8fb7138e288469a8fa513b53ede136825f1f6e2704819862919ca1f4c69b8d351e6a2752819cfb704be270413680ed1a6a3e4c4ea8e4b14493ede136825f098e3edc31490331a6a3e4c4db87b3139540ce7db862904da3e4c7e98d351f4a277a7dbcfb720633664672416b81da381c3a2810b044e01540b54fb7898e09b412f8d35136e1ecc09189cb1f220b1c7db8e7ca05f19646e54dbb898e36ea705c4c708f2382a69ac2b3060204a43538d34a05b16f43664e0b87f6382a815c375078140a62d986cca04f12fc374412b8256086a810c6a12041409617e86caa04728cc2a08a00a0431b2c17e8e22a03f165c34c86bea03b13e42e1501b824a0e142624fd59faa05323c2c4cd061e1e126f5c12305a6336e0798deb19b53c8e19a8f22a033167c35f50178c622872625cc4b202e319c0e68be0a02f07040e18bec9897312c5e981c7187d15a67eb856909ee1922749c0031d25405601890138a3205a2808c005001a039a7c8c2c11f261a8471186cd0c3a3e4275ac1231d69226e241889aa01f103c30b500d80be3a3a791c05f1e45402e25184de913711f4245889aa013133421c452b8a5614a423a5007898e10e27ebc50b1fad3ad651689d71452270c41f80eb0ca63ad2802c1c118d5400e2d885b301453fa67f484dca00314540f681689fff135c1764ffd94ce0b645a44ffb861e10da311c6ad1f0e1b9c3118cd09ff318846684ff783ba353a7fac4a5094633ba71ac47d0c62133c71a4ff381da08fa7f8c33d081e0dba7f7c40509c13e1e0948f8686470c8c0728d889fb30ad47ec4ef99c4e105c2d88ef91b8d3fb62d88cfe9fd7098c3308dce9fd31fb43d14fe79bb63ef27f2c31d0b5a0eb27f1ccf51e6938b63508301060a38b47118fe18d961b342d385111c5d3f7e6da87249fbb08543254fdb800a01b2709c2631c253f6616e830a9faf14243684fd59e0a0f0a69ace010d9a0a6c2888d349cc3096c7304fd399c23f4672f87a29f9f102c1ec4fcd99a2086c09f800d000e028a7e5c5490f7a1d3a7e4c25f04020c2a7e3cfa309bd3f16163830a9b3336646704fc380c203027e0c7af0e1203027dfc37109893ef626384dc9f77177c1ea4fb98bbe1baa7dbcddb19c13ed63148dfe9c5b1a8418083051c5a1ba27d9c3530bf13ec6109800e9f5f1b9c3758e650d1e1aac3548fad8a4e142c27d4fab80be3a7608380d11d3a04fa7d4c6a90c953e9e6fa86e49f4b33847d1c2d302461e8c69b8cda9f43131414e8f9f8b12022c0dc4f9d85be39aa7cdc7f31c553e6609182d70d3e37627cbc02d02d13e5637d80009cd73e4c16086a10d9a14447118e6b0dd13e4e35082c10d953e4628886489f1f01740758e8c9f1b0c1418086a11c461ba433386630d9a1b2c288857909f53e2e02e825b1d1d1dae3c0876b062d3e2633485e31efd3e1e356829a80ef1d546da80768be31a5432986b90ce617c436a4f8599c21e9c3c1867708b23a32797c0ab1e5e0f0278cc5670d1d02f605e8145011a047409f40778b2e1b0c35c84b1095a1a640a2839b055601dc0548f189f0702ac05e4f81815605127bfc2e11bea1b9a792c1231e493df62cb891e8faf01743eb4f7b8ac61a227bcc5e30bc213ea7bbc51306593dd61a384749e2303cc7884f7381563b3a3c2c4350f0a0e7a7b8c30d07653cde79b81449edf34dc0a44ceb8a1633ac27b86449edb145c1944f6b9af6137a7b4c61f0c893d9e35686ec9ecb0cf41ea4f639be6))) (q (ReplayFast.packedGroup 6 0x1a541688dd8a0b71cac0a444db89b60ffc3d487cb0bf1416633386631bea37743744d658856359282bcd370d3236cc0918453096541562628edb81123b6a1a3c04706c20d1a829c05f01814146152901ea09f12346f6504d89861b32825c2d71b59412622c8146a08f08042b181a89d1f0174747415782ae2f5c0e78bdc85230a44262503f8cd240fa822c12920871a9c2624f5585ae3d52623c493188d41062488442a07f03e423a4d879b0e051a81ec1db0b8540ee12c87648af73acc2df857b0dc93ae61fe8eb88fb3103c3ec443f887e0cba7d7c63f1c013d062a98f408d87125c32e8fae8d771aec25186c296e316642fa4b65894612c47074b6180aa030a5aecb7116c22d740e78b64a0730a747fbc0811fed40de2c584fa8e67020414f45478e66151a00ec02d003940d604081b482cb143c016816496f70bac14d4b6f96de07345bd4b85824639f25b9c50f0336009c0b24b7196e207440e68b8496e32dc40e98b72a0670684306820a94770b5c51d4d7d81d635f2818c0ab12f9409616882d912ad408626b900d8592400616889769fcf01140ba4fc78a5a05e2788c6591e213ef624086789f6f131c7cc416d89ae259c16b8988807700ec0b64fb585a62a02292c2d111cd05b6292816c9f4b021c67d48f987de101447c4f9188f23ef27c2c3ef09c5376e6ed814a9f0702ac45e4f7d808202ba7b0c49f0d1d35c62bf81db1ae13d7e6a5832d005206aa789c0ab07de350c0a44efd866a0fa41df4eb588e61b943738533047605f2759c5790b7d3a9e21183d49d23124431f8dec9d1b17741a083d49cf70dec20585ad064a0eb2716c3e71f051e1623d87849c47142428886869c3b12042714e0d8896115c70684dc9c17028409f4c71890e15047af4c55836e06f404081f8988f03842214c438f961ea25fec5130a2e1b425f4c35115e92f962db86cc97af2fa45fe8be5038a2f5a5fec1cb18852fa65fe8c55038631c25eecbdd038e07346234bdd97d207045ee4df98162014a6fbc08501592f3635086cc8043043c035401d8a2a059200cc01d004200645e6472f8e5e056a6d4c4791d65366638487ae9b0f11e47f34d0f829e343a69ac40909cd310e0e88c42807b00f413c4d0f820609e2678c2d319092e4e2c281b6970f120c2a18e7709bd05860cb8160913724f412988188ee3145466941638a2a058a33dc3fb080a22221ddc3bb0d9917ae1e084a789421372223c0d108710f3626484dc862b1214200805f09c63824768426b8c320f343084031806200d4221410382a6252c18a8b9302061e044a9416b8f02211a081c26b103200f4218815312960c542418b930cae03cc124816b0996137c3d38e0702161e8c69b876500720b1c0818f350c66118c24786e70d5a27643b889ce8207054c4a5816b09960c545c98483007a09ac12482010206129c26e844704d62062253c3df0cae120c26f87a70f0619ec29d86170bbe25141f189468207120c2538103088e137a081c10307de20ea253c0f30cae120c26e87a30f4e1e1c3c186770c5237c422388370206129c41d44ed81560efa223c0f30f461e9c7038d37090610c4319876502163cd42318039058e1b9c356893e85ab0b1c2e48d028207102c081416b92a205ac16a844709da054c4a5831517260b543c08a0f02a6252c18a8b930f02120c01e824909c617ac2008a008f0303cc32b848305b23fd433c42d5972603cc18a865702a6252c241826b0492211c16c82d51fea137a276cb9302a6252c18a848304d613242768679108d0b5632b87a30f4e37243c182d50cee3ed441946799fa2137a276c1531296132418a848309be111e0a9894b007a2e4c0798315090610c412487a30f4e34dc7038765021600e416c895282d72e4c079815312960c54241803d02d6132427684df088e1e9a01cc0131cfa052c090811f00723a9c06c44ed82a6252c2648b93062a120c1358f9d05fb3f1c419416b807a2e4c18a8153129609ac124816b10723e743c088331082195c2418f350ee21c9c41b87831c5237c20b5cb93062a195c0a9894b007a09240b5877105fa25142f58f9d139d111e12487830c663394231862920410bf612482d31e6a13b439384630f063aa4810416b82d6282435082c10d9a16f4716416b8d4205ac1608dc682d70bf4100815312961a8401e83151726195c24182491f3a27446fb82d31e6a0344393878302d614ec2ac8679113618a4812416b82d6352c5c3844685fb1a8401e848f1ca6226c17e86cd07761b2a5c9c25f12792e1e1dd8e830c21226e3508e230dd2175c71747818d42395c6e38e8305fa1ba23b9c40109c518ce3c18e070c651dc624183ff1d2238722f5c48f1be2361c31480d10bd51db63b685991ef91db6506859b12511da6394878d0e4e129e055833508b6129c1df476589160422319c48b0c66339238ac4ad077918ce73d81088bd7195c7f9459399ce1b322c7c6450a2e110a276c65709163cd4091872719b61e0c0688f12883f108420f8439891e361a015c02b005e110a1ddc6a11d0233c21bbce2f0dd50d360169000807b054c01e894a862b09b44a741038bbe0dec30b83d50a9e15642378fa6807b09b401e894e818f10048064077881e177c30b403d807a34d44a8403d807a131c1a6889b090a097c12482ef0c6240c467087931d863e143d187a50f4e) (q (ReplayFast.packedGroup 6 0x167466a87a31a6e254c399cf25127d1aee1fd84c9070e0b8433486e70dd61a4c2ef841b01622e2c65e8c2702861dbc1ba89468b3b04a4159813f011a33543d7870912860c4602f80c285031aec4e5403f899219b42ce803f1a7e362419082810e66324418887b30f7313243dc47b39c8a20ba188c66d10d219143d983111161324633686b50c8a0c4442387b99f322072399ccd50f461e9c69b8dc91c0e1ccc19dc0eb12a20b0419d47338c520d2433686b50c8a0c444a984b399aa1e946da87a31a6e132439943118cca13dc7bf4281856604a416e813f21061a9c81c403f8b3a00fc1408311099221144198e450f66211a188c66d105a0b7409482b31c021a9c366829b0b5608543244281850220cc259883c85031a444238281107900fe2ce8349007e0b0415982bd12a233543d28db50992324431889230712275201fccd50f4e381c3d18dc91a6e03ac2ce803f06220cee19d86531e4a41f41638e611f92231219dc0eb1cc20cec5c282c71c5a39147e488d48677277472289de862333543d38e0701d60d2476a8653062218a47008950862333543d787090f4e1e0c3d28d130f46120c33b867304b6252426483fb01d6109480484350f32041418885210a921ee406080ab01520cea76ac69105ba3984716cfc911ad00fe1a4803f125a324633686b50c8e33543d28db50f4634dc2648c911c5a1cce79287329c5b26a425989de992333543d28db509920b8433486e70d261ae42cf890b03fe324201fc92d04fe33543d28db50692132401f87338d2a3b54399403f99aa1e941fd80c5121603ac66a87a71c0e398434882dd0f4a344c1a484830992289446b84251c86034c06a825f025204fc046809d012e1f0401f864f1aa63ec4120403f87f633543d787090f4e1e0c3d18d3701d6120c33b86730f32041483f8521007e38b4539c0a71f2924b631889488e671e946da848309921a5435c859f1f9516761a4859d10623624190830d1a7e132424184df0f4634dc336909b0e660b0415986451ed229cc30e90910dcd1cce69f8d89061a0c8484d83230992120c26f87a50eaa1e8c69b8733136e3c945c282c7125a258a399c387025204fc84c863b0d4e1b342d990031f9a1cca84cc66d0c8a3da43109098a137132424184df0f4a1d543d18d370cda1ad43228f690c42187484d89b70566426284dcf25170a272c16386e6a13304a409f829b011a0b1c73e84af19b116762ce881aa11f07fc185459d8992120c26f87a31a6e16744e482c1211e18a47c98e0113963c944db508f9392132424184df0f4e1e0c3d18d370d76423c4db8b85058e24b673589648d77120c329889b0ced1676264848309be167425989c08b3b425c3d28db50b3a0a8415982bd0d76167c49650978c6227022cec7a51b6a120c26490970d2a1ae42cf859ca12f26dc847c66d007a272c4e083fb211d16762ce8fca9dab167435c43898d320e222d2c5a509f53b162318d468e1f135c16f86ad1a06422426285d70bbe0e12140c4c90906137c3d28db51d8a1c3c76a8280a07340e4366508f8992120c26f87a30f0e34dc3d2908d211e07fc31880c512153b7e16b8ede87130a9c80c42818992120c26f87a51b6a1e8c6e486311d863af434a8d8f06220e241408fcb8f4e1e0c3d28db50f46372432986951b1e19dc33986d50556096c28f8fca9d8b18c42cf8ec49c530924714470f8c621c3a84ac4bf0dc9424e2cf8093073529ce52087b314e542461638b8512a9423e16f8f9d1a06215c2e485df01d63cbc530508d85be0c2a387c6950906132426f8ec3096636943d283131a2636d41c48e430d72047c2cf82ab0e1e035a33ec30f19850e266da8d1309a211f43188435071219f268ac3f3061e345426e508b8dda12fc1ec83dd067a108a844c4d70d5a34b414e40678b3e1aea01bc067006d421e3188a1e8967134424184df084a3b0c31887a51b6a1e8c26881230d3212cc1c4c3890d714216022817c818b36d43aa84d10b3e0312841cf690c8a085414d43cd87f60f32831c49320c542060f480a2a0ff03ac0688105017911062478440a0fb2d9436b507b9cc638246e0507984b220da83bc0eb045541d616682c9148541ce1528d94a0e30e0c03980ac9c9b393417b506d800600140564dc386ea02ac0a28f05077d336e69b8dc920d91fb607582590fd90426076810919b61c5c2588dc91b8538fe09182c91c7d41be06e80e5001d1fb632982d105f238fc3ab84b10fd941b616887759dba12c473e45958b2a16443ba506b9a6e37240a484b11db935f62458d7ca0d3153c2ac8df4a03727bc31889e699170034217901a8c0f322c3038c8c97e3311c2498e3120c52f265f884331791033e07a80ce997f27ec2e889f498b72ee465f818d18b5419e234842d043a090a832ccad186210cc6504053867e014a63bc36f06d2143419840238082008c037428398ee32541418cb48cfb1094266876e8ceb19d4226867ca0c703846f950478cd2198c10d4ffb899a3fea80fc4d1203d39862458e609dab120476a4ec981e63b2281ec26d208d00962bf903c804300940104da9898e36a2761c4791d8539b62458e6c9da3122c768443f8a2e10fa75ac04f1d69058601381608f3f135c3cf4ebf88f2131c75f5061891a110a729c48f1ca5417e34f82cb1db9106620c85e68e2b174438a86d8a0bb) (ReplayFast.packedGroup 6 0x15043cb45d586ea3f8a2cac433193d16462c885950f8617524cdc9ab0bbe266a3decc4717e203843de50bf97e62ec405a8c1a8fab02ac1ba87d491bb095c12788dca17b124c5f890bb8fa2046a85cc2b7027d42de33482e31ecd1e5e2438796a16b03e4132811aa167360c14e50b18586155a857c6a105ca1b9a856ca1d0c6228aa855c0f900d2099468c509182520aec09f501989a20aa480c447d88fa4242854c487099a0c3c21a867106ad429e05588248fc312343f08df2a14b10447774d0185763402737c6290ce538f671e81488fab052c7828fe28f2f10d43cb8d131a4a1f5473750a38a8619d2850c5890709427e229883aa13b02c460f46ef81521bba84dc2d11d79426643582b7102d114e055837509a2048c16486990292114439284530edd0bc61788148a1233f3440c50878ec20bda81cc0ab017d3f8e1f383be9ee70fdc1ba8f729f9b3f8c4a0903904fe3f3449e50399fc61a4481c50858156251a841c093122124b64968950a0fb12346f95073a10e28c21cec4ad073940ee1fb80c2a07325043f68952a0570aa449540678552019a80ece070eb60bea78dc7551b6a3c6a80bc2531371402638080c09dd30ff40558ee8a00716341cc402b891a00ac3874ff3812630427f1c93f1c7e2502774c5d120561e3c3c6872d0fea05142588ee89f9b09640758fcc9c7f09640758e3e9f9b195c16682110eb60be27e5c707018129b612c848b0ca60b445364097812e1f026becd39017d1df66be877d0e393f162ef84111a5b349c27347459bba1b923a0c6690dc911461ba80ab07ce370c0a284510ede1c92309c5650c251bde34a8699150114fe6968298844f195c1278676844714fc37b421184b21e0c70387451cda339481d8d850446089c30d80c904221d040c44fb18c621af23f3c75909621f9a7cdc0ab028a3c148154f9581a20bf21ddc6a705760eec7004f8b8b721b3a3bacd371b921dd267dccfb0c3e049c2624f3b898604fa016c02d0f650cfe3e0833e9dc70964839428189de0a0276aca391d5718c45124ea580fa392e02080ac900f01844034e2d806a3cea6f5c5fd0dc9359618788629a072ff41944cf581a63aba648c51100492abe04980be94db19dc3e98d371b923bcc73e4a3f89e213cc35947bd805e04fa3b2c66b0cca339a0bacf690989013e0ba8177009e14da387c48d1be638c4830436586ca1f4419646238b36024c5f7461f811606f219fc33f1ac90e7e279901c87330e64250839e89eb13d416b82d314d913d655782d9147d11f60a9894a86770d8c75542fd88fa390a140c4f50b7d00fe2328463007e090a11fc61f0d6501ae020806a8357227c187888281f708f412280fb0439068e0d19085035508e60ec8280835303ac7c0416b847208dc23a410989e613e42df4039807206a4084816b007206a408480d1047e0bf20b5c0d1047e087c311816a847f03cc66a82531c121d92084c83f129a00e40d4833b01e6195c068848b04a608fc3de81090e1d1ef610f86228e1f1ef45a9462385660b7c31144b38cc6334211fc1a904a6122c4a680390676034411f8109096508fe12980f30cae1d9411f87170c5234dc7c98f35155912ce12980f3155e3cd467a8764871314540b4433b907e03441c3833b071204a415982530916405c215870f145a042616c81088713195c1298ff286770344129848b1bd6275a0d4c94d007206a44a542818102028a0d4c81919aa1e9c3c1833b03520e244e48e011f3a18a414043898906034466a87a71c0e398c12d82b305ba3f2445a41a9867624f424180d119aa1e9c7038e630f4a344c2648e4304b60e244a481a9040222d20d4c48301a233543d38e071cc6096c45a82b305ba039424180d119aa1e9c7038e63025203ac08380550492017c25989430c52123c2b28ded035606a4190817102de05a41b8906f120306c414e43898d22254a19dc48301a233543d38e071cc6096c12487a31a6e0e2419d89c9136e230c1608b8504023f1219dccd50f4e381c3d18dc91a6e0cea1c4c48301a233543d38e071cc6096c12487a51b6a1e8c69b84c912020e225c5ce4b136d0e264db88c3170a0e2410082c712320af4185490181d624045c1ce4b127d240624180d119aa1e9c7038e6304b61e8c3c38d3701d6254c17086690dd617242ef81391f9223341fd8f2e8f7b3cfc11f47b38a32059a319c7271f3501de2ef80768b1f163c480459d8e4e381c730458f9fc639822abc5b3179900e601c894a884f194c83b434f89aa0cf46b242ad8b1e37ca01fc16f001d00e601f894d10320ab4241825319aa1e9c7038e631da2004c3c18ce50c5239b427f865701e61e8c69b84c90cf200e42ab834f0f32109421384290c69155e79a85571516380458a45579f26263a01cccd50f4e094c07987a31a6e3cd43c384c9090619e401c863308c60c544e7879d14010ab666a87a70f063394314821f0cda0d2469f803d0906094c66a87a70f063394736865701e61e8c69b8f350f0e132433c8039055a0b0415989dc855b13fc24184c919322e0c15687990e9e14841fd8f8b0f7900e624182531c0e398c7688f350f0603cc75289d500722894163859c80ef1e7c03b84bf0702155c77146bb85be340a17ec48309920bf22cec3fb1a0617242ef8f2f13310c460468310807f20644a6893d19aa1e9401f86bb07f6)))) (q (q (ReplayFast.packedGroup 6 0x18bc16d82b305be3e1c106805700b31a4449e40578c6203ac2418f6f0f4e381c3c187a30e8634dc18a865704a639b4768822520f6062429e805700b21cd439b870d01b210a408f8799028a02ac37d46e985b604a435682df05660a7426b86e90dce11a43338e471a3d1f8e1f78f2e8de702ac798462f85b63e744a8462b84b62e1a16dc14f05b6206219cc2e110350b6e49f86f305b60ce45c282c71cd6254219cc7271a6e1e0c3d18cd519ae2c947228f931d52295216dc6f3029e0bbc26c90fb127e048c07584831ede1e8c69b81450f4e381c26587a51b6a1ea43e587551c1e0b1c16d86f309b2101419c45cd8b2e251219cc0a5128a407c2cb82a11d721724845846f07ba0dcc260839b011a02d4724813e8447116407880ef044619ca16dc6f3029e0bbc24184d905b6048c19c8039162e22241f780ab01d6367a19cc483080a138c3d18d370246053c19c8483107644b441c4339824603ac19bd08502890b6e17784d905b600e454842db8da6120c20284e30f4e1e0c40e82db12ea39147c9862922810b6e2658483080a138c3d38e070f061e946da87a30f0e34dc17789d3015603ac0a284b105b61ae42cb8a8d1e1e3cbc22a8e3685b703ac0a2811f0242052c315862f13a63c3c7978339066e173416d46f3829e450c4a686f31032120c20284e30f4634dc09187a71c0e1dec3c180eb028a029405589471a0a25bc4c7805f0a8238546f187e292df120c20284e30f4e381c3bd878312de250c70ac05f1c2925be31887e39286017c08380d11dca2522379c14f0de620723a9c45707851bce36982ef0de61f8c4ba80eb0906101427187a71c0e1dec3c1896900be1504083835b1d96034422a875312dd3abe83f81068fc70dec241840509c61ea43e587af0e12101c6829145014a172405f85f5011a1f8a379c483080a138c3d38e070f061e946da87a30f0e34dc4ba84cb0de625b23a9cee50ce51bce07580ab1e1e3cbc0a2814b08aa0ce419b85cd0962048408f8e370c5618bc16dc6f31d5e1d4c02c8ed105b5452605085bb03f2146c1d94e379c6e19ca8a3c31d0b760eca8a2c37b080e3d928a1c14f090639147c98e6b0c520b1c4a6840509c61e8c3d38d370f0644cc40e914199ca255289fc37b0b7a028436686d10762101c21f513d8b620dec2058cff1d1a0ec409d8dc717fa1dfa253c7291a6e1e343d184a7077d44ee26a8e8d1c3544e61248e62a26f0514075882ea26b12fc1d88415087f130c25f843f027d3a0673582c71c8a120c8998d370f460f3474051339e6a2e1440d4e818d42371c3668e811eb6264a79cc6e50dce172416385eb0292129425784dd1e720f02896c3ef099213743d18d370f0e44b27dfce7b1f7d3bb6205837b1d1a135419e8eed1c3616b418e8cfe9c3713ec1b88e1a85ab0fbc05582d50bd61e8c0a29131894a137216ac0ab1a6e1e1c0a582d51e5d44be33482e10dd544b61ba80ab1e6d3ee63348fb9133d1e7e2ef80770f3e0c0c813512b87be0fbc2008b3f162a0dec894c31b087204dc1d74f7f8bd63dfa7f2c1451e5e12943c387a301053dfe091814501d620b22b6cfbb08de15b47ad45eb8e5234dc3c687a30bd5185e17086690dd6177c2ed86e7097e0f7c1f784011efe3f9457f456d881612fc2ef8e8d0f3e1bac18186150c2e16b4834856c9f770dec2058fbaa24f38042ab86cd224a16ac27b842d0c4214fc68e51258d9a1b2c2d5864899db03e4249832508ea199467644db8a82136a70cc46b01ee3862891c34108e937466e88ddc9cdf39bc36551218d42371a82cd0590dcd0cc62898330a23f2ba42138a7a918f20d412d88c6a2230b348884f4b8cd23d2a88ec9d914663edc50f443f876600cc21f511b85460bda879c3ff09c51f4e3e990f30fb944665078f511449445e3d18e1c8a4b0b242924e31888638c46f95115868e11d27b5cf6b0ebd35966b2885ea227095c12c87fca2230b444b2510d89064432887c0f3059a052a886c7570ebe43ce6e48d7b21e541d61689074a2170b241688a8a80a705bc0295109814a3412883c5430bed44164e88d0513a5395e3508e56a2070cd41f0835886d30ccc1b4417b809605ea880c5130a2237b23c7c78f0e5a051287fc5130b811e463c88434a1fb0b4c7074f1b9c5e11d21fcc4cb090600e42cb83f909ba3c6c3d250fb8072282287cc0eb19ee051287bc2a70d7d383e2658e0ea0f7132c83d43f58c620fd287ac0eb01e6215a879d00b1db93d3e7a783aea1e310041ac4d7d9afa0522877c4831ede43b63d7876121d7093c16682f89b0b1c5c6c250e989063dbc3d7876105920a9417b50e78996166426d50e58e16035a871c1231ea9438615482f6a1bf02940a450dd81560b2482d407f80fe0e1286dc04b01591cae39581469bf7114c4494cdb89060b4432980eb19b62d943d18dfb19dd436626782fca1af0c6c62350d588ce1312869c31b06d5434612c8d94a19f1c8c17b50cd8156416a865c129098943260558a10867f0c8c19f906e844f089c3e987dd1a6e35ec6fd8ce2a18f0b14862c5b501420ec27b7c4cb09bd396e7b787568fbf396c3ef50c38f0e3cba77fc44f1dfd43061688dca8f2f0b244ba43f587ea1e5a7f1c2d112a53aae12782591061327e84d8eaa88fb11f40a8894a94770b2416689b693570b6451d47c3861e27823cbc4cd061e) (q (ReplayFast.packedGroup 6 0x124c24183e9066a1f8c1ac854500aa42d448483f91b49359e0948799104e038486b90630c5215b468f8d530cda0e944d0832589aa0c921d2c3e90749354e2418b151ede43a43d18a8b025212cc58083f91b4a0a841548e0b1269347e623830d20c618a4070849301f2120c1688d1f0ee634fe24186530f461e9c69b8dc90f061dec76e8677096209240a3811b08ae01548784d1f8906194c1688dcb21ae27fa688cd9b21bd33fe8488e0101a218a48034ce5858644fa5c7c4b314352e1e57084011707311c18d8ac4964b10042028ac0963310145734b1787de2b4a298c6e506fa14c42f34a9188ba10bc52a800e94e70ecc1da837b084129766248c5f03962f7a08ac675195a0d4c08a8bc2864b418c62383251ed20d2a0b7cb8d0989018e07c8a5500c605bc2308df894ab018c85a496f8a663a8467484fb06f61b3c109c5170765033e10980ce92d704a409d80a12165209e01b84d902a91f8e3bd878309263d8a032c065001d1eee3298e6e8f3f0dec1ec456d890624f4079856d0f311e7620284e28f3300dc4a04549849e120c07985488ecf04a485c47539ede43cc5294743854e166434c84cb1ede344435f4737a12e27221d2c42b188e418c19283ab074a3da45c784c48e6b131c21a473386f643541ee470d82460b2426390ce8c2f185c26246e98d32166487b46bb8d4e185c1d3462f880a0fbc52e4617840e2dfa2f8c2a105ed17361f790388adb093c2a4c2cd1bfa0be2247d0ef12790da61bd840b07610d2e2158d6d188d0c5e080815485ab2b1425983e915b1057e40e8fb7104d02f63fb8401007335ec271403780ae00dc0a780bd09b20bbc2f78039128902f616a80bd058200dc6e386a7062d02f601b82d5062e03ac24189511ede1e8c3d387af1a6e381c3848e6102be0d2c09482b3087203ac2598943128e017c05e434b9ede1e9c70387a30f0e34dc09480eb01a2041c02a805f09660da41a5894286d3233446483ef01563a5c20a831b091e0da20afc2d50ca6254407580370bde13640a782ef0072057c4a4453d814a14861bd8fce82bf120c7b787a70f061e9468987a30c6219cc33b825b02bd12ce21584d506f6102c7468fbe85ab0b5402b446d89aa391a1fcc3ef01561e1c69b84b1095a3cda1a5c4150aca434a16ac2d512a50cfe7218a24862b13541bd840b1d1a33fc2d685a31c3502f61f780ab01790b7e67084e322562d2216ac4d9029e0bbc01b85ef00720b541608f9d22420d2c4b542d5867e00dc26c814f05de17bc01c84830cda0c5416a846d02520acc35682df0f3a1aec7c3829d08c6198c2eb821b07f2003484681ff037111b601b84d9029e0bbc2f78039067e0c5449f42d581d6120c4ee812905661ab416f879d0d763e1c14e86630b92177c2eb821b19a20b540068b191c1606e218ac123062a383c214c2d312790c5609184830cda0c542b6896305a63c4c50c43f9849200f483d80d105590d2e73582c70906048c7898e80862b120c52b83150246295c57b82d30f3e3c4c58c433f806e03ac26c814f05de17bc01c84830d2219a41708e450dd617242ef833f06963dbc271861715290d2e07587a31a6e1e1c3f189d2867f0b8433486eb0bbe1724722848306960cfc4cb434b89063dbc3d18d370f0e1f8c4a3433f85c219a437585c91c8a3ee430b80ab1efd00de01b894c86470dec203912885b7100402f8db0806f053c01b881882e702ac799403782e6132c01b840501d6120c7b787a71c0e1dec3c187a51b6a1e8c6e489530be218c44a4834b128618a42418f6f0f521f2c69f8df101a241ec33885cd0bf105ce01b817312a61e0449e4173890603ac16d840519ae1e9c3c1877b1c0e0d2c7308037067e0c8c4a9894301d622d416e82b3025210ac12f894512a23ba435389470536135410a8213098a0e0c1c081728647120c075840519ae1e9c3c1877b1c0e0d2c3d187871a6e254c3298943025210ac0758323091e10e46f8831b01a2037431481070ce6015429d836d066611b419e8d671e1e28641bf90428697017c70a8f27020d05ce729832302e50cfe4a9831781d62e0a16dc31712a2252415980eb19ae1e9c3d787090ef61e0c3d18d37080a120c21282db0ca61e6479f8e151b5219dc33980d501a641fc29e80ab015229ca190c57f1fee06e48089090862f335c3d18d370e660b6e01b8952844b32d435b8cca841b034409b8f711d7d06263a987e282bf132c24184251c863b0c3cc801f0a0214841a58549062e03663b387ba806f00dc02bc14f103100de0a782ef09b21ba487d80570dd2120c3178f6f0f4e1e0c16d82b305be3e1c094814f05de136401b80d907f2057c04685c9027e12cc7b340d999ca26f201bc03708560b7c09482b321121ab414e84d7098a16241c284831ede1e9c3c1877b080a38547c386691e9608542e48f7902be27cc19f83211b1100de2418f6f0f4e1e0c6728037138200dc3568f4b0b92057c502403789063dbc3d387830ef6101470a8ce51c0e03ac73087a51a26132c7218ec301a20c3449e840509061ab416f8f6f0f4e1e0c06c87a90f961e8c3c38d3702520acc14e8f870cd23d2c10a82130b921f8c5b8890b0362057c4658d53031200da0afc4831ede1ea43e58eb8806f27cc501800f1ef2057c01b4189813a003a06cc2490cee193c37340578dd2053c17784d921f6) (ReplayFast.packedGroup 6 0x1e641a482c900720cfc350856d0cd2448472b82a10dca3a0c1ff8ce112910ffe84387ae86930cfc2b684d9006e055407c803909060d2467084e307fe04dc0708139022204bc89084db080a2a8a2d1cf790dc90d2601c833f0ada136401b815501f21e643d7876106920ffc09b8139022204bc49f84db8cd21a841718f4b05360a7410a82450b0a25ba1ffc56d00720cfc49f835785fa42421a4c6a10cd2448415086e7058e0bda19fc799067e43a44a8433f89b200dc0aa80390ada120c19f8f6f19c2138c3488aa70802435c544433f8f4a344c2b684d9006e055401c833f01a2038434889d521b2277219fc037007215b419f8349027e0d5c15b893e86af04fc34882c4869304a449f433f927e0bf633482e30d5a25ac7b34223880a2692067c0a50592120c067911b12223414202890f0a8219cc1ab835b0c5202d45e441759c16048c16487a31a6e05243d7876109ae446c488811586f6185a067d11b1229027e3d787610592446c4894099838e31aa031c5b5076100e64a9811502ea1e641c380370cda018c03282d1221a120c88e8039098e33847cc87a30f4e3724835878301563b74052910505ee1a4c4e782a10a821eea01cc48313aa3b7c20280390fed019609486a7057638043668be50b4e16f4324842d0c420a7c10381b90a7e3fdc002808709aa2da45b5838916de2442031c79902ea018c329848300ca1e8c67084e313aa10041f787a113ee4424508406585a2194c2418dc920d63b7482f86db014a12c42e48f130a42274a031c56d0f32209c0ba81150b620b4432984830d4e0aec367862900c6137c67084e309461b5c3f987830cee19cc124853b00ca10044fb4063857616c435386cf0c520b4432984830f461e943d38dc920d6344c3c186db014a19dc2e482570a423e0c03180d1200e4322031c129019e424404c809f00c6003a032c4151a8a019408787b701b5019609480f9019e424468c809f00c904560ba88270f3215b42418115044615143d187a50f4e372468987831472132c8748c9f05fa2ad45548f9506910bf62658a2514660cfc17e902314020344873892b074b02843b3433f944a28cc17e833f01a242ac46b43498906136426590e90b462aa439a830d067e0ffc1a4854109b6439c2c68931014229ca19fc2572145088e241865305a2372c17887a31b9241ac76e905f0db6029434985c9044641cc2e88a1909aa0dec1ee8467098a04a44ee422385a2120c3298dcb05e21e8c69b8dc91dba12c40a3869d0d361e9c3c187a51a2641ac5188a23014e1ec439a801f04450bc667084e3080a2d0208ac1750f320e9476a833f090605d43cc88270cda0e942a287a70f061e9468987a30c8e28e42008ccd08161e1c69b8483144a286c39a80ab07f2045477e8da5095e0bc219fc48302ea1e641d285451daa0cfa2d1d0e90c622aa22a2cf6f19c22d2219fc56d0f32209c0ba83a50f4a1e9c3c1833f147243a44ef433f8cda191c68980f9090604a4500849d082a33342d184cb0a8a42ac068833e8b470fbc7768b3e8a8b33345cc84830a8a193c73f83ef1435151633b825711ad0ffe54590ab11cd0e96241865305a2372c1ff877305a2194c1d243ff8906194c1688dcb07fe137c67084e3094a128c58383ef0dae2ccc3fb837b1a223b621ffc2d10906194c6e583a58f46372483586db014a1724290823f815628620bac56d104e03e43cc848321ae08fc0ba83a514021dcc86b90630c5205d407c83a51402311c18687a707fe28ca1d2cc47061a418c31480e10926120c16883a50ee60b4469f43a5a1ae120c1d284e30a4b10144fd43a58ca6435c07087a31b923b7482f86db0d2632fc4e784d502520c961a5909082eb311c18690630c52435c070849309060c9429281751ede43cc5ab41758926038486b90630c52311c18683250a2e10ac33687a30f4e34dc3c383a507fe2d5c59d90e909aa0dec55a812902e90ffe1ff8c708a4b124c07090d720c618a4623830d14020c96241865305a2372c19284e308020fa62028b0e864b120c32982d11b9603e43d187a71a6e37243c1877b1dba19dc2588249028e046c22b805521e2263a11fc8270f3215b4241823f07d2138c200832521ae28021f4c56d0f32209c11f83250b62311c18690630a2e18a486b80e108561e8c3d38d370f0e28041d28a1b09aa0dec2058e8d076204c478143a58ef61e0c24980f909060fa419a835900aa046c1248eff1e190c968318c47061a18a486b80e1092603e4241865305a20c9426f84e3094a128c1ef86d70fe61fdc3c18d9b0cee052412b8401188e0c9c831851721ae0384249842b11920b7c52a84d506f63a3468b8f02864b0b4432984830f461e9c69b8dc920d61e0c3bd8edd0db6029433b84b10b9209240a385210236115c02a90f105bf02ac4fa423f904e1e642b684831a3e08fc7b782de847f1e6441380e121ae418c3148c470ada347c6a983270856359c19283a51b1213541bd840b0762168c11f84c5024e0494007834319d90e963d3877b188e0c34831862901c2124c24183e9066a24243f183590542151402a813f216a04742928f12864b359c3cc882701c2435c83186290ada347c6a9866d02620e941928d89954243a459f4d678f32209c07090d720c618a4623856d1a3e354c18681291ace04fc15084b3143624263d3877b0f46))) (q (q (ReplayFast.packedGroup 6 0x178c6ce469b89ae0ec41d785131c3519ce12582f88c2f1b6c22a87148b4f169c51c45f1859a01622dbc13f067a0a843148dbc874f1c5c7038d370f4e0e9a2d3c6a70576371a2d1c717021515b61868734844f089c01284d902aa36ac4a745498996131c5a243ed80ba0fb2298c4050fad0fce6bd8d9b074f37042528e7c8643121407582d90cb219e45b284a519dd089e11386a7057613640aa8129004a253c7d78dff0d9a16f4190890b053a0a7c16e83031ade35445c0842f074e312a1b7c65919dd0cf62488df2844f089c26c8155004a2064159812901d612141b787a30f4e1ebc69b87871c0e1c244a7894d080a254c19e88b500ba3a7219ec0eb02e6251c74e805500be250c24d856706790dbe2428cd71ede28c202dc05b01aa041a178cf6f05e10cf619e840706dd0fb6128810a87b703ac3d787090f4e381c3d18d371d5e042a113c4d902aa00941f98129044e33841ed83ef08020fb42598eed13ed089e15982dd0252253c13186610616373c0ff84ad10321ebc38487a30f0e34dc0758227128d12b626a837b08163a341a48e1b0aaa16b4344848f8a2e0eb2113c3b707de3d34058822712390fce1f987a3103212147b7895087e734dc6e4893d1c56254a1f6ca1900a620ea1edc4e309c212141ddc4cb10890e760558ec8869f3bb42598b0486931ac42ec803884af372469b8e2b1341089e05585cd184e30840e9860b185106c63c38d370156052c0a484571d29036e075814a819f372469b8e2b1365014e2428f6e807313541bd840b21aa193201bc405006d00964138799024a009401c82270362251449f84830992137c3d18d370592048c0a480a51b66116422b87af0ec21e9c3bd87830f4a344c07c86690d420fec88d912d1cd20be417b890b128e22d415080cf129242a44a1849d21560cf403480531cfe034406d842d1b5234347bc86291f15033e1a780ce844f1e6401280390d2206c624181b10992137c876893c836315244de411582520aec35084d70776449a04fd017106900de6e984e2804b254c012879900720b448868037013e0be408a84c9028f3e6449f41158f020fcc4e880e11f3202f62638a04806f1e64168848f0ca6009401c8483006e19dc314809f20c60fb405e409f99b61ee441c40378f320b442478653004a00e42418037022a033c05e84c907f6137c7cc8fe90f4a1e9c4e789d50962344c3bd809e817b27447db80bc819f038406741158f0203a407c8b8a806f336c3dc834a804b1e640928039006e120c33681290d4e0aec1a48827028e380436686290b1a14441138025036204545078649099218841cf84df053e1e940ee8d1319fe289208ac2bb0252120c62380e1061a424404681150992137c3d2875507f60e6208ac483164e296420280f9022a138a0d8c2571466272c46b8405215603440708da914490096241866d1c0218a411386a705761b34288858d093a04a432982d1091e19dc124839d0c9210b430e8621073e0a7c14d8025036207741758b81212203e4121847500a2036a1cec483188e0384186909107e6023426484df0f461e946e48755073a3b720a3c14712a50456831862909061e9c3d787830e1219dc2e6864f022a2c6a0a3c79905a2443417c8483007204943cc8827069212b44a284c909be1e8c69b82d11b923b74258814701d2194c36d85c920d602941ed87a51a26092412b8f8300d2346409b8cff129112b6168848f0f02194c2419063188e0384314830d2122023433b83f30992137c3d187a51b921d5476e84ad19b1123e24187d287e7095c4de90ab11950d2e12c8838869304943cc8039104e0aec09487bd0906251426484df0f4a1d541a5834907db120c26484df0f5e1d8416882f88697120c26484df0f4e1dec3d28d130eaa1e8c6e483fb06920b4476e84b11c1a252485489428693132415d86a7144a280488c83f3061e3454068862921221b3c0469002817b120c5478af1017a417a19fc2a11e75088e232824682eb1ab409484d7053a14fc6c184691ecd049601b895112820494874893e824b2504092869109063dbc3d18dc92136254a092c48f1281045621584931cfe1ef2067d0631c5242f204fce0d215100e601c84d7006e120c26c8155067e1a841a48617013e04dc07080df027204bc0678ce109c60f7c0ba837b098a0ec47a7842d0b6e3de48a240cf81a209fc24187a51a26252480386290d9e16f43b88d79040e312c485409f8c2e00e419f86a10ada136401b815501f219a426b8483013e338427180cf02660b0c08a82230d42135c2158493098a14c423a40cf8906027c27183df19c2185c19f856d09b200dc0aa80390cd2033c09f84c10762049411185b70d42418c31d85a2824b0f7c09f84c10762169c1d780f90cd20494111417594220fb450f4125897a1a8426b8493064e11d468b86e5068a179a067c483013e138c670861700720cfc35084d9006e055426b81310696088a04fc79906920b243d787610be21e641a482c902461e8c69b81491b66116422b87af0ec21e9c3bd87830c2e00e419f86a109b200dc0aa856d02ea04fc25e84c1024e04943398ce5040e033c07c866909ae027c2498c47064e11d41a1800e8ce719cc34d90ab0b7a379a0bac13102e91a6e16481230f4634dc0a483ff05462442339c2c902461e8c3d78d370ec205247348f828c2f) (ReplayFast.packedGroup 6 0xe9406f81111e92373c2aa86010f710fa62658b6915460bdc6fe847913310ee62658b69137d0eae3df9062873b132c067812900a21ab41a38025142e132c2f88b68868f177c01c40cf80a21ab4113814f019e19747a28f0b0bbe0b1c5b4897c819f00943b9822680a3089c012814f00a2254c09480cf129e127c1ce8987075619841348e710d16142c1a3864b085a1abc236899e868f03e4094842b188e03841d2811b040e2e0423a852b068e0dc423643ab8756272472f87a319c2288a1d5c1290856435c1d5846d0d260b441dc841f01e6196467784a509c21eac1f4441f94de294c2408752877331c43d143ab94c23f44614439d893e04a41ce80f90cc209a4738868b0a1618a44a08dbd05420aa41d58fdd048614b41b8864b085a11b44a343ab893e04a407083ab074a2494202820719110e761dc8129083e0e746e6893c873b1a54265839d08623fbc3d58a651606442476444318f46397c4e0439d89962cbc1ce8a5a883f418c07090d70c5216da1dcc3b909960fe46e6895687f32b7458284050f750ee626590d7164a13843d18e5f13710e76202834f9cbe1eea067c4d9076e033c24f834f073a03e433082691ce21a2c28583b91fba090c05883f90156306a1fcc19504110ee61db80e1083e0e9405885e9040e306c64783b919110e7652687bd0f46435c1ce82d117310e7658c8e1d15890d3e2658b6b1281033e1ce834e80a3033c02889b485ab0cd4253405180a2033c0128a3480a3089c24f80cf029e04a42d382d501f219841348e711ea61a2c6e7854d0aaa3f74121817900120114028857106e2046c09b8139053e192c21684f908ea06e425a85b507650d3e57583ef05a22da459385490f46435c70e8b10819f089c0a78025019e0d3c1fc8937146d0fe607c84cb096626ca1a7c227019e03e40a78129004a1cd41a7849f0cc209a473883f91ea6373c345854d0aaa18a47ee824302f212b40228a8f12fa046c7b78b8f01a21ec21a7c025044e053c06787350d2a04a4218834f0f4634dc6e4877305a21b6468385c9029614f450b4773829e27b239ac0f909960e74259c49f0cc209a473883f90d1615547ee8241058e2da21cec4cb16d627b2067c227029e04a401287350ee6033c1ce893111961e8c25983a5022212b412b8a62919704a46708f6f14d22cd422782cd06f60d2449d44b38f5e1d845a490e1122d0e76094842b073a1a4c2368a1a819f29c459e84b3069e033c3d14773876e1dcc46580b112dd232e26590d712251dce2658b1b16d11cd6113814f0252009434a8a4b0e6a127c1ce877311960e945b281110959232e1688695119633847b7844f089a120436b87f70ff2366c3b0814b014a24ca465c2d10d2a1e8c5c78d371b92397c23c86d91a0e232c2e4814b05520294290892e8e6b292c0948431069e1e8c72f89c6869f33847b78b3109020d3a218c1290862418c0708629074a1cd46de82a9096624e2525c69514960e745a04a4b8996292c16c8b6894972dac5254b6f889e11347fa42d584d203e424f8129188e038486b830d023612cc02a8a1917160b541688b69094a128c64f870116dd327e1688dd685ab2b1416a8e1c97171e8c3d3877b17162b1416a84811b15169e09485a7136a1ef463887a319c22ccc7768c23160d31c672f8962979305240a584b11a0d1ef652687a319c2299c7fe87bc949b397c5268b8b87de0b440d845a78252435c2d38b8b1792397c3d184b318532bfc611c4011c392f262598a6097172e2c1688b270f462e665b484a301560fbc7648e1d14a52e2e5268ac505aa397c88b493784d2198424f812917162682499c93706f624ca5c7c2d10d2a1e8c69b8dc91a0e1b644cc814b0b9214f25c5c4d506f6102c1a48e8d1c3615542d6848f0d192dbe05583ef01812dae1688b6987de13840d887a287f304a483180e10c520e9425983f912fa2a8c6de89a095470aa449043f98996250455183ef09c21e8c3d28db520560fe2551cdbd0552242a4b5c3b107be083249dc129166a3bb42058b09227612042d68dfd07624384050893a926724dc76c90e1126524de8708936926326243b9c4cb12d6255c6e68eed12610e76094906301c2435c314839d0ee616dc5c7477382522a8c3b984cb0cf212044f04aa3896629121cec4cb073a244c2dbc5b701422a8a489ca011226272a551cdbd15460aa4860848112390e764f8839d13712d964cc8dcd12b525be17584cb168225bc67087a307de06c45a4c2cd12c925be534896f01560fbc166841518452d0634a902516922d046704b49873a25724b5c96b15a52d063d18b2787de06c258dd02513112c165718e5f148d2bc66708b1709c12a8e1688459089a19646fe90e112312a3e240847915f125be5348913161125ae6e68a449263291c7de8abe87f30fe435e43ab827e0eac221491381e60fbc05584810f560cd43d184a70f0e3a5a488c7ab07de2c02487c54d0cbe1a3c18486189213158c34748ef9a6e372436c86db09624122465cdbd0c520b446e588270c9e39d417a482785a21d5c3af8dfd1b9235ec8058d068fc707d46b081ee8fa7197c34747bd81560fbc76481b109461eee3d184e08f730cbc1da47b78d4e40b23d0c05f11dd1e662a8868e820f382408347818d2a1afa3b9c4b315b51cd656f84b315ad1c5602f88f08d6310bc216821a8d3b)) (q (ReplayFast.packedGroup 6 0x105426c81550692218405583ef06af02c4613434981d60d2472f8976869312143d38e070f4a344c1a4824904da098c085805d11b10d2624d85611b9e1a2423786610c520d9c2b68a3c82bf0bf4008815f068f33846118a8482bf004417e834702be21aa1a3c01100720bf41a3840b06f60d2409d89cf075e3d3c200805f00522ef21a4c48501d625a4200805f05b60f6c5de8249014a01c41eb856308c23bea1a3c81d00ca1e1c69b80eb139e3d344e942fd9a6e13640aa803902e6048c02a8f3505fa0d1c0529136868f39ec1bd840b1d1a124429085d912ca13ec31c8e12864b308c441805316290bf669b8055108e089e09180eb041b05140558a1a8043124420a8561063610e41b5836708de011c347826d004105ce008893e819f0b042d8863f0da101961f78401150501560918dc91a6e1a7c8254051804a00444b94039804a253a008c01100720aec89082270252015402880f906ae0bf408884da80ab135c15d912102521a9c0a7865d1c021b3431b85bd19d2369c7b081110d764242028c011007204a435382bb044e0094032846d085a01445f28f7880a304a400886a7004a089c01c806508da11a426b80551442131c02880f3138d019626b80550d4e019451084c703122672032c6a705763f8202ac6a7025203841924039802200e42e48227019e0aec35380551b8e03c43308269025203e410682c712a623bc3d18ce10862287a02ac227029e004402a82bb0d4e04a403283aa819f015409480110d4e0aec113814f004a0e746e380f102e5015601c85c900220aec3538227029e04a401280cf01f226146e380f10cc209a410682c704ae01544c442578f4633844bf40559b921b6436d897f00aa260a106c29d048a14cc6c0406586f611b421580650b62102c1a483150d9e145c89d40cf8072172400886a70576089c0a78025130a371c0788b1b1312033c3d18ce107f2291c25284a3024303cc1b740cf9b92048458286d90db6015620284b108b2361a01cc01105761a9c113814f0252033c01c849f1b8e03c412b80f90cc209a41f484d506f611b48a2873308ce02941a3864d058e0f7c02a8ce1184613842718b6f1611015611380f90f461e943d787a91a6e372468987090f96052c0a4844f094a12c46838a251466030450080550236034410684370b1a3eca1f4c0f105761a9c6e383e919c2107c1dc8b35165e10c62028fef16de138a20fc2d113510fa64a387a90f961ebc38487a304d2198407882bb0d4e371c24f83ef164e0b444d48479135e1734046909101a236ec31486cf1e5a1a3212bc0f105761a9c6e3812902e705cc12b8ce107d20ee459a8a5b165e19640798ff51fdd0fa616682d114d1095e3d183e904ae26fa1f4c7a322222c9a01cc0cf00221a9c113814f02520eac2368039085601921d5c227004a0eac6708c23083e0b441f4441f968e435c58943ab804a285c3d18b2705a226ca1cec2bb0d4e04a41d5839d02e705cc236439d873a1e8c6708c2307d30ee457e90d716610ee605583ef16d2138c25284a10896052478284ec873b2c9c1ce43ab859a0b44538439d967a397c52f40cf80220aec3538227029e04a401289851b8e03c406784d508da4514399846b08d22c94052817304d20d1c163839d19c2387455f439d844e053c3d18d371b9205240a584b108b21b5c4c44347853a0914109c08721b505ce3588b7a819f03c415d86a71b8e05cc3d18ce115e22b745718ad3162e129425085d109c6113c067417392fa1e1c69b83ef130605cc4c4412195d2397c52440f181c21112077cadf21ae2b0a008c01112a1033e055878f0781025661490d71665014635684d71ece0b1c04a4011899601440128227019e253c32e849f02521ab400880f905c63d2c13485c91b22091410a8533073a0dec2f08f7905fa1a6c1ef84e10f521f2c4a685f70bea14ec2c682130d1900461a384cb00a20094113894f0cba04a426b86ad073a004407982cd012a172407784051fde1ebc3d487610f960be42fb82490a763d82077c39d00a204a426b86ad09960d1c00880f3059a0254236842d08560dec06789a51ef211e46fe90e1122a02841d285bb12d5025623684670e66193405283df07d1004609480510d5a0e74236842b06f60d1c2658025019e253c32e80110b9225842028fef0f521f2c5b885f50b1a2574486820d0749004609486ad08da119c26584d7070e3d9c399864d058e02941ef84e10f461ebc69b87610e12052c0a490e101e203bc09080bf0182004404a86f10dfd0e7602886ad004a253c32e84cb0312251a1a3c4cb00a20094113814f019e253c32e86ad03120e747a5897d02521ab41a3439d844e053c02880cf004a253c32e839d077204a426b86ad099603cc1d58347228a1ccc59280a507d3376c27043b98d5a132c0c4897c875701443568025044e053c067894f0cba132c0c48129058e1bb44be834788da10ac4bf834713050e76113814f12ad0d1e265840509c21ea43e581290d5a11b4216837b0b923de45b8891b074a16ec106418981560fbc5b484e1058e1e8c3768d370f0e17240c440cf80a21ab40948025068e033c4d8865d1e8a17244cf80df8dce0b1c05583ef1e72113c2258f07095e3f52067c4cb00a2033c1ce82270252135c356865d0dce0b1c7a285db0d22127c1a383ab077203cc1f480a10b6a) (ReplayFast.packedGroup 6 0x1a6415290570d7e0a142b9837986f21cf40d743bb80aa2b6a1dcc011019e274a1b3cdc91a6e2f220b6c16d05ae0b2456d416d94ee0b4455041459502174453d40cf8042053c028801102da3e4406783b905ae0b241698ae3028a293a067c16d1f2200840a780510022033c1dc814515520b4453c40cf829e004406783b8864f052c0a4844f226105b6010814f0f4634dc0d8816d21c60b244c4416d802200840a787a302da06c20b8c7871a6e1bca0b6d00112cd05161348661058e03e41228241093e10ac623906321ae03841938639043a046c005806f02e205b488a40cfa0ea26ac540402180a201cc26c815500d605141f78401080a21ec44980210582033a0a2c07300a22094035865d028a1a847a285c901bd0516035865d01061e8c055807300220ee432e82c70dd617241b38123073a051422783bb09b90e7639485eb0f1a112c1e1436790d20c8e26584e0810702ac69b878703620b1c37585c91e6101460128367004a26740b980510106053c01282c913090c7616882f187de05ce0d887a30771020e0398025105501ce00884d90202055403580390cba01cc3508e451d3e0b043658dc71e8a1b3416383010c7e17242bc80df0d3a179c293868f09360e740418d370f463e444cc4083a26625b2039c10100d613640aa80390cba03ac2428173041a020c6829145080e0c8c24d80a50bc601cc37382c705e2052a039c4d7097601cc0568ed3063a37d2041c4d902020554035803902e6083404184010a49020e2428083086e0b1c20f4437890a138c080806b02e600e432e84d902aa1bac2f186e7010608341bd80eb0f4a36d44a68df5086e0af4485843912a110de3d28db509861214218890b086e017c4c7843989961ba221bc7af0e121e9c7038e9c886302848a485bb06120ecc21f850d0d11020e26c810102aa03ac242801101060b1c17f84370862137221bc4cb12e910c63d187a70f5e34dc70387091cfa25a408e8faa81071364080815500d600e40b9820d0cba135c00886e70dd6130c35486ab0bc6020c26584c7154e1efc6fa84910f89107e6a18b84807b00f413b43f989823b6a1f4c6650c4d0f6e23d8ffa82db40840b643ab8b12187a1b7c56919d50cde26a8ec0864b132c82e431187d61da2113c3eb1e9908161f08778818f13448284083810603ac00884d9018e13ec11385091e821434539813b0142081418542278f5e1c2434485110a2e273c1888a72818f092413680c71d1e2392106c65d1f76177c7ad84610dd61aa41808da30d1d05ce03580390cba13640aa848501d6083419287271a6e381c3d181730936089c19b82e106021a3c2b3836f0996020c47c83ed0c5d0dbe47e83ed14c10cde24d865d090a1bac37386a90d56179c27785510d1e1a1c1248e63088e192a113c49b0cba02ac1f785eb1e72172435486ab0dd60c04347855b0aa213ea0b9c3251a6e1e8c106848502e60e7426e84cb133d05ce69b87a307de05cc11384dc864b083403580390cba13640aa80eb00220cdc32e832506dd0cde0918f35170a051416380ab0dd61b9c3558336873b10142008afa866f256c2f382630a4e14cc6a3868e85ab43fc1d7420d80d613640aa8039004208341f7840113e9083624284d902aa01ac01c8021066e34dc3d187271c0e1374265820d09220b5450c865d015617ac2e48da30dd60c047a4433789b205540358039004219740758011073a048c19b40218cba126c6e784150042158418483010d0e186437385111f510e76032836f92da03ac05581450296129416380830dd61e8c2e490c285e334dc3d182f086cf0fbc50b434989961eaa1a3cf290dd50c6e16b812301560fbc18d433d8aa21a1a18dcf551c1a129a106cd370f46083420081731f222cca106caff041a2c1a16ac491090a18e432d833d0d16034489c420d87de3e420b9c40101560b52067c49b082a371c2d884bb096e12fc26186d1121e18f4781406b807201ac0b980cf0636211c01c806b02e6033c18d812301d608341a38cd70f4634dc0a280ab014a34144d04347968633843d18d37028a02940558d05167508360758123064628cc66b87a31a6e083218dcf990d3e0b5c02a84cb098e1e8c1dc8347107a0c8c18d8e91112d0d1e1f98cd70fee1b642e49145165e2ce431f8df0819f13640aa803900d605cc4a98f111f32015426584c70f46308c1a3887d1096220424880ce868f01543d18c231f32131c2658f1101d6335c1158a5116062c3c32782631d350c9620283ef1535057e05386ee819f18fc709406b807213640aa806b0f4633840af80cf00423fac192844f089a1214115889e864b33847b784e307de0bf47888545227a2cd217eca67227a296a067c15f00d61e8c6118ce109b2055401c80cf10fa2c2424282d71ede0ee4583913d15f1033e61180cf064a3e64113c4cb13fd057e03587a319c200e426c81550022057c0108feb1552218c1908a3c82bf308c1a3885d019e12147b78a8880d700e426c81551a6e0bf403580551e6a057c7f5896482bf057c6708c231611057e79a81230f4e1dec41780eb090a089c0a2837b081602941eb899112ca118423783330802017c1318f010d1d01ae17e803909b20554008815f082a158424d834906f63a3468291450fb23fc42ec831d063e01ac1368e031b9d0d261a48ce110c62a642428f848693))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2a108c2110eb5195e17c8e5d08ad093e32b824f1c3e34a4875471f81d6397c126880e86b7017c2a084031c3e1f6c3ee8d250e3e0d6a413c259124d201e3308267100d206e330856304ce1a3a407c71708ad0b3e1678e5f049a393a403c4971211185e02a8e7887cb0fc41f245cd9b921e1c2e883f10c2d0f9616880ee82930f942cb86950f0217442e687e481df17440a480ab01dd1fce71c86d8829b02ac0a643118622116c2558f808f2318a43c847ad89121eb23f7c3350ddd1f8e05583eb066a03ac7908456806300c480947d78912017c78f47cf8cae443c079831086f335741bc47cd87f6361a2b6c29f0c424492120c3b100fa0d0a10ec21d04810f8e09180f307c6361a08ac56d02291f16248868e8f7f093438dc71b08ad15ce32e85731ec10816187820481cb1244748863f088a3954343850d1d0e039474543ed890a03b41f647bd9d2218fc5fe8ed68f77103c7b247b987f61f5a3d0ce5b05e505c6055817120111e7e02e812321f118d61798dd31f21186e1c78be8810b02142b5c343016110ee0178d6d1de105860df8160832b06542b543b999a6404c32583b9087600c2219c433003e032430d86348efb03ac24582590a82100c02f877d08ad084632b821086b70d6c22b41258d6a04923c7cbf10655052639687f90e521e3405585d102911de63f887250d3e341c6d94773893619841338f188ed30afc814475385a21aea3a5c2d100aa0a9473c46cd8cba39943508f470c6e1a3c36685791e811d26070849302350e66049859f07310536079865905b2053239ec92d129d1cd61ba9092874710ac222863f1d221b2401983a31eed1cce32e8f0a868f409c1a34723841207540d346ff81d609542a546f38a1a1a1a378c4ef0a4e192c34346ef85a203ac3ea46db8ca61b6a376c5b305711bae012847c8b7f14242df46e9899e18c46d746bb8d2a0aa471c8edc8d3b1ac46688625098919fe05091348c8b048c82d462f885a08720a6c3110299189e0ae8df48c3f1344849460189ae40fa07bc0f70f9917de0e58c3e8bd7406c4f645e9a0e628ba2f3c0f905c903d607a8e18870b160c1e383848a7f04a4149853e8bb7180c2b9454b80ba11fc67b8b84863306646a442318f9e240206cc6010ae5004e00984ff06a610cc18c80d90a95013e118804e8b9b1e1c6e487ef08aa1b522ddc2630cc209022dbcf6b05ed169e71185c28aef15dc763458988121e7a2bbc6a10cba37ac6ef86c88ae7368c3548f448ae310b47bc456d9bbe38022b4c15d1a39156e3ab88270e4637242268ef28aa31b2c2a4c6890d1614a43bf45458ca609646df453d9972315c0e28c728a6f38bc697448f882e16c436686d11df212fc24742b98d4e0ae4366452585a223bc73c45219c9a031a28bc7d10e1d13b6284868889c3197437544dd885a12e425d903689b7136c02e87a089b7201c43e42338a1a0cba118c231046512ce004800500dd12b65eb8bdd03a607245e844a78bbe38bc7d3445789123882224c49d18ed085e114821681af032406b44478306318a21fcbb706a632ca21cc49b092e108a21bc50b0cfe1912218c005010e1f8a20fccdf1b3202fa203c62104310f661bd840b21890f1604381bc86b7113c22b835a8787120c27143c18bbe3d1a1a1c3d507b20d0c05643bb893e1a2a1dcc64b2082191200dc0271ac5006600c801b178e007c5ed401b802e006c6164387886628121bcc5371ee90d9e35086ca86730bbc7558cdc85fb161c0db42858d4e0aec36642578d421b220d5c1ab111d0836200905282930f0c1e084551de902ce05986d70fe61fdc22d8d9b09560532059c4b1095202cc0a640ef8296052422b8459095e12c41e28e250db9033e35686e4812b19747a9407b85761a9c7d0406b808a064c0bc406585a20d9a028c02500a201ac032814f0022308c670807b012a01547cc84cb019e03c412b40cf99c22e1c21b4095958e435c571407b94ea435c53c4065829e308c67080ee80a301440a7894080a31e946da87a31a6e00841bd8073004a13640aa806b00ca3cd419c8e6b1056083432e86eb0dce20b440d88291f12132c374880f0142451c028406580e6004440e4051857a10c2010c01100a2008406783ef080210141dd83b900ca0e1c67082fd00f6101c04a407b8592048c2658699054a3dbc391844f0892446c6d987250e961dbc142807b0aee0de217ec3b919c200440288021019e0fbc200840507760194091841f012a03c459a8b2f15f23c442b08e7105f9107e67083ef09960c9448890d7166901961f7806521ae338454c43b9819e014401083ef080210141dd84390f460e1c1dc841f133e05cc50a44398022033c1f789d28777053c0088a77157a2b5486b8561162e371424f8d371e6a29141348f490775101e0788173165d033e06789468773048c16487a31a6e052405387af0ec21e946da911b080d05ce6ef8e56819f10e406782c902e5033e0b98051019e008400882c71d3e0ee47c884e11846132c54490d7154d10e60b98051019e00840a782c71d3e0ee421bcf9109c2308c2658b8315c10ee602880cf0cba020c3d143498ab615446fa40cf8042053c0288011019e05b41dc8f91086e10e459a80f121ae2cfc1a48b008873048c34f8e7309c510de54c90d718462a0a1dcc0cf0f460ee420fc0551435101e09187490996) (q (ReplayFast.packedGroup 6 0x6666628cc119620e440f28c08825f02c4181803b0c1203d432385db05d201d4175410da0da13542158eef02aa2fc4831849d0f760fe483840f5850a0ba42ba8d3080eb00ec301860d0c12356c18180b10aaa15340d78ec700ea05547ee868501f2090a065c5630a9e1564323807505ca0ba4834874080eb01e41a1838100e901e6043808906e2162c03ac4a709f60fa4175403b8606081c03c82b700750036005800d015900ee181820700f207940f38209033e06846ad906d01620b9417480cb01ea00ec22e8914807702c4181906d1ab6081c10481a1033e01e40f381e5019603d426c82e903ae05fc0df84d502660b0c09c8151098a1b8435586a91a4e11ac68484e71a6a02b4718833b00ea3d04675894f125e043401d8b9d17822e9c5dd8bc307260e1a01dc12f18ca00ec655412f84b204142f58c3a821b30bc5d6810518dd03d617482e509aa055409981391e86179c85587490c3a08cc26283b30dc23a9a065c30305d20b9405884bf07a21d0203cc303041206640cf82071ab602c407a813707ea01e417282e9019607dc08684bf0e81043628482e905ca04bc26a810d02aa349c0d984bb0e8106ce26a8d35122504360978113021a1874262852b1be9032e09784d5010e06f41d585870c3a131203cc0f5025e0c0c104819f040e356c83680b109aa107c175807903b6021c149828d036602b40058049007e090c23485290cca13141e484e707dd01e6181841f05d60fd407a812f026e08240cc819f0342081c6ad906d016213540fb8509019611cc0aa810d00f21314489828f122211bc1214079897a2ddc03c8b66897b05fc0df8b59172e2ddc01d8b7488e704bc09b81511c2e0c0c1048199040e07dc28484d5098a244c488834106e1032e18182eb025e41b405884d5097212fc1c18381079e0a7c3e08665019605ac08981551a46039a20fc0f5025e04dc18182090332081c05882e30d5a107c0fb829f1ff211cc1bd83811c0216fa239c12f09aa1a7220fc6ad1b4e021c0568049009a0c0c10381b303b602c426a80f5025e0fd4104841f09720f24235815502263c6c1f7c37b09e61574286850b0abe1b3c1f7890d0ade0fec66685e91d320dbc661446b80920134693892c883f135435684c508d2033a1fac0f5025e04dc18182090332081c05884d51c760f44293841f08d61b842f084c50d36386c22e855d0abe3f5c39c842b07ea2432235c5e51b0235da20fc0b107a203d40978137060608240cc820709aa0ba47d286e103ee1314284857081eb03d425e8303040e04fc0ec845d0412067c0d0846b023605540f482810aa6157426e8e3b1d8d0dbe511830f13fd0a06375894e81eb0c0c1048199033e06841038d5b20da0294499815508e603d417482eb074a03e485a90ab17e2118c1b782431c020a34140808d121a107c2b74281850207da239c3030412067c0d081551e86066410380b10aba159c7ae8f3d1bee02b42f38e0b00fa021c0448423212207dc75983d481eb0c0c4998155041206640cf81a1040e03d42af8d1908e6179c02483a5015a01f404390910af607da486ca0d140e049450543f592a2250c4a7894d07ea25222b7ca2713f2287451483f5145503d62b786ad0606081c1d28129126602c426a90550606081c83681550d5a08240cf81a1016213543b380f50236118c067456f8ade41b418189330aea02c448b890d040e382c2119095068515be1818207016213542938fa50dc215bc050813120a924ce4998497126124ce8368917015a012402683030162135423a81af1263221c4a7492f88fa210a496cd0b0792139a48bc00900fa3502367c4bf070213ec28586ce922b12ec39c8740922713146ab86a70d420ba2488d1450606081c26a83d508120554089810d08ea14ac0d7856e921b0c0c26181290de50a06094849f022612748488e0b050215ba39cce3b09cd1bce172874105d115d667982e4807715d401d41af8cc21974175403b80761ce40d7429185260a42332c6651ad10ca61948f6d0de524067bc8f468f731044763455b85a2156a218c07d08610b6e24482da8e6b134439a4505810e392a219c50508651ede24489008eef13243dc4517891a145a30ec42f121910de32e877687f3187421b41ed89720fe200ec1ed0039022e04590a088ff161467d42b5856a1eda02dc47f00b5243e0969088921b11ac83348c7a226231a450c2d113551f1632f852d1ec1192e27784f70cbe154c3e2864a883f0fec20f488789b211f2193c7010e0e34dc3d48326806f1cac17b844f006d0a9609184cb054a433a1f4c6af07d1060e5da818318a519ee33d88a107fa221a39ac3e70e690c7e1d88421063e0eca484cc0d1996074462e490187d63c8a077c3f101dd23f6264834e91f3197406743ef988e05521cec0eb01560fbc1ce8fe491df0b4c0798d8691cb1a4c228454b81d6152a465cc5f1822070c63c48bb87ce1e7e16481230156024c6be425b8916096c3cf487da0c2405482744ad824603ac6e141a9824606a20abc1570959114607584508337125c708401b8336006a25bc4bb096e11d2431cbd517c607145fc420d9b320832414c2c915691f5e07587d68b4b16bc2d24777892e1a1a1dfc335061e0dd48818777077d1fee41487fb105f017c45d482980ba203e03088208fbb3dbc2268eba8f7b12443de47db8c7e) (ReplayFast.packedGroup 6 0x3241038209056e057407a851c819302c401d808502d60e0c1818575001a411c00c801320da11bc3268bf1070238bc86d8e4b02521b7c331866702a2183c6b885a50a2a0a7c10182a1034e0924163806b019237540ad408582a20c0c00c803b002601ac006906d016234bc37280cf097e1aa467e82e50bce0f541a1834100fa37d4042860f0b4a16b4289851104060b141328f3b021e0662042c1510412099412181930e92067a035c1af1d8e033c0aa8e7105c9004e01d8019060602c42ef86e30412004c0aa808500d609c47b04085893a01a46db406b8606004c0aa80b10076177c10383d320da01ac2158bf101c2124c1d2860105c901ae18180b10076177c10383d120da01ac0508f4e80d700ec03582e3060602c42ef82070026055410485e10dc2178c1e8801920da13543c7808481eb35c4084821b053d035e1818209040e00640fb8505034d021615b8129098a386c358815d00ea0a7c3238d710a3901ae181801302aa02c401d85df04121b841e8906d09aa0b9407a8f4f0162135483683d100761b8418185df0412004c0aa82e504ca179c07a83d30bc601ac7d2820700321e3c06b858d010a117430e811b031e04e40fb4085898a0554099904d010a191c0978cc281eb01f409b81311522131206bc30300260554836878f007602c41e985e30dc20b942ef820904ca01ac10383d10032135406b81e3010a069c0258df702dd01ae08b806b0c3a1802042c0f5020a2e446078601022e0212082c35506a22e245dd81170c0103d601f8b0b004a2c3201fc3fd007d035e6658ccf198e30441a880d70c3600fe2028af280270c0c058803b0bbe08240bf82070dc20f4400c800d20da135405284d91dde054476380e709ce117c22e84951c96436c262811d026204a47a782e5065606840d3803f1d46078c3648013020a044407a810d069602141a889fc820b2ef461b8105125d004e6548ca5194e32846328cad186217cc291907300262ed20d0c2c7049238f20b5c46f0dc60f52044c271035e1a3a020c3f70cf900ee00c830301620ba4175803b008205547778ec709ce1254232846308c21174094800d20da135407380890c8e0fa4051845f098a11b482a90db07020cac29c824309f60a1c09f8ef103d2078428e40a3a0da0a3c1448243122e436a044c45d02521a9c142909108be11b48404085977e02ec664404186060bac17480b109aa04a40428287051e010404481370226028c0b58b67171a02ec5ac40a389aa119c1e784c481130c0c17580f9007602c41748019010a0a1c020828f046a04a483684d50236117448b813f08da415405181e903c2183c0d94041a0da0104752810f1a81021618182e902520bac07c803b003202c426a80850342083c7258ea5021e02243b384c5040611a40c98242841f04a407c84d5023604e414f80871ae2436c121846908da415414c860f0e4506ce0d3820883430c0c17482eb0076021403a815101f20064738906d016212fc14480cb026e03840878db7033f3d3c323878f03330444097c0f5121904466618c0b01762eea07ac30d06d604341c78ca5177a333407a8cc8821b2fec6078c13173a03d61a9867113f9035e06b8ccb071e304206bc38d07263032065d06d0236245c725408581f241b423181130486436c22f8289122d00ee18182eb05d208a4116822f0076055408c82650222080c026c2b7074a04a48368767122e08e4056829f009a12da01dc30305d608a417484e700ea125401d407582521a9c14282bb1ae20a7a01dc30302a2139c2308ec705d204a477782eb04520924006906d01620b1c01d8207056e039c09f83a504720a7c17c8693097e1d5c1ea8dc90b921b6403a8a3680770c0c0a884e708c211747638eef003202c4174812905d608a412484d5058e09f40fe853f0076183c2e4894f00eb254c6c986da807716342ff83d50c9a0dcc25f829f05420bcc3ac87550076021406580751246288c1fb861e8197247c5068753141d021648e8a010d7627fa03ac4cd061e0fdc1ca403b924e27f45058a3514420c3c1fb8398803302c401d86030c1a0064273846107aa0e0c725847720da0c0c304819f1dde34241958fc51d8e054407a853b001a0b1c05280cb025e039c042807513c6283c505883904b234aa042c83d1442279c26d8cf880eb01d4619830f140227f44f087ed106d01d613e807520ca231c1fb89fc80eb09f45de8d33118e1654651401981620c0c01d86090c1a180c0cf80f520da055400c8383079e392c0868449060600ec3018019097e1bcc05886090c1a03d40cf80a50706392c0568049021a032c10182b7010a01d448680c902b60fec06b8f9101a21ebc3b38709011a02fa0adc6eb145102160aa82eb11f2033c48680c904ea118c327811b01a2035c5158a29010a38d206bc3fb1d7e36a4112836e810b27a446e8a28803302c401d86030c1a0f5423384d5010a0c0c0aa84c50686021c03e847108c218240cf906d0f761e3c5f88e8d020203d42f7800d076e0b1c065812f1ac6080c25981f705420adc09c82e505d2046c10f86d30bb637d467e8249121a13f400c85eb0192035c8568a2881af0fec31a40c9943a00945104019803206fc0cc81a10366035c064870b0e221cfc3cd8731041e056c27584e90ba631820d9cc97071a324a0d0cc35071e2f3a0cfc37b0481))) (q (q (ReplayFast.packedGroup 6 0xece88083b2896b166c60844b3896622a42cf8888896716642cd888c895b12b42cc859b159d12b6573859f1595129e3e189e288e7167c60842d999320c04657412185b20482238c0ab213907960f381e506b111ae02f805d11d111a62e8897c828b051453b42f58b2e21ba108c0ed04b2084417a445f85ce3272224c0ab133502d65d780b5182910b6002842c885f076c14e42b999ce0ae2216c37f1e9d107e3ef8676881f34d44a342e585ca1ca2205c05f00c220321fcc05f00c22002152c2c9054905262688148870b16d433f411d89720e1208bc2ef0239039e33080e6802b005408b41ed896a07b203dc12900f50fd61f384ac877314641dc43ef85ae1de21f4c2c90dfd0f861f587d687af22c4720886887ab0b2443542cb859626d2172c78d05c90f4e68d887c87a31354335912285cb0dd417243cf8b9218521e5c2c90e550efe1fd834e85cb0f84767429785ca1382095c29702560a721ddc5df1e890ede21591011aad0ece6aa85c0874b11ec1f083be87330b4430b4395838a30421c8c56109361f621c7c6290f090e36133868a870f35cc1214383881219321c0ceb70bf10b2e165897486ef3f2c3ae435988123a220f8c1fd06b100b60f8802d03e90dc6711863d0d910db66fa8f4486b316bc2ac861886ab1bb44854063882e018a1a8c05f07d603021a5c6291d6d0cfe22a8f1c86771974711857a866312fc260829a8657102c7f68bfd045d04360869058864f0bf47a242d59f461e72149c25505f508ae02a87a30f3a113c226822a851f09a433083ba851b0afc2de8bcc8513105430942879cc211643154271858e1cca135c2550cad0996045829084a7022c262417982f231b443181c318a109464638cdc80d7231c421806b13d9092e6e88536848b1a9c14f4099990202645f9424199024014627423d87aa171c7cf83d68077133401d423b800a1eca11ccd6510b908d6351863b0d9508be25f8e8d0efd08b6287851504d508a60138b7320261a22018cd1b006106de0db81b509e23532112cd490d1100c60188dec832308940c8823d0f6a0872112c6610d121a3c3da84650b7508763308e59048908261048c4e8333066410e81d10bed08765e981c517c1083e16b8952841331ac0e18bf283d332340e88bf283c715346ce41e18a323e5a0c8c1911a91072e094829c836710147e08cd6834f10142fc41a1880a0fec479410f821e3ab20cfcdab04f1021604288b68333313463481c317dd064e17b87570ebe37246bd87dc831f38e475e412d83723e7c0db812d098905be0b7818f188a072c5ec418f83a207145f3416f980631640e18c74823b04743ff816e82f3218c0e581d1188105be12a824b10a905ae24d865d1d0905761368f410d11056e82787e920f9056680e810a825f12243bd8e071e2e0d6208ec11d10061ffc404411d823a236c12988ea823b09343ff88de823302ac58041178a0606340ac4113892211d2088c819116a094449e410f8d521ab433480fb225e14cc0bc800b01fa0872086c6a90d5637741bb41058922041432086868213048c87e40e784c6039c70941058a1a142c6f6406f800e01ba07ac2591089039e285868e81af123415640cb8c8241f2064c2d50b8902fe217862e814710241bd8ef71d1102268248eba810b0b644604079885a3eb203ac07500f22f840e48bec80f3074c0e58c6680eb2fbc63481c718fd01ae12a88d280d310042028af4804710ac26240198cda00940ad40138dd602c400983cb1c760f7c00c906d06060b1c052802300d61b940678d2f0976130c17280690822054420684e5125a11ac1038209009a08ec0368f150c4e069a034c4bb02aa39c43008493022626144d6832700d21ebc3b080bf05ee023419f406b804602c400983c909aa0c0c23485750dbe432a034c3231f222d1201dc47b1c65008e18182e902520bac058801307920f2c71d83df003241b426a80a5004610ac14884c50d260a3c144803b02aa1044246840d040e082478a804d00d211d407e823b00da15a40d34069858e193c0d780690dae28da034c7f50e0e34cc060404d845a08bc25b403b81f2038424984b7045e032a011c30305d602c4009801900761044205840f02aa39c401180d1132a28845148f5113f9008e18182eb0162004c208815501f2006473882e90c160a14836840f08160cac1e483cb1c76135401182031e2a09940268a55216a02b40cb86470a3a01e2026c12900d1008e18182eb01f20ba409480b109aa07f43b38023009a046c034c45d08c6028c262404d86060bac07c82e9045208bc08c804c80770c0c17582e900260064836820704120adc01d815509ca01a43b389171d4a078486d80ad034e0124114822f009901a6006906d01cd00ee18182e9040e0adc175801300320544738803b08460044514403b86060824132820701620f2c71d801920da451403490ab093a0db409b8e2d066207dc10980d680270c0c009803b02aa3b1c37589ec807705441818019002601ac1758e71007501ae009801901620c0c0a8806b0bbe082403a8089007501d60a8849f007501ae181801900d60544009803b930a00944c0401380320c0c058803b002634b40aa80751eca12746db83831c9501d618180190076004c035800d20da02c4042846f0aea19a436f904702d61934094807507022fc43c78e2f0c8e) (ReplayFast.packedGroup 6 0x19e209806d0a16019c2f782c50d2209dc212406788260a8405b82bb056e019a05bc4e90a4a1fb45434067882627fc26982a1058a04a40338eef091a04e406b844309e613dc27c83a11c35019e213806680db104c03680b7064e2b041ad8ad50fc60c441f0824915ca14ec24b8f48864f02dc03683271d8e102432e8497082627ec50a83d78fc637841f0437381d60b343df435185761a4432385e904ee0ce46564327816e104c15089fb00be0c9c51740b7882e01b47e28413016e278402f837313c902de209806d0336105c09d8e1108c63f1415080b706a2142c6ca8968816f1a4413b833901622fec65280b718390dce05583eb177a309c29c8f7c86a3017c2748327153a05be05583eb01eb020c1a8406d80da066c519806d033603d426089eb0542157473c40f580da066c15082bb056e27ac2ba8a3080db01b4519806d054203d434a89eb0aea0adc2608545145d03d651882bb0ba61fb4517406d82de03d4209806d05d105be20b8eef08260a840b7837313e20f5c51b437385420dcc4f68d6b0ab10dce35a82a1083e0dca0b7c2b71dde0a840b789f100ce017c1938a3680cf24d45848067162505be4a08695054205bc4a744278d2a27f40b7c2d10a8905b683a859481eb104c036816d13e204ec20b8413054228dc07a82c30b62242c0b7910b00be0c9a0b6c13b084e15040b682c313dd05b620b82c5121616c40b78369076a05b468d83eb1211150609d82a10a820b0c07a8a348a83105c162890b0b620b440b744278276105c20989ff058616c4485816f22162b0c2138a7480db0a8415d89ff00be01b44f743518e020d42245caeb06222b621adcd3508c234842048eef06f6104c836813b1e9d0c4619a83eb091603ac05587e307c21e2c3378310867f100c17d835b0a820cfc3ad44cf8dee27c435f87e500aa27321a9c4cf06a506a653e81a915ad05c65768ad90ba205c22e9d11f15c905160d4814502e1032620480c8835306a469c83f08b9b11f44564043891a1f44021406d864e28d2021c04300d90ec642384e913bd0d2e330834a82df0ec41da81bb02dd171e3698fe28b83166464145bf93b6282c2298a1686ef0ddc17b40c9827604cc06445bb85a20adc1508575011215ea2d7c2d10d2a43843ab8dc90dae11642c385748acf159c4ec441f8d2a0b4420f40438086011c691459f840e188a1f8c3f11b4111a642d88770b3e21d2077c9f11ad611a407743bd93e20ef41f889e48b4b1bdc5688a8115b613442d1c12308a111a637b84691ad61b643fb8d9b09423c9453b44a1835227321dec6950b3211a45b887c70f921e1c6e48db50daa1e0422a84a1099e0ef456940ef95da03bc56c409f813e33722cfc05510de1f94261444d81d641dc02e8055089a168a0a6c9e7139a26e44f089e508f6048c0a642f585ea21d22cac8a11f6a293a2c5c9e113ca1f8c41a43b388560eca2c4c2d710b5161e2cc90e10e5612943f3457982460b2486688248a4b13a454540c989a60dec1ac80c90af214946aa41498e9605222c1cee313a115fe50584db13b5094e14582528a430adc43583d50a41130e2cb84c281130adc34a82a105ee1fcc3ab87590b9234dc6e48db51d76116435a80890296129405287810b121db22bdc2d10d2a0bdc3f987570eb2174469b8db5124220ec73e8599094a1e022bac695124a0b4417b87f30eae1d642e48d371b9236d475d901908b228240a580a50156162450a414990c2052442f457190be15be17b85970eb236d426145698e96159e1f289d28abf1d2c4ec455d9a6e15564208f2513b114d616885cd07322a72292c4670c9914061cc89dc82df346c0b743839152134c15083e50a4a225c2e4840906f60e0c2aa813b08ce35540644425840e31f21f7c12321b90dfe43283e510c1026e1bf809b00c50816266820486e7431c1b98a210d2a109426789db07de048c3b7441f8dd2151441e435389a22812033c2590f260354267863109160bec193841f0eb21d6c32a86511a2636d43c184350a6a019c33a850106a61a5c3b543d7a1a2277a07ac0f507ae15748688ab88abb39044ee45599d7a1a543f88db50a6a279a2aac13b06b1153683b8a7e8a6b133c7d84327891609640758158830b2e8c5d08185173d059e38a8808808b35fc29a80451f8e3f9c131832702cd151e24886390d0d04b62bf812d1af114e60048fda825b1a9c09644ed8a2213b229bc3fd1641140e0e88bfe864f39c43e2817c837306fc0dc41678d1e126c038403f880600fa01ac51b006a059c0fe8168802b147c00a404f88561244027868e831b23e419340158a0606342a38014822710ac08945338262160c03f40b5816a2fb2297c6391b1914ae5658a7b15aa048c7cd452989ee14bc37845278c961a2203fc07f0a39148e404839d11f504de09b802a82cb02840b244d587060f262308d34809302bc0248d5e878b13541e482910789012602480ae8a3b04c426245158bfa3caa034c3fb00d107560ea80870531143e397873a871306fc1c4450d82a62502285d07913f9142644d8cdc887f10fc65b450588fa21fa108c2cd042113f623e88fe89d711f45a844e981d60f2e09183ca89cb11f44c244dd88fa2aaa0e1c1c317fd136e0638fdf1bd1130e2688780898313044148ae889830b4416b8a7a897b09246ca44bb88fa228a25bc1bf040d)) (q (ReplayFast.packedGroup 6 0x226049808913f621042aa8d3901ad0226208880702321ff441d8089106d046626681190d3e0fa40918451119904664e987ef139d03262228ec71c4e10343b98a1f1082159c1f488d0816f02ac0d88701155d022623d80610409005600a818f023204ec0a88029054202dc04488b11156148445885c503ca205a044c119016e02240a640b78276054401482a110e6032415b84688113054401482a1016e0b4404488410e9615c2044c2d1011102de0a88029054202dc1bf81491bf502de0a880b6829b0544422411992623b1c208813b02a2046443b88b111320a2c229909882333b1c2088e2707be054408c814d10da21c47b9816f0f1216243aa82b70e6a246a0a6cec70822389c09d815105160b440a682b710760b44229816f10b90536408816f1025046643a8881112e0b4405581b1066a1c043ea8fc321ea201c40540ef85ce32ea065c05f066a02ac1fa83a514f102be54581192216048c6be403b8c5200ea00ac18f002a04ec01482a1015e032415b89ef09a227ac2cb84ce8193246c2e284ad1fe502be00a8101054202bc06482b70761032609d80290b8a03240f2892a8193242c5ab8093096902be00a82a1015e1404168856f0abd02be01482b70b8a04ec08085bb015d022615b82a1011215d205bc2b7054202dc2ba40af9216024c608859b1461005600a89311d8e104401480c915da02bc2d240c992623b1c2f780cb1472277c22980c8819724c47638411027604cc01484d3056e032c21583d304a60bec49540cb849e0a2c4954015802a24c476384111c4e125c09d813900520a8405780cb09a203bc83e86291b1e1f9469b84a113c903be06584d11ad6133c2c680ef10360532077c10108d601c40f581e705ce198419440cb8a9a2b6453f845507e902be4988ec70822389c09d8139026600a426982b71236024c5b3825317d6032c1e985170e1e2f7c0018005038a02bc85f860b1821032e08089e101de279a00ac9311d8e10447138497027604e4080802909a60a8414982c5002a10ac83e90610196145c38786291a96000c0028007015e03fc16584d11b1e1fac3b082d105ed03fe6a5881b0ac607f40d280ff1ebe1a041bc42cba17e183416582e918b6235200ac2c512620054173907503d607f464241eb820201c40f58bb8802b040424b866d00521984403832900e207ac00a81e683d7017441741e797762e741c98bc0802b06fc2f7858d03ce07ac2fe86071762323c00a8c4e85273b1c2088497027604e4099802909a60a8415b82df08560f4c83e82530c520bec49484d11b1e36e43f587610526206c48c4293852622ca17dc09304122f7c5f5860b07290b7e127890b0517024c0f2860b17e5093e2088e270052134c485809316ce2fcc129860b17d630440e28bdf1a960dbc60541e5812611ca0d4c2e7180d063e014894482e3054441c40c9819228ca0b7c3351ee61f543c684590fea3aea077c30f00be246c04980ef1dc23d645dd40ef80be0c3c5ce8ecd1815035e02f903a819f136427240c98822286a014c151005101b624380ab0f9d00a60a9802880cf27fc1888a188053019c014883480cf00a4036806705760a84077406d819200a403680d71d8e10241ef82a1019e15e40a2c65d10c2020c3ab82fb05ee092416386c2819f00a403680c9019e035e76384090542035c0a28899073221820a2c3e501560f54322886a81af3b1c20485ef056e035c05b884681af04cc1c188b0819300a44218413005201b4064835b106e0a8406b80ef81de15e443040ef87de207206bc69101ae191c19c8277195a093c39b40c980da17bc0148413054203bc0b784030192051444a40c9881232240f280c8828b225c0a2889882df220c440887f028b0b440c740ef87ca211a067c1331d8e102432e819b092e134c15b86ad019e081c193852916fe3ac2036c02910820d6c2098821082e20941f580ab06ad019e269816e8053019c036841300523b1c24b83df081203bc15d89e102e2017c4f285ef028903be01484971d8e1024033841313c203bc0b8c65d02b30f5c4f240ef882601b403380291d8e102424b89e100be0f7c0b880ef026604ec2f784d305420adc48d8599077a0c9c1e983b30516232a014c4d3005205640b7c37b1a6a117409d81330d8a0d620acc06d00ce00a415d815900be06a418889e48053019c036841302b2017c201802902de0ddc32385eb178614e47be9031185500f601e809f195900a6209840906f63bbc5de813b075e00a47a7416f80da019c4c380ef05420adc48d83bd01af0c9c09c86af01ad056620989e080cf019c036815905be19747638409054213a41b9816f13a61a444df42df9d8e10242f782a105be0aec274856707610b7e7638409092e0a841b982df067e02dc2b4433f9436272c33083d685bf28e41f28a1882b3019c0368ec70812104c15084e9139e17bc15b80b1040e0b7c60d40b7856e0a842bd406780ce01b4150833f016e03ac274815919ba1a444ed4377864e04e435480d6867f0a8405b840300be0ddc15d833f146d0dde15080b70bde03ac2748a3502b228dc1bb82b713b50dde2d7882682b3017c2448158867f0b4417b83770eae029429a83c91a4102de02f848904b20cfa033c4130542019c15d80b6864f134c777848d026604e401183a10885019e150841300ce0adc05bc4e9139d) (ReplayFast.packedGroup 6 0xf63a08605040d005e00b80070586242c00a86a102a200a4269803d0092125c32e8ec71d3e3d1c1b883df026604ec16385151046024c05b804d078e13141038b5e809b242c2cf88928093054426c892e807b005c00382c312160aec00a802902a23f1441c883b117620ca00bc0070586242c15d80150d4200a4150803d002e125c32e8ec71e8e0dc428a86c90c6e15dc480841c802f054426c8017012601241648de90e5234dc383875701ae142c179404988fa276a01ec0070586242c00a86a1005212547138d0909ce04ec1ef803d0cba3a7c7a38371058e3cac4a280b71216167c50a403d800e125427383df1a120b0c48582bb0052136400b847d142e1e7c4ed4017941638fc4e84007805200f40268049092e005c4f18007002a0cec4f789eb0b2e197424b832913ce129c663404d807a00a476380070092107424b8015067604ec09c865d08560414221907d066e352c31c82c51ef23d14270836d097e1aac1a083dd078a004c0f94017802e00a44a88353002a00f432e8049092e0ca47638007083a0cec09d8151009a013c2cb8c11172a331c19b838b0472031c82b87e4809f0544420404d802e00a40b8401792a2005401e865d0092125c01483291d8e001c20e833b027604e40c7894d09b6165c0f28c3918222e546638c8d002e023c19b82c503ae077c63c8c5f035a141c2874049854200a400a8151007a125c76383df000e342402489870272197426980cb088641f41af8629022603a4026886f10e621c426882f5009d013600a803d02720a8401481511d8e0f7c0038d090092125c4c380cb20fa197422184d306be044c074862901b213440268597011101361508029002a054401e84971d8e0f7c0038d090092261c06c84d10cba032c269813908860d7c08980e906c62b540558375009a3c1c53d86930b450366014804913c5032e1a989e3106a197407589eb0b2e032c4f280ab06ea0d2478340cb81d6197421b862901132794027c0ab01060dd43f28f070d261b02026c015007a197424b868f1d8e00a4082813908860d9400381510d221ab415b82731d6a0f4c10381a4809301246848029007a125c00a8007067604ec76383df02a20a8402680b11046013c15b909f0289013e044820717de420c60c404d809234240148007128a013c02684db127d013e014803d092e0054003833b128a3b1c1ef865d056e3c2c10382c7009e165c646404f942a02dc492404d93b2114c50a40499a12005401e81391d8e0f7c24b865d0052134c150804908860d8c1af868f02260924074823f133e01344cb404982a221146848015007a3b1c1ef865d005208fc0248a0c809b0dd40418f070eae1ab43cb82f2809303ac50c804906ea3c22024c0eb144628644ee84cd06ea02ac09188e51e0d001e00a803d02a2389c00384971f8a20d432e815913c1001e00a8fc51c4e00f409c8ec707be125c32e81510052134c15080cb08560414221907d0e1e145c1868d4b0c72000c00280071b4637743a28049021a1a3c47c8de5058e092407f8273009e013419980d91c4e00547e28ec707be197424b815100520a8408e814d0292209422980ab07f20614400414d910a21e440280ab00c2061208ec68f049203ac08e87d51316122402f872108ad0476075868f04921c6c57788ed015601740c240d9847e1e8417981230eae020c54f40cb9c4e005476381510052032c1a980d90239052671380151f8a3b1c1ef865d02a221ec22980ab0106217438082b7155e204208ecfc507be197441d88371072047441e40d9802a054471380cb002a197476383df1f8a389c0148497029203ac0a6813b05420f5c145892101b20adc34784bd13a505364fa845306ea02ac78489ce829327cc1eb8a0281973f1432e849701950476187847b01b2020c3c88436819727fc50c83d7108900f601e80150052134c2158eef091a04cc09c82ad09ee13e433186a90dca13141e3811d000a1064718403d8196221c0a88029145e28d44f688430afe191c0a880150d2200f401482b70b8a054400a869104ee0ce41a8876d195100f62f5803c815f02bc56240cb9c4e00547e28151005213640658149067211f442189fd0fc6285a0a4c09f0b15032e7138fc502a2136434880cb019211f42df8a348197282c4f18a0d0b0620e2057c48b10e900560a98014811312cc2cb8814802b063c00a808913e20aec0a882a1015e211c83a89df139637a41268d96815f24c40a882bb02721114161890b144a024c09d81331d8e00a405789310cc2242c049815107be125c01484d3019622ac2cd811904161dcc1338883071e1a2a065c9310cc2242c04984970052134c065820b0ee6099c1948a010d1e017c18790331735032e08c8a32815f198476383df092e389c2088807065202bc2058071173606ac18783d71669022600a86b50586242c498813b027204cc15d8151031e00a426980930112032c2f7859b029222841738b631796300c363839f1aaa301410c85c317ea144c2198c008293242c2f784970052134c3308207023317bc049862316be35542d340cb888a3b1c4f58e270822032641a89e101962792044c0150586242c0c78093027204ec15d8151011241d40d440899216024c49884970cc202242f7859b17e6304410586c70719022648584451d8e0324044883d143e27dc20887ef1421)))) (q (q (ReplayFast.packedGroup 6 0x40c15e800900a21da42d986d10d4a07fc002802c80df132405e4051819a09b403b800902a6098c037814f057a00141248051092218fc7488445046a1b445fe8033065a03b62d48ce71c0a0cf2028c05109ea275c41f8a1d0a96233a028c05101da08ac4e28a0910821ddc46840ed80a203b4075810b11c6061452c410b890a3cd43938d371c0e1e8c1f683cd11ed03b6091867b1156227c47781b280a303b40288321034901464738051148503b633d884910be23f443540cd8206054c037814f000a033407684fd029e01bc00280cd01da09240bd814f00de001406681d101db01dc12480ed0342042c483822b1205042e12480ed129a0f0c11587a711ee203470384c9028903b6076810b0456229c0ac8b22821722bc0ac8b2a81db25342418123045610142a1819f0f3a116432a86510f461ea40d68d370f96223c7c091070b22069a066c24909ba23140668ab103ba219a066c94d033e116432981ad10d501de0a98009057a02842de8309205a33940ca84bf063d01be7c6800880a321ac54b80ed03090026004826d00a222d2004c1030012014446a400982a600140288d0f04be002403b806f09f901de12f8261225e054c2e485df09fa0094291406f899623147cc88d680a30924002807704c609bc0a9805121ea0334091806f108a017473e87271c0e042c2428a2a819b21a455681491481014603b800902f2054c137826303fe001412482ef019a1a64028805d01d604340b884f5170a1c9c3968a07138628b470387f902fe196422b86dd142627e42e4818c82e303ac0c2817105ae283a086c30102a6098c0ff800500e613d46424051907e211c02882d7021903360a9826f04c6001412482ef019a05f44b8418d8ac2403a0bfc0eb07ce06c43ea87170896042a066c83f00a203320bcc30103fe17bc00281df09c2177c058830109c217240a9826f04c609240bc805702fe068c2248c1682ff03ac1ce8185132505e640e897101d60e740c28a8c82e3132c0bc810d8996033434c81231bb2211a066c4cb10d621241df885e80ef092403b814f02a603344568b4f01d601cc0c640cd80ee00242f7800502a6053c0bf8025155a2294066825b03522d4c224912f14d501de0a9814f0356092403b810d02e205ee5a8844d097505c62658f9902f205c2086c153029e00940e84077801206ac37581df0602054c0a7869902fe07fc124812303ae2c7c25d84d1021a11442778b370bbe0d1c03b912f045a05ec038819083bf0c040ff82bd000a02842da81f5021a0eac8a441d7932a056441541d18976033427541ab800a24fa004c0090356001413688d504da054c467826304de09b43fe88b90212230a0a4c77700e62a52004c1ab02a609bc131800504920c240a481d70012271453590f50359002612481d101da00240d68aac83af215c434800985a600220a4c3090602054c1368263000a09240eb8149138a270c0eec0eb035905266788971099605220ebc26f04c620c41378cf1103907465a58ab311520b4c1d383ec8367214c42c822b109106ae0a986eb1a1e097c13081ab169e2d54456890501d609240d6c48500ba1bf466b41ab8dd6343c12f88d30dd6343c1308249108628a42658179145106a6076858f1559069642488d91f1e28f20d1c2d312bd00b601681bd047631520cfc4830a8639dc3ce419985a60b62066cf2501d61672004c3011909001618083090332002435381290562001414e829b0c42033414282b90b7207748488cd104c61d94324842b20de10f41a28b8108e906667008008832b1b443d981f88013054c00441919762111c627418f886202b2004c009129505c601288ae82b303ac0c2400982b200240818249002205c445f418d830a2ca20b8c0eb030a265a0acc009020609240be88b48013002413088188013040c12481710012056447080eb0022295c0c2c4c9030905660048171031a0044242815906421324596418d80120404081819e801305c4081800904de20b20b8c18d031e040c12484cb02e2017445b418f831a343c6d58103049212140be8085205e23020c6cd0f04de20620c2c3fb1d1d00260a78278800b0024002823082fb132c0bcc05d02e3121407586fd1b81041e24280eb020e37020b7c3ad1fee0eba037c2d312c5002e6ac8d3d0236002c03741698562423a0acc9630cf226d20a6c2631fb105264ec88c50a6226da0a2ca33146e0a1c46b413389360652001cf7b0ac608040d1851902d208a4001817d2079047602e81b2823310ac23640b787ce02da087c5530a4d04161958dc681ff196c2a340e98cb614ba06cc007091d035e0039028819f001c1b340cb84c60642064c65f1ccd027e170810e811f001c64040898d8e16ac2d0824a809f03cc3e6402985a200a2026c1bf041235e4024c1e9189d00f65f581d1189100a63ab855b1a6e372425284a31b59005e1f9875f05ed00565c9818c800f054c0a8801509a6001c35082bb0586242c00b80291dde12343f08031026604ec363863f004606ec0cc803d04ee027c0bc4029802e001c161890b057600540a8802909a6012406784970cba04cc09d820712f6013408c8872809b242c06782070d423d1c24b865d06e23cac36486370b923b1c1ef84d312f603ac08c89010a55012600b80070576005401481511f8a389c2bb883501922b3455d83111591) (q (ReplayFast.packedGroup 6 0x36d435e862920c6275451289f7019205ac071894c80630b341648fe300b224fa00dc02505420aec01e801b14421c344ed401b8576006c1638e9f2019006e01e803105760bbc15082f70eae1d7c69b8d7b07e6338441e89d51e6a006c4e0403d80620aec150803d01b203c480682f70ebe00a41f98846807b00c44a682bb004a0a844ed82c9024600da018c025007a253c04b82bb092200c201ec079007a16c409d8368807b0aec49f802505761ad401e8079009e01bc074404f878234c451089db08de19a40918fbb138e013c5054079811201e4044806f05760422044c089012a289418e8a10812b1ad401e82a1034d02260128173129d01e635a82bb007a025c01282ef09ae1a8403c86690e821b9c2eb8c8b129e377c36480890342085c3444079a15e197451089db142e282c1f189c6807b0b244a882bb127d00c6018863f088a039408e8e55027a196c3b1803c801719a426b80f9012a127c13485731e92175c1478dcf00f2002c1c341a788f2131c2db41a58d4e0aec0e541638bf2310c271413982c60ed2024c491076d006e738826901f20a3c24f80970d8e04ec09c811b003612dc024411d837e0472011c1bf004501460df8050817b02f44854005800a242a001c1bf000500560df8014834706fc1d9409b8136242a096c1bf025906860df85fa833f06fc6a7406380c6242a0ccc1f1121506560df823c832306fc0f040cb837e032a0c7c1bf036d00c60df8030831b06fc81a418b837e0c620c3c1bf0a7d06160df8f9683070f644854181837e3e7a03dc1bf00f505d60df817482ff1d9c48540d781ae242a0bec557121505ee0df877082f306fc6bc4163837e058a0b8c1bf0af905a60df8d8282bb06fc69d40a18142242a0adc1d9121505660df820282af06fc0da414983fa242a0a2c5b5121504d60df85c4826707e4485411983de242a07ec1bf053103b6777848d000e111431f8e91046a046407e86d100661a941d48f7701da110208cc00717fa190c8274107800e18fc7488bfd02b503de002890b054e0662016c2a30795008624f826901f2046c32e84d70856418c016810701ee19040108d1707a237d408c412b96ee2de40e08b6c823b35e417e86c8807b232c52e81c50079033624f868c801303340c181870011044e08981c10385044e62b81c717bd04360868c5717be074c62f410d821a140c65c410d839e0734608410b85820c1417f80051ca213842c086a9077205741124107892241047188361022503f600386ca81f716cc48540e780524382071c4cb0b0e113c2db40d9888a01cc09a80d8804706ec17e8023036902fe31480be81b3135c350842b00e618fc12b83a31aaa0b0c22040c9856e242a05fc6d109da125c2a8409d85460e6204bc2c3121501d603a81f5121501de0fb81571215014662380e10856135c028402380464042028c1290d5a0142039c6a10fb5017626c831680a310ec09f40458c521adc1c0403f8a7a00fc62f81c9189100fe0e081cf18f100b624980e32175006606c848d1c21001602881ff00320c0c0fd814f0502054c01f82bf000a017433080690c6e18f407d8107008a00b403b8423012e1fec5de40698d1208747098fd70265017602881ff00320c0c1408153007e0afc002805d0c6e18f42038107005a01dc2118097192a32f465282211279017634486d10d963f5c2de81db0d4608642a4849b08720272028c28100320afc002815300a201cc341805d0b661da41c280690c31017614080510032126c15f815300ba01de05085bd205a339421086f880e70a04028849b00320afc0a986d10b6616f402ec423012e3222028c28100320afc002830b00ee384c31b80e70cc21a3c0a7803f00e6041c01680510a5a01c412180fd00ba063c85f40738c6e2e0403940778502054c00c803f057e00141768fff0d420a347a390b11f262f3431b840700ee117424d843908fe027604b8283127d01de3508f491b4e339a039c237017e032408340698c7a1a943bf81e3005a18442ee841a807f042c00c86a7050236ac15a8faf057e00140a98e01050a1bb431b8ce7013a00b4181842300d200fc502895d1cbe1e8c66f89a2807f01cc4e2803f191101ce72f87a319c201cc6444069884632240348076821700643538281057e053416e8285025210ba083c77f0b2503564578f1110cd034e3d18cdf14150276002830b03b604aa04bc06900e500660a9801880ef14dc5a64073807e2c2c1fb8b1c80bb027404b40199296254403b810b0996006402b810900e6001416e816912a625342658dc10d2a0014008827f0f4a36d4330821f037e0bbc02e8949128a165c35c86291b1901762658dc10d2a1e946da80eb128a165c26186b9055618a43a787510e8e017445a825d1aea0b6c4a1405d80ba047408380a9014e035406986f4821701cc15e800505c20c2c0fd809e80e7054c49e894b00ae01cc1908952821324fc074cf9912a501ce4a5814f00ee36ac039883112c612147b787a31a6e25542148b8480e7001403b865d00e612443478dab01d2015c242810913ba368c16a8a30821336ac0844073927a01dc6d5807300ae121403784df0f4634dc0854109821224fa085cf35127d01ce0a78073103103366328bab031630f205ec0a11c1616d47ab40778072252a028c5530fa500b632f849b0f3100260c08ba8800b) (ReplayFast.packedGroup 6 0x99404c404b953a02dc549404186aa03ec368862914da2a7454987ef150d00fe00b82d10026001c34f80551e4a1d5c396911b0ff2035c07d81490db21a8c35285c90c223f5c2a784fa806700ec00b82d10026389c004800709b23bbc7638d03007e00cc34f80551e4a1d5c396911b0ff203ec0a483cf0db100fe273845d1d8e3bbc00484d3208a022c01f403b802e03ac0098e270012001c26c841100961ee48528d03007600b401f80328077104406b8199045d00ce019847d150d00ce02f803315260104552403381d60b443ba8d84802f00640098e2702a200ec00b8032807f001c35381290ada380201dc4d90a0a201c42540339262006416880131c4e054436982ef0012001c24b881b020e213c4268d0310a202dc187835501dd0066168800f1c4e054400480f3003211dc22584e7082200cc01d888d0faa225a01dc71f15ee1bbc57f4033803211dc2738411043e0b4471381510da60bbc004803b020e00cc13b850908bd00ee22580f305a20b3c01d847b140a1f54448403b90f21f5443d40199e2203cc1688e2702a2006401f803b0f720b3c004806310f2217443d80b706a9018e19a883a807700fc07980190c661e5471381510da613641678505066a11f471384d900120544282889501aa222c8528e010076227201fc00f1c4e054426c803f0b9a1c7c23e8b10807f03cc00c800f1c4e05443dc803f11020cd444b403f8e3e27fa00cc019095612a409040339c4e002409b8eef214a10ac00384d306aa0a1482290910c16022c00e40198cb2116c3194013803205443fe80191c4e054440782d100320544713807117722ec40098ba50156005c412401985a2005c01980ab01b634dc3ab801904aa0be200cc2d1002e00cc71381510012136401f84970032232201fc0ab05a201f467c88f10fde23d2019ce2701d60b444c5826b1179006624480eb07ae0cd4055864f0165003e00c8e270cda003c24b87b902a20024019882313261c7c1eb866112b100ce2e380191c4e19b400784970f72054417780330fde251a019c0b10da6429c61282eb103601c43fd8ba48033136423e8e27001e00240a88a0b1086005c3f78a16802f10443dc80090112139a007c00902a227f43dc883705a203ac4fa80ab02961ca4396878d0ff227cc2ea84551d7500365bb8b7903922df2004c1530012104c1bd841709a63bbc273845d08c2060c690906d001a3d3c098851d001e105c1bd84e708c2065426a85d908ca118c777841300660064003803f05d228fc00b80a3048e17fc0b68c84807f0dec89d8079062a146c01f40098032002411f80b1082e267c7138c2707d6263a017c565032e00d41b5401d80ea05ec62540098336253c20b84e70932002403180090826054c0174009882e139c24c84131dde02c40038009003a0aa404a8cb5190202e48538bb704b2067464c4033882e00640038fc51c4e38447778499006601b4004801d016201bc12c80670552025464c8c81196a02e40ce8bb680df066c4a7406d9c22126420b8eef1c4e001c043808500660bbc70884991c4e3f140cd84170032001c05890a7012a220444b806d07d6215c60f869100dd02561548c20810b00cc7088499082e3bbc7138fc5033600640038009112a21fc45683eb003a0aa423840339c2212640cd8033010a20aa043c01d001102160198e270336054c5618fc515ae0fac7088463015603d2019c0331c221264031c153103d00ce0a98032803b02840a2801d02921c4c09940339c4e3f14017c97d062225e200ec0a1028a0ed2004ce11092a01c424681530336105c003801d030602840318145013602f41be83b500661c4c119832f00ee183c27781bd0bda1a4413d8177001222d200ece11091a125422e8153082e001c2698159003a10b404280fd189500760a98159082e00bc00e81650c3100be003815302b200bc120408582ba04e2037c06f015e0a8c55b8869153e0c44544406f85520a9c53b8a7d14ea0c4442d406b96f2073c5be402f89a6020420b818102de00bc07e81b909e2066c215832f02a605440b48ff7051201ac13e8c7c80970254043841109a6025c0c1805903da012c0378ff70c2901be02c83ab09a6104404a8087012e05fc056815100dd012e20884e70f720bbc208815109a602540438097029201640ad801304fa12e40ea82131c963f14762811700960024042405989a6104404a8087012e0544003856b1f4a0164094815b027e02b4037ceef1d25016604f84d30822025404380970f7205447e28213068616147d28129052244ec262829509ce066402c806e813f104422e84e6812f060407e84670329025604a84610822139a037cfe300dd025620884e708223b1c690808989b21264497848d092a02244ca898d134e017c1fb830f1dd62ef2044c2ef1f9901f623e816680f30dec2d6913a80df001413a825118f5012e5fb8bb30176326a007c07d0096003a02cc4630445013e33080cc809b0fc43808d370f0e089a00bc6250d650056003894b002e25041598039002e2504002804d002a04ec183810b0411013649f800505fe04ec183804d000a032c64282d305ae272a018c263013d000e081810f0005006e10687aa802f00c4150801b002e206201ec0111289006e00d895100620a841ff8f6f0902113c67084cb006200e415082a503260bdc39587590962))) (q (q (ReplayFast.packedGroup 6 0x5fc0a880d11032104c4a1877d0f6e00344a74011927e000c0028941001225340a884131032250c0758e3f00be253c026800d892e103a001c00d1282054c001400d85de000c00b8011002a006449f8013055225440068953022a033c25b8191048100360018019127e004c15489510d4e04a417784d3002e004400a8007129a12dc1f28947001a11b40b8400d82560d34006401385de000c0098953000e12dc04740138006006449f812909a6005c008801502a200ec3568819127a0a7c00983730d62253c4a18f451a12104c2994019854613a40a888188007252c0018941005224fc09182a305920a9404e803712a2254c00c894c802f005c4a2801d1296000466a87a31a6e006a00ec01d02a6250400b8945012600545f684b7000e254c7e28947016202ac5e2401d82a6250400b89450022005415182a9127e254409481a5212238041428245058e00747fc8511042a02dc25b8159100e19248528946802f005c49f80291296004400a80090252054c09f84b70039005e011894b0012054c0088015128212dc15180168047004400a800312820a8c011801780ea005c1c4802720da02d2011c0150006004425b81590046182c6398cb5022610040178942804712dc00a8077006a05840c583b5082a10fc4a14011802a00440bc818d031e0432008c0231296004401840238062054c0048941096e054400a80230252134c019813f129a060401c818701fa4114487901112a23f8c24681a30b8100e62158b5f16f240440e9819f16f900ce7fb8081037203f4278806b030a2db2018c945006200a44a584d3006625342cd8153096e00e47fb808116fa03f201cc0930c462d7c0968134806700c4014894b0a1a00c4014894b03020164003894712a617c405b4029800600a2018c093002a24fc0c680231296000c4a082a317fd008e0ab8127031e06340bc8b5d02a2008c09f401f80222514000c0031282337c00087a300ca34dc4a9910f003d002e00589528043000c4a08ce10f4634dc008893f00aa37bc4a9801f801624f2000c819003e0084001894119be1ea43e587af0ec21e9468987550f4e0fec05589470152029c25584af0246047c0a08143127e00a4018815f00021d3401c80e1129211e46d483db1d7e250c186849d00660be417b8249055e1ad439e8391129a058c02285f50a3e193c37d845a8073000c091893f005212bc66f87a50eaa0fec264803d061a00e41cb403d8006048c49f8029095e337c3d28d130eaa0fec26480ab128e311c4a48da907b6250c019839b007302340bf40338c52163468089510e7a165c1c8894c8063024466c830d0626311c4a4401f99be1e943aa8021095e047c0188091003e3362010c0031282337c3d18d370992338c49e800b12a63e64192893f12a2008401c400b8006250400580388063057c87240258006017200dc003128200a46f4893e8007005400d80390006254c01287bd129211e4263814f103203ac018893f0246083c18d8d87128e0fec08289448063006c0198038804b000c4a9801b007225442658033028d000e00d8039002a36ac02b893f0202009400182e11f9200c2001c951000a005449e8003022203da012cddf1f25006e0028015129a00944a7801b127e048c202822b12a6015c07584850e8625440398e45129210a46c3401b929a00944a78dab12a6001400a803d127a098c16e801b12a2053403481a5050a0044648401b8cc2101426585990d2a0c8c3d287a70f5236d470387cb0d721e045b885f90c5201142e785cb0a7613fc0278491093620644a4894301d618b400d87ad00b6029c0548cf48067001400a8dab12a600f449e82dd1fd63f244a188b50022053c030894500e22d645ad803300f6254201ec32100ad00ce2658dab12a6001400a83fb19be024c1a787a50f5e24f4062870905ba3fac3148fc9051e1fec0614029928200944a78033127a0b3400a80290ce6438417c88b512a209241268819093e03c436689491fa6254a014c0f312820b3400a875f005237f41f9895308f22064028894880770b8c0ba4033801600844a98fe301ce2542010c6a7004100b618e8947005208ac7cc911b129a13240c189448043008400a86ca8043002c4a984d905de18a431f894919c2131c3d887af1f320344384893f212200440aa808d128a03e424f826907f62d8408d400b8cc2005400589510d423d1c5e685c90d96144406f86371202251a005c00b129a1ad401087a90f9600b44a8893f216e172475c803c8043101466b8ce106460f0c4228a23146a0384010402d854a2542005c01912a2002c0198947003225440058033024a00ec01682ef0bbe0a5a016c12513b6271c50b80f31bde00b469b818301a500ee4a786ad0776251a019c125099600cc35682f103120b3432e89c6806728ec178400b8032254400580eb00a61e8c69b8db30d2224fa005c01912a204944a7800b1031006600a86a10d96377c01c400b8d22002a00bcc4b0231004e8688210801f0b9406d4007801e1364003801308fa26c2009c0070032004c0078e2702a200243dc880710ae298452987ef14ad001e00c80131c4e00240038033007e005c24b881b020e340c01d881b0c160a144aa403b990e27044dd830f1379005e01f80330076005c1688e270012001c26980410fda012c35382850c1616845bf8c8500fe) (ReplayFast.packedGroup 3 0x2542006c009128a000c00284d9128211f44a785ef02a2206407580151a12250c244800d127e37a426d87250e4e25446898e0701da115c4a48249099a0c3c05f8434801b000c0028151103234244a1805f091200244a284d9128211f44a7849707fa00340bf802b011a252406184cd061e1c0c382812f1a261dec124824d086a0d741a5893c801b000c002812902a22064684894300be00244a284d908fa253c1fe85ef01d6134c00a80d10f5a1c6438e8d130e0e1f2c1ed80c112920294076804901ba254475c85970bf217245e0853b00863b9c02380ff0cc206bc1ee821b06610026001800512820024050894d0022)) (q (ReplayFast.packedGroup 2 0x1c4a582c9005a002a004c0071296007c012894a800f000c002894102a220640048945002a00344a680071c4e254c4a1817d1f8a25444a3845301560c4449f800f04e2253a006c003000a054440c80eb128200244a284d907fa11f44a7800d128e0dd41f280ab12a6197478380830d5a1a843f2893f018e) (ReplayFast.packedGroup 1 0x18005000e0c5c005893d001224fc003894b103200044a280211e6a252469b90d70f46308c4a1400b801224fc00180051282))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25347 : (runProg 6 (evenMask 217) (s25347,get4 s25347 0) p25347).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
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
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h24 h26 h64 h78 h79 h80 h87 h90 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4369 u23 23) u26 26) u87 87) u90 90)
  have u81 := (R (R (R (R Z4370 u23 23) u26 26) u87 87) u90 90)
  have u33 := (R (R (R (R Z4371 u23 23) u26 26) u87 87) u90 90)
  have u97 := (R (R (R (R Z4372 u23 23) u26 26) u87 87) u90 90)
  have u15 := (R (R (R (R (R Z5222 u23 23) u26 26) u79 79) u87 87) u90 90)
  have u47 := (R u45 (R u43 (R u15 Z2395 15) 43) 45)
  have good : Claims4 f s25347 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z4941,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1245,(R (R Z5624 u26 26) u90 90),Z1245,Z1245⟩,⟨(R u8 Z2067 8),Z7009,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2872⟩,⟨⟨(R u65 Z226 65),Z5027,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1469,Z5716,Z1469,Z1469⟩,⟨(R u43 Z2247 43),(R (R (R Z7659 u24 24) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3082⟩,⟨⟨Z565,Z5410,Z565,Z565⟩,⟨(R u80 Z1657 80),Z5801,(R u80 Z1657 80),(R u80 Z1657 80)⟩,(R u49 Z2525 49),Z3392⟩,⟨⟨Z991,(R (R Z5546 u23 23) u87 87),Z991,Z991⟩,⟨(R u109 Z1930 109),(R (R (R Z6492 u24 24) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2718 113),Z3670⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4970 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1361,(R (R Z5640 u26 26) u90 90),Z1361,Z1361⟩,⟨(R Z2100 u72 72),(R (R Z7144 u64 64) u128 128),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z293 78),Z5047,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1519,Z5737,Z1519,Z1519⟩,⟨(R u45 Z2299 45),(R (R Z7753 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u45 (R u15 Z633 15) 45),(R (R Z5436 u26 26) u90 90),(R u45 (R u15 Z633 15) 45),(R u45 (R u15 Z633 15) 45)⟩,⟨Z1771,Z5831,Z1771,Z1771⟩,(R u49 Z2578 49),Z3439⟩,⟨⟨Z1034,(R (R Z5571 u23 23) u87 87),Z1034,Z1034⟩,⟨Z1970,Z6734,Z1970,Z1970⟩,Z2762,Z3756⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4987 u26 26) u90 90),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1409,Z5661,Z1409,Z1409⟩,⟨(R Z2202 u110 110),Z7413,(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z2986⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u24 24),(R (R Z5339 u23 23) u87 87),(R (R (R u8 Z378 8) u16 16) u24 24),(R (R (R u8 Z378 8) u16 16) u24 24)⟩,⟨(R u78 Z1561 78),Z5757,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u109 Z2326 109),Z7821,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3183⟩,⟨⟨(R u15 Z735 15),(R (R (R (R Z5511 u23 23) u26 26) u87 87) u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u107 Z1827 107),Z5858,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2645,Z3555⟩,⟨⟨Z1100,(R (R Z5592 u26 26) u90 90),Z1100,Z1100⟩,⟨(R Z2020 u47 47),(R (R Z6880 u64 64) u128 128),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2782,Z3818⟩⟩,⟨⟨⟨(R u8 Z160 8),Z5005,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1445,Z5691,Z1445,Z1445⟩,⟨(R u107 Z2228 107),Z7486,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u78 Z498 78),Z5361,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1605,Z5777,Z1605,Z1605⟩,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3252⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R (R Z5528 u23 23) u87 87),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨Z1867,Z6068,Z1867,Z1867⟩,Z2671,Z3619⟩,⟨⟨Z1133,(R (R Z5608 u26 26) u90 90),Z1133,Z1133⟩,⟨Z2050,(R Z6959 u24 24),Z2050,Z2050⟩,Z2827,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4949,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5628 u26 26) u90 90),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2077,Z7020,Z2077,Z2077⟩,Z2879⟩,⟨⟨(R u65 Z233 65),Z5032,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1496,Z5723,Z1496,Z1496⟩,⟨(R u43 Z2251 43),(R (R (R Z7677 u24 24) u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3100 u128 128)⟩,⟨⟨(R Z588 u16 16),Z5417,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u80 Z1668 80),Z5806,(R u80 Z1668 80),(R u80 Z1668 80)⟩,(R u113 Z2549 113),Z3399⟩,⟨⟨Z999,(R (R Z5550 u23 23) u87 87),Z999,Z999⟩,⟨Z1949,(R (R Z6650 u64 64) u128 128),Z1949,Z1949⟩,(R u113 Z2726 113),Z3682⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4975 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1387,(R (R Z5644 u26 26) u90 90),Z1387,Z1387⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z7169 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2946⟩,⟨⟨(R u15 (R u8 Z305 8) 15),Z5052,(R u15 (R u8 Z305 8) 15),(R u15 (R u8 Z305 8) 15)⟩,⟨Z1534,Z5742,Z1534,Z1534⟩,⟨(R u45 Z2307 45),(R (R Z7765 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R Z5441 u26 26) u90 90),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1778 u97 97),Z5835,(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2603 113),Z3464⟩,⟨⟨Z1040,(R (R Z5576 u23 23) u87 87),Z1040,Z1040⟩,⟨Z1981,(R (R Z6792 u64 64) u128 128),Z1981,Z1981⟩,Z2769,Z3761⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4991,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1413,Z5668,Z1413,Z1413⟩,⟨(R u43 Z2210 43),(R (R Z7422 u64 64) u128 128),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R Z2996 u90 90)⟩,⟨⟨(R u1 Z414 1),(R (R Z5343 u26 26) u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u15 Z1575 15),Z5761,(R u15 Z1575 15),(R u15 Z1575 15)⟩,⟨(R u45 Z2331 45),(R (R Z7836 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R (R Z5515 u23 23) u26 26) u87 87) u90 90),(R (R (R u15 Z748 15) u16 16) u47 47),(R (R (R u15 Z748 15) u16 16) u47 47)⟩,⟨Z1837,Z5862,Z1837,Z1837⟩,Z2651,Z3589⟩,⟨⟨Z1104,(R (R Z5596 u26 26) u90 90),Z1104,Z1104⟩,⟨Z2026,(R Z6905 u24 24),Z2026,Z2026⟩,Z2787,Z3827⟩⟩,⟨⟨⟨Z187,Z5010,Z187,Z187⟩,⟨Z1449,Z5697,Z1449,Z1449⟩,⟨(R u107 Z2233 107),(R Z7574 u24 24),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u107 Z3044 107)⟩,⟨⟨Z512,Z5373,Z512,Z512⟩,⟨(R (R Z1622 u79 79) u87 87),Z5785,(R (R Z1622 u79 79) u87 87),(R (R Z1622 u79 79) u87 87)⟩,(R u49 Z2496 49),(R Z3261 u128 128)⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R (R Z5533 u23 23) u87 87),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨Z1885,(R (R Z6100 u64 64) u128 128),Z1885,Z1885⟩,Z2675,Z3637⟩,⟨⟨Z1137,(R (R Z5612 u26 26) u90 90),Z1137,Z1137⟩,⟨Z2054,Z6967,Z2054,Z2054⟩,(R Z2837 u87 87),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4957,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1279 u17 17) u26 26),(R (R Z5632 u26 26) u90 90),(R (R Z1279 u17 17) u26 26),(R (R Z1279 u17 17) u26 26)⟩,⟨Z2083,(R (R Z7033 u64 64) u128 128),Z2083,Z2083⟩,(R Z2888 u128 128)⟩,⟨⟨(R u8 Z260 8),Z5036,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1506,Z5728,Z1506,Z1506⟩,⟨(R u107 Z2271 107),(R (R (R Z7687 u24 24) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u80 Z603 80),(R (R Z5424 u23 23) u87 87),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1748,Z5814,Z1748,Z1748⟩,(R u113 Z2553 113),Z3417⟩,⟨⟨Z1019,(R (R Z5558 u23 23) u87 87),Z1019,Z1019⟩,⟨Z1959,(R (R Z6686 u64 64) u128 128),Z1959,Z1959⟩,Z2737,Z3707⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4979 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1394,(R (R Z5648 u26 26) u90 90),Z1394,Z1394⟩,⟨Z2155,(R (R Z7256 u64 64) u128 128),Z2155,Z2155⟩,Z2958⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u87 87),Z5056,(R (R (R Z350 u72 72) u79 79) u87 87),(R (R (R Z350 u72 72) u79 79) u87 87)⟩,⟨Z1547,Z5747,Z1547,Z1547⟩,⟨(R u45 Z2311 45),Z7780,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z5463,(R u80 (R u78 Z699 78) 80),(R u80 (R u78 Z699 78) 80)⟩,⟨(R Z1782 u97 97),Z5840,(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u113 Z2613 113),Z3493⟩,⟨⟨Z1076,(R (R Z5584 u23 23) u87 87),Z1076,Z1076⟩,⟨(R Z1993 u110 110),(R (R (R Z6828 u24 24) u64 64) u128 128),(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2774,Z3765⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4996,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1421,Z5676,Z1421,Z1421⟩,⟨(R u43 Z2216 43),Z7449,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u43 Z3002 43)⟩,⟨⟨Z459,(R (R Z5348 u26 26) u90 90),Z459,Z459⟩,⟨(R u15 Z1582 15),Z5767,(R u15 Z1582 15),(R u15 Z1582 15)⟩,(R u45 Z2337 45),(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R (R (R (R Z5519 u23 23) u26 26) u87 87) u90 90),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨Z1849,Z5867,Z1849,Z1849⟩,Z2662,Z3602⟩,⟨⟨Z1114,(R (R Z5600 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2038,Z6933,Z2038,Z2038⟩,Z2795,Z3854⟩⟩,⟨⟨⟨(R Z192 u72 72),Z5014,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1459,Z5706,Z1459,Z1459⟩,⟨(R u107 Z2239 107),Z7601,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3067⟩,⟨⟨(R u43 (R u15 Z530 15) 43),Z5387,(R u43 (R u15 Z530 15) 43),(R u43 (R u15 Z530 15) 43)⟩,⟨Z1626,Z5790,Z1626,Z1626⟩,(R u113 Z2507 113),Z3321⟩,⟨⟨Z971,(R (R Z5537 u23 23) u87 87),Z971,Z971⟩,⟨Z1889,Z6316,Z1889,Z1889⟩,Z2680,Z3644⟩,⟨⟨Z1143,(R (R Z5616 u26 26) u90 90),Z1143,Z1143⟩,⟨(R u8 Z2059 8),(R Z6980 u24 24),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2841,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R (R (R Z4966 u23 23) u26 26) u87 87) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1302 u81 81) u90 90),(R (R Z5636 u26 26) u90 90),(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,⟨Z2092,(R Z7114 u24 24),Z2092,Z2092⟩,(R Z2892 u128 128)⟩,⟨⟨(R u78 Z282 78),Z5041,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1514,Z5732,Z1514,Z1514⟩,⟨(R u107 Z2275 107),(R (R Z7740 u64 64) u128 128),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u80 Z610 80),(R (R Z5431 u26 26) u90 90),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R Z1755 u33 33),Z5821,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2557 113),Z3433⟩,⟨⟨Z1028,(R (R Z5566 u23 23) u87 87),Z1028,Z1028⟩,⟨Z1966,(R (R Z6710 u64 64) u128 128),Z1966,Z1966⟩,Z2749,Z3716⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4983 u26 26) u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1399,(R (R Z5652 u26 26) u90 90),Z1399,Z1399⟩,⟨Z2178,(R (R Z7289 u64 64) u128 128),Z2178,Z2178⟩,Z2975⟩,⟨⟨(R u8 Z360 8),(R (R Z5329 u23 23) u87 87),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1554,Z5752,Z1554,Z1554⟩,⟨(R u109 Z2322 109),(R (R Z7793 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 (R u78 Z709 78) 80),Z5491,(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨(R u43 Z1802 43),Z5848,(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2626,Z3519⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R Z5588 u26 26) u90 90),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2006,(R (R Z6862 u64 64) u128 128),Z2006,Z2006⟩,Z2778,Z3793⟩⟩,⟨⟨⟨(R u8 Z152 8),Z5001,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1432,Z5686,Z1432,Z1432⟩,⟨(R u43 Z2224 43),Z7464,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z5352,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u15 Z1591 15),Z5772,(R u15 Z1591 15),(R u15 Z1591 15)⟩,Z2435,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z906 u17 17),(R (R Z5524 u23 23) u87 87),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1859,(R (R Z6026 u64 64) u128 128),Z1859,Z1859⟩,Z2667,Z3615⟩,⟨⟨Z1124,(R (R Z5604 u26 26) u90 90),Z1124,Z1124⟩,⟨Z2046,Z6938,Z2046,Z2046⟩,Z2816,Z3861⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5021,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1463 u90 90),Z5711,(R Z1463 u90 90),(R Z1463 u90 90)⟩,⟨(R u43 Z2243 43),(R (R Z7629 u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3076⟩,⟨⟨(R u107 Z548 107),Z5399,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5796,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,(R u113 Z2515 113),Z3326⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z5542 u23 23) u87 87),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R Z1913 u33 33),(R Z6458 u24 24),(R Z1913 u33 33),(R Z1913 u33 33)⟩,(R u113 Z2708 113),Z3653⟩,⟨⟨Z1147,(R (R Z5620 u26 26) u90 90),Z1147,Z1147⟩,⟨Z2063,Z6997,Z2063,Z2063⟩,(R (R Z2866 u24 24) u64 64),Z3886⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4942,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5625 u26 26) u90 90),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u8 Z2068 8),Z7012,(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2873⟩,⟨⟨(R u65 Z227 65),Z5028,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1471,Z5718,Z1471,Z1471⟩,⟨(R u43 Z2248 43),(R Z7663 u24 24),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3092⟩,⟨⟨Z567,Z5412,Z567,Z567⟩,⟨(R u80 Z1659 80),Z5803,(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R u49 Z2526 49),Z3393⟩,⟨⟨Z992,(R (R Z5547 u23 23) u87 87),Z992,Z992⟩,⟨(R u109 Z1931 109),(R (R Z6565 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2719 113),Z3672⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4971 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1383,(R (R Z5641 u26 26) u90 90),Z1383,Z1383⟩,⟨(R Z2101 u72 72),Z7146,(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z296 u72 72),Z5048,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1521,Z5739,Z1521,Z1521⟩,⟨(R u45 Z2300 45),Z7757,(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u45 (R u15 Z634 15) 45),(R (R Z5437 u26 26) u90 90),(R u45 (R u15 Z634 15) 45),(R u45 (R u15 Z634 15) 45)⟩,⟨Z1772,Z5832,Z1772,Z1772⟩,(R u49 Z2579 49),Z3460⟩,⟨⟨Z1037,(R (R Z5572 u23 23) u87 87),Z1037,Z1037⟩,⟨Z1975,Z6743,Z1975,Z1975⟩,Z2763,Z3758⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4988 u26 26) u90 90),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1410,Z5662,Z1410,Z1410⟩,⟨(R Z2203 u110 110),Z7414,(R Z2203 u110 110),(R Z2203 u110 110)⟩,Z2989⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R (R Z5340 u26 26) u90 90),(R (R (R u8 Z379 8) u16 16) u24 24),(R (R (R u8 Z379 8) u16 16) u24 24)⟩,⟨(R u78 Z1565 78),Z5758,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u109 Z2327 109),(R (R Z7822 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u15 Z738 15),(R (R (R (R Z5512 u23 23) u26 26) u87 87) u90 90),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u107 Z1828 107),Z5859,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2646,Z3572⟩,⟨⟨Z1101,(R (R Z5593 u26 26) u90 90),Z1101,Z1101⟩,⟨(R Z2021 u47 47),(R (R Z6883 u64 64) u128 128),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2783,Z3820⟩⟩,⟨⟨⟨Z175,Z5006,Z175,Z175⟩,⟨Z1446,Z5692,Z1446,Z1446⟩,⟨(R u107 Z2229 107),(R (R (R Z7511 u24 24) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z500,Z5362,Z500,Z500⟩,⟨Z1611,Z5778,Z1611,Z1611⟩,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3255⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R (R Z5530 u23 23) u87 87),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨Z1875,Z6070,Z1875,Z1875⟩,Z2672,Z3620⟩,⟨⟨Z1134,(R (R Z5609 u26 26) u90 90),Z1134,Z1134⟩,⟨Z2051,Z6961,Z2051,Z2051⟩,Z2830,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4950,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1253 u72 72),(R (R Z5629 u26 26) u90 90),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2078,(R (R Z7021 u64 64) u128 128),Z2078,Z2078⟩,Z2882⟩,⟨⟨(R u65 Z239 65),Z5033,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1501,Z5724,Z1501,Z1501⟩,⟨(R u43 Z2252 43),(R (R (R Z7681 u24 24) u64 64) u128 128),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3101 u128 128)⟩,⟨⟨(R Z590 u16 16),(R (R (R (R Z5418 u23 23) u26 26) u87 87) u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1673 u128 128),Z5807,(R Z1673 u128 128),(R Z1673 u128 128)⟩,(R u113 Z2550 113),Z3412⟩,⟨⟨Z1003,(R (R Z5552 u23 23) u87 87),Z1003,Z1003⟩,⟨Z1950,(R (R Z6669 u64 64) u128 128),Z1950,Z1950⟩,Z2731,Z3683⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4976 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1389,(R (R Z5645 u26 26) u90 90),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7172 u64 64) u128 128),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2947⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z5053,(R u15 (R u8 Z309 8) 15),(R u15 (R u8 Z309 8) 15)⟩,⟨(R (R Z1540 u14 14) u26 26),Z5744,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2308 45),(R (R Z7767 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u109 Z663 109),(R (R Z5442 u26 26) u90 90),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1779 u97 97),Z5836,(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2604 113),Z3465⟩,⟨⟨Z1041,(R (R Z5577 u23 23) u87 87),Z1041,Z1041⟩,⟨Z1982,(R (R Z6805 u64 64) u128 128),Z1982,Z1982⟩,Z2771,Z3762⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4993,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1418,Z5669,Z1418,Z1418⟩,⟨(R u43 Z2212 43),(R Z7425 u24 24),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2997 u90 90)⟩,⟨⟨(R u65 Z440 65),(R (R Z5344 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1576,Z5764,Z1576,Z1576⟩,⟨(R u45 Z2332 45),(R (R Z7839 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R (R Z5516 u23 23) u26 26) u87 87) u90 90),(R (R (R u15 Z749 15) u16 16) u47 47),(R (R (R u15 Z749 15) u16 16) u47 47)⟩,⟨Z1840,Z5864,Z1840,Z1840⟩,Z2652,Z3591⟩,⟨⟨Z1105,(R (R Z5597 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2029,Z6909,Z2029,Z2029⟩,Z2789,Z3829⟩⟩,⟨⟨⟨(R Z188 u72 72),Z5011,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1456,Z5700,Z1456,Z1456⟩,⟨(R u107 Z2234 107),(R (R (R Z7577 u24 24) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 (R u15 Z519 15) 43),Z5379,(R u43 (R u15 Z519 15) 43),(R u43 (R u15 Z519 15) 43)⟩,⟨(R (R Z1623 u79 79) u87 87),Z5786,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,(R u49 Z2499 49),(R Z3262 u128 128)⟩,⟨⟨Z936,(R (R Z5534 u23 23) u87 87),Z936,Z936⟩,⟨Z1886,(R (R Z6168 u64 64) u128 128),Z1886,Z1886⟩,Z2677,Z3639⟩,⟨⟨Z1139,(R (R Z5613 u26 26) u90 90),Z1139,Z1139⟩,⟨(R u8 Z2056 8),(R (R Z6970 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R Z2838 u87 87),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4959,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1292,(R (R Z5633 u26 26) u90 90),Z1292,Z1292⟩,⟨Z2086,(R (R Z7036 u64 64) u128 128),Z2086,Z2086⟩,Z2889⟩,⟨⟨(R u8 Z263 8),Z5038,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1507,Z5729,Z1507,Z1507⟩,⟨(R u107 Z2272 107),Z7721,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3105⟩,⟨⟨(R u80 Z604 80),(R (R Z5425 u23 23) u87 87),(R u80 Z604 80),(R u80 Z604 80)⟩,⟨Z1749,Z5815,Z1749,Z1749⟩,(R u113 Z2554 113),Z3418⟩,⟨⟨Z1021,(R (R Z5559 u23 23) u87 87),Z1021,Z1021⟩,⟨Z1962,(R (R Z6697 u64 64) u128 128),Z1962,Z1962⟩,Z2742,Z3708⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4980 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1395,(R (R Z5649 u26 26) u90 90),Z1395,Z1395⟩,⟨Z2175,(R (R Z7277 u64 64) u128 128),Z2175,Z2175⟩,Z2960⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u87 87),(R (R Z5314 u26 26) u90 90),(R (R (R Z351 u72 72) u79 79) u87 87),(R (R (R Z351 u72 72) u79 79) u87 87)⟩,⟨(R u78 Z1548 78),Z5748,(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R (R u45 Z2312 45) u47 47),(R (R Z7781 u64 64) u128 128),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3153⟩,⟨⟨(R u80 (R u78 Z700 78) 80),Z5475,(R u80 (R u78 Z700 78) 80),(R u80 (R u78 Z700 78) 80)⟩,⟨Z1784,Z5841,Z1784,Z1784⟩,(R u113 Z2614 113),Z3496⟩,⟨⟨Z1077,(R (R Z5585 u23 23) u87 87),Z1077,Z1077⟩,⟨(R Z1994 u110 110),Z6840,(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2775,Z3767⟩⟩,⟨⟨⟨Z139,Z4997,Z139,Z139⟩,⟨Z1423,Z5678,Z1423,Z1423⟩,⟨(R u43 Z2218 43),(R (R Z7452 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z463,(R (R Z5349 u26 26) u90 90),Z463,Z463⟩,⟨(R u15 Z1584 15),Z5768,(R u15 Z1584 15),(R u15 Z1584 15)⟩,(R u109 (R u107 Z2409 107) 109),Z3211⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R (R (R Z5520 u23 23) u26 26) u87 87) u90 90),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1853,Z5868,Z1853,Z1853⟩,Z2663,Z3609⟩,⟨⟨Z1115,(R (R Z5601 u26 26) u90 90),Z1115,Z1115⟩,⟨Z2041,(R Z6934 u24 24),Z2041,Z2041⟩,Z2808,Z3858⟩⟩,⟨⟨⟨(R Z193 u72 72),Z5017,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1460 u90 90),Z5707,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u107 Z2240 107),(R (R Z7604 u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u43 (R u15 Z531 15) 43),Z5393,(R u43 (R u15 Z531 15) 43),(R u43 (R u15 Z531 15) 43)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5791,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,(R u113 Z2508 113),Z3322⟩,⟨⟨Z982,(R (R Z5539 u23 23) u87 87),Z982,Z982⟩,⟨Z1890,Z6336,Z1890,Z1890⟩,(R u49 Z2687 49),Z3649⟩,⟨⟨Z1144,(R (R Z5617 u26 26) u90 90),Z1144,Z1144⟩,⟨Z2060,(R (R (R Z6981 u24 24) u64 64) u128 128),Z2060,Z2060⟩,Z2852,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R Z4967 u23 23) u87 87),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1304 u81 81) u90 90),(R (R Z5637 u26 26) u90 90),(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,⟨(R Z2097 u72 72),(R (R (R Z7117 u24 24) u64 64) u128 128),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R u49 Z2902 49)⟩,⟨⟨Z283,Z5042,Z283,Z283⟩,⟨Z1515,Z5734,Z1515,Z1515⟩,⟨(R u107 Z2276 107),Z7742,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u45 Z3117 45)⟩,⟨⟨Z615,(R (R Z5433 u26 26) u90 90),Z615,Z615⟩,⟨Z1768,Z5822,Z1768,Z1768⟩,(R u113 Z2558 113),Z3434⟩,⟨⟨Z1031,(R (R Z5567 u23 23) u87 87),Z1031,Z1031⟩,⟨Z1967,Z6724,Z1967,Z1967⟩,Z2750,Z3719⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4984 u26 26) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1403,Z5653,Z1403,Z1403⟩,⟨Z2195,(R (R Z7292 u64 64) u128 128),Z2195,Z2195⟩,Z2978⟩,⟨⟨(R u8 Z366 8),(R (R Z5331 u23 23) u87 87),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u78 Z1555 78),Z5753,(R u78 Z1555 78),(R u78 Z1555 78)⟩,⟨(R u109 Z2323 109),(R (R Z7802 u64 64) u128 128),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5498,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R Z1807 u33 33),Z5849,(R Z1807 u33 33),(R Z1807 u33 33)⟩,Z2628,Z3521⟩,⟨⟨(R Z1093 u81 81),(R (R Z5589 u26 26) u90 90),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2009,(R (R Z6868 u64 64) u128 128),Z2009,Z2009⟩,Z2779,Z3794⟩⟩,⟨⟨⟨Z156,Z5002,Z156,Z156⟩,⟨Z1433,Z5687,Z1433,Z1433⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R Z7467 u64 64) u128 128),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u78 Z486 78),Z5353,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1594 u23 23),Z5773,(R Z1594 u23 23),(R Z1594 u23 23)⟩,(R (R Z2456 u47 47) u64 64),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R (R Z908 u17 17) u26 26),(R (R Z5525 u23 23) u87 87),(R (R Z908 u17 17) u26 26),(R (R Z908 u17 17) u26 26)⟩,⟨Z1862,(R (R Z6028 u64 64) u128 128),Z1862,Z1862⟩,Z2668,Z3616⟩,⟨⟨Z1125,(R (R Z5605 u26 26) u90 90),Z1125,Z1125⟩,⟨Z2047,Z6939,Z2047,Z2047⟩,Z2818,Z3862⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5022,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1464,Z5713,Z1464,Z1464⟩,⟨(R u43 Z2244 43),(R Z7644 u24 24),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u107 Z554 107),Z5400,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5798,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3327⟩,⟨⟨(R Z986 u81 81),(R (R Z5543 u23 23) u87 87),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u109 Z1918 109),(R Z6460 u24 24),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u113 Z2712 113),Z3654⟩,⟨⟨Z1238,(R (R Z5621 u26 26) u90 90),Z1238,Z1238⟩,⟨(R u8 Z2064 8),(R (R Z7000 u64 64) u128 128),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2867,(R (R Z4938 u23 23) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4944,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5626 u26 26) u90 90),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u8 Z2069 8),Z7014,(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2876⟩,⟨⟨(R u65 Z231 65),Z5029,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1490,Z5719,Z1490,Z1490⟩,⟨(R u43 Z2249 43),(R (R (R Z7666 u24 24) u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3093⟩,⟨⟨Z579,Z5415,Z579,Z579⟩,⟨(R u80 Z1663 80),Z5804,(R u80 Z1663 80),(R u80 Z1663 80)⟩,(R u49 Z2530 49),Z3394⟩,⟨⟨Z993,(R (R Z5548 u23 23) u87 87),Z993,Z993⟩,⟨(R Z1939 u97 97),Z6588,(R Z1939 u97 97),(R Z1939 u97 97)⟩,(R u113 Z2720 113),Z3675⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4972 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1384,(R (R Z5642 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7151 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u113 Z2937 113)⟩,⟨⟨Z300,Z5049,Z300,Z300⟩,⟨Z1523,Z5740,Z1523,Z1523⟩,⟨(R u45 Z2301 45),(R (R Z7758 u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z5439 u26 26) u90 90),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1774,Z5833,Z1774,Z1774⟩,(R u49 Z2588 49),Z3462⟩,⟨⟨Z1038,(R (R Z5573 u23 23) u87 87),Z1038,Z1038⟩,⟨Z1976,(R (R Z6747 u64 64) u128 128),Z1976,Z1976⟩,Z2764,Z3759⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4989 u26 26) u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1411,Z5665,Z1411,Z1411⟩,⟨(R Z2204 u110 110),Z7415,(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z2994 u90 90)⟩,⟨⟨Z406,(R (R Z5341 u26 26) u90 90),Z406,Z406⟩,⟨(R Z1567 u90 90),Z5759,(R Z1567 u90 90),(R Z1567 u90 90)⟩,⟨(R (R u109 Z2328 109) u110 110),Z7828,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3193⟩,⟨⟨(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R (R Z5513 u23 23) u26 26) u87 87) u90 90),(R (R (R u15 Z746 15) u16 16) u47 47),(R (R (R u15 Z746 15) u16 16) u47 47)⟩,⟨(R u107 Z1830 107),Z5860,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2648,Z3575⟩,⟨⟨Z1102,(R (R Z5594 u26 26) u90 90),Z1102,Z1102⟩,⟨(R Z2022 u47 47),Z6892,(R Z2022 u47 47),(R Z2022 u47 47)⟩,Z2784,Z3823⟩⟩,⟨⟨⟨Z176,Z5008,Z176,Z176⟩,⟨Z1447,Z5694,Z1447,Z1447⟩,⟨(R u107 Z2230 107),(R (R Z7530 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u78 Z503 78),Z5364,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R (R Z1619 u79 79) u87 87),Z5783,(R (R Z1619 u79 79) u87 87),(R (R Z1619 u79 79) u87 87)⟩,(R u80 Z2479 80),(R Z3258 u128 128)⟩,⟨⟨(R Z932 u81 81),(R (R Z5531 u23 23) u87 87),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1876,Z6088,Z1876,Z1876⟩,Z2673,Z3632⟩,⟨⟨Z1135,(R (R Z5610 u26 26) u90 90),Z1135,Z1135⟩,⟨Z2052,Z6962,Z2052,Z2052⟩,(R Z2835 u87 87),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4951,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1254,(R (R Z5630 u26 26) u90 90),Z1254,Z1254⟩,⟨Z2080,(R (R Z7026 u64 64) u128 128),Z2080,Z2080⟩,Z2885⟩,⟨⟨Z247,Z5034,Z247,Z247⟩,⟨Z1503,Z5725,Z1503,Z1503⟩,⟨(R u107 Z2269 107),(R (R (R Z7684 u24 24) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3102⟩,⟨⟨(R u80 Z592 80),(R (R Z5419 u23 23) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1731,Z5811,Z1731,Z1731⟩,(R u113 Z2551 113),Z3413⟩,⟨⟨Z1005,(R (R Z5556 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1955,(R (R Z6670 u64 64) u128 128),Z1955,Z1955⟩,Z2734,Z3684⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4977 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1392,(R (R Z5646 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7195,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2952⟩,⟨⟨(R (R (R Z347 u72 72) u79 79) u87 87),Z5054,(R (R (R Z347 u72 72) u79 79) u87 87),(R (R (R Z347 u72 72) u79 79) u87 87)⟩,⟨(R (R Z1542 u14 14) u26 26),Z5745,(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u45 Z2309 45),(R (R Z7768 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u109 Z664 109),Z5443,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1780 u97 97),Z5837,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2605 113),Z3467⟩,⟨⟨(R (R Z1063 u17 17) u23 23),(R (R Z5578 u23 23) u87 87),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨(R Z1990 u110 110),(R (R Z6817 u64 64) u128 128),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2772,Z3763⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4994,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1419,Z5670,Z1419,Z1419⟩,⟨(R u43 Z2213 43),(R Z7430 u24 24),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2998 u90 90)⟩,⟨⟨(R u65 Z446 65),(R (R Z5345 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u15 Z1578 15),Z5765,(R u15 Z1578 15),(R u15 Z1578 15)⟩,⟨(R u45 Z2334 45),(R (R Z7842 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R (R u15 Z750 15) u47 47),(R (R (R (R Z5517 u23 23) u26 26) u87 87) u90 90),(R (R u15 Z750 15) u47 47),(R (R u15 Z750 15) u47 47)⟩,⟨Z1843,Z5865,Z1843,Z1843⟩,Z2659,Z3598⟩,⟨⟨Z1112,(R (R Z5598 u26 26) u90 90),Z1112,Z1112⟩,⟨Z2032,Z6910,Z2032,Z2032⟩,Z2790,Z3830⟩⟩,⟨⟨⟨(R Z189 u72 72),Z5012,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1457,Z5701,Z1457,Z1457⟩,⟨(R u107 Z2235 107),Z7593,(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3052⟩,⟨⟨(R u43 Z522 43),Z5382,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1624 u79 79) u87 87),Z5788,(R (R Z1624 u79 79) u87 87),(R (R Z1624 u79 79) u87 87)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3263⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z5535 u23 23) u87 87),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1887,(R Z6302 u24 24),Z1887,Z1887⟩,Z2678,Z3641⟩,⟨⟨Z1140,(R (R Z5614 u26 26) u90 90),Z1140,Z1140⟩,⟨Z2057,(R Z6973 u24 24),Z2057,Z2057⟩,(R Z2839 u87 87),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4962,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1293,(R (R Z5634 u26 26) u90 90),Z1293,Z1293⟩,⟨Z2087,(R Z7109 u24 24),Z2087,Z2087⟩,(R Z2890 u128 128)⟩,⟨⟨(R Z272 u14 14),Z5039,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1510,Z5730,Z1510,Z1510⟩,⟨(R u107 Z2273 107),(R (R Z7722 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u80 Z608 80),(R (R Z5427 u23 23) u87 87),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1753 u33 33),Z5816,(R Z1753 u33 33),(R Z1753 u33 33)⟩,(R u113 Z2555 113),Z3420⟩,⟨⟨Z1022,(R (R Z5563 u23 23) u87 87),Z1022,Z1022⟩,⟨Z1964,(R (R Z6698 u64 64) u128 128),Z1964,Z1964⟩,Z2746,Z3710⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4981 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1397,(R (R Z5650 u26 26) u90 90),Z1397,Z1397⟩,⟨Z2176,Z7281,Z2176,Z2176⟩,(R Z2971 u26 26)⟩,⟨⟨(R u8 Z354 8),(R (R (R (R Z5327 u23 23) u26 26) u87 87) u90 90),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1549,Z5749,Z1549,Z1549⟩,⟨(R u109 Z2319 109),(R (R Z7786 u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3158⟩,⟨⟨(R u78 Z703 78),Z5480,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u43 Z1789 43),Z5842,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2616 113),Z3500⟩,⟨⟨(R (R Z1089 u81 81) u87 87),(R (R Z5586 u23 23) u87 87),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R Z1995 u110 110),(R (R Z6847 u64 64) u128 128),(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2776,Z3769⟩⟩,⟨⟨⟨Z141,Z4999,Z141,Z141⟩,⟨Z1430,Z5683,Z1430,Z1430⟩,⟨(R u43 Z2222 43),Z7457,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3007 43)⟩,⟨⟨Z474,(R (R Z5350 u26 26) u90 90),Z474,Z474⟩,⟨Z1585,Z5770,Z1585,Z1585⟩,(R u109 (R u107 Z2419 107) 109),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u80 (R (R Z828 u72 72) u79 79) 80),(R (R Z5521 u23 23) u87 87),(R u80 (R (R Z828 u72 72) u79 79) 80),(R u80 (R (R Z828 u72 72) u79 79) 80)⟩,⟨Z1856,Z5869,Z1856,Z1856⟩,Z2665,Z3613⟩,⟨⟨Z1122,(R (R Z5602 u26 26) u90 90),Z1122,Z1122⟩,⟨Z2043,Z6936,Z2043,Z2043⟩,(R Z2813 u23 23),Z3859⟩⟩,⟨⟨⟨Z194,Z5019,Z194,Z194⟩,⟨(R Z1461 u90 90),Z5708,(R Z1461 u90 90),(R Z1461 u90 90)⟩,⟨(R u107 Z2241 107),Z7608,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u107 Z542 107),Z5394,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5792,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,(R u113 Z2511 113),Z3323⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z5540 u23 23) u87 87),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u45 Z1892 45),(R (R Z6398 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2694 49),Z3651⟩,⟨⟨Z1145,(R (R Z5618 u26 26) u90 90),Z1145,Z1145⟩,⟨Z2061,Z6984,Z2061,Z2061⟩,(R (R Z2864 u24 24) u64 64),Z3884⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R Z4968 u23 23) u87 87),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1305 u81 81) u90 90),(R (R Z5638 u26 26) u90 90),(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,⟨(R Z2098 u72 72),(R (R Z7136 u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u78 Z290 78),Z5044,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1516,Z5735,Z1516,Z1516⟩,⟨(R u107 Z2277 107),(R (R Z7747 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u45 Z3119 45)⟩,⟨⟨Z618,(R (R Z5434 u26 26) u90 90),Z618,Z618⟩,⟨Z1769,Z5828,Z1769,Z1769⟩,Z2574,Z3436⟩,⟨⟨Z1032,(R (R Z5569 u23 23) u87 87),Z1032,Z1032⟩,⟨Z1968,(R (R Z6730 u64 64) u128 128),Z1968,Z1968⟩,Z2751,Z3733⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4985 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1407,Z5657,Z1407,Z1407⟩,⟨Z2197,(R (R Z7410 u64 64) u128 128),Z2197,Z2197⟩,Z2983⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z5333 u23 23) u87 87),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u78 Z1559 78),Z5754,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 Z2324 109),(R (R Z7807 u64 64) u128 128),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z714 78),(R (R (R (R Z5509 u23 23) u26 26) u87 87) u90 90),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u107 Z1815 107),Z5851,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2633,Z3525⟩,⟨⟨(R (R Z1094 u81 81) u87 87),(R (R Z5590 u26 26) u90 90),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R Z2017 u47 47),(R (R Z6873 u64 64) u128 128),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2780,Z3795⟩⟩,⟨⟨⟨(R u8 Z158 8),Z5003,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R Z1435 u26 26),Z5689,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u107 Z2226 107),(R (R Z7478 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u78 Z492 78),Z5358,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1599,Z5775,Z1599,Z1599⟩,(R (R Z2457 u16 16) u47 47),(R Z3237 u47 47)⟩,⟨⟨Z922,(R (R Z5526 u23 23) u87 87),Z922,Z922⟩,⟨Z1863,Z6044,Z1863,Z1863⟩,Z2669,Z3617⟩,⟨⟨Z1131,(R (R Z5606 u26 26) u90 90),Z1131,Z1131⟩,⟨Z2048,Z6942,Z2048,Z2048⟩,Z2819,Z3863⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5023,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1465 u90 90),Z5714,(R Z1465 u90 90),(R Z1465 u90 90)⟩,⟨(R u43 Z2245 43),(R (R (R Z7651 u24 24) u64 64) u128 128),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u107 Z558 107),Z5401,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1652,Z5799,Z1652,Z1652⟩,Z2522,Z3339⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z5544 u23 23) u87 87),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u109 Z1924 109),(R Z6478 u24 24),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u113 Z2713 113),Z3656⟩,⟨⟨Z1240,(R (R Z5622 u26 26) u90 90),Z1240,Z1240⟩,⟨(R u8 Z2065 8),Z7005,(R u8 Z2065 8),(R u8 Z2065 8)⟩,Z2869,(R (R Z4939 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4946,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5627 u26 26) u90 90),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2076,(R (R Z7015 u64 64) u128 128),Z2076,Z2076⟩,Z2878⟩,⟨⟨(R u65 Z232 65),Z5031,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1493,Z5722,Z1493,Z1493⟩,⟨(R u43 Z2250 43),(R (R (R Z7672 u24 24) u64 64) u128 128),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z587 u16 16),Z5416,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u80 Z1665 80),Z5805,(R u80 Z1665 80),(R u80 Z1665 80)⟩,(R u49 Z2532 49),Z3395⟩,⟨⟨Z997,(R (R Z5549 u23 23) u87 87),Z997,Z997⟩,⟨Z1943,(R (R Z6649 u64 64) u128 128),Z1943,Z1943⟩,(R u113 Z2725 113),Z3680⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4973 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1385,(R (R Z5643 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7162 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2942⟩,⟨⟨(R u15 (R u8 Z302 8) 15),Z5051,(R u15 (R u8 Z302 8) 15),(R u15 (R u8 Z302 8) 15)⟩,⟨Z1528,Z5741,Z1528,Z1528⟩,⟨(R u45 Z2306 45),(R (R Z7762 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z5440 u26 26) u90 90),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1775,Z5834,Z1775,Z1775⟩,(R u113 Z2602 113),Z3463⟩,⟨⟨Z1039,(R (R Z5574 u23 23) u87 87),Z1039,Z1039⟩,⟨Z1979,(R (R Z6763 u64 64) u128 128),Z1979,Z1979⟩,Z2768,Z3760⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4990 u26 26) u90 90),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1412,Z5666,Z1412,Z1412⟩,⟨(R Z2206 u110 110),Z7419,(R Z2206 u110 110),(R Z2206 u110 110)⟩,(R Z2995 u90 90)⟩,⟨⟨(R u1 Z411 1),(R (R Z5342 u26 26) u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1572,Z5760,Z1572,Z1572⟩,⟨(R u45 Z2330 45),(R (R Z7829 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3202⟩,⟨⟨(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R (R Z5514 u23 23) u26 26) u87 87) u90 90),(R (R (R u15 Z747 15) u16 16) u47 47),(R (R (R u15 Z747 15) u16 16) u47 47)⟩,⟨(R Z1833 u97 97),Z5861,(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2650,Z3583⟩,⟨⟨Z1103,(R (R Z5595 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2025,Z6902,Z2025,Z2025⟩,Z2786,Z3826⟩⟩,⟨⟨⟨Z183,Z5009,Z183,Z183⟩,⟨Z1448,Z5696,Z1448,Z1448⟩,⟨(R u107 Z2232 107),(R Z7569 u24 24),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z509 u90 90),Z5372,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1621 u79 79),Z5784,(R Z1621 u79 79),(R Z1621 u79 79)⟩,(R (R Z2482 u110 110) u128 128),(R Z3260 u128 128)⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R (R Z5532 u23 23) u87 87),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨Z1884,(R (R Z6098 u64 64) u128 128),Z1884,Z1884⟩,Z2674,Z3633⟩,⟨⟨Z1136,(R (R Z5611 u26 26) u90 90),Z1136,Z1136⟩,⟨(R u8 Z2053 8),Z6963,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R Z2836 u87 87),Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4952 u23 23) u87 87),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z1278 u17 17) u26 26),(R (R Z5631 u26 26) u90 90),(R (R Z1278 u17 17) u26 26),(R (R Z1278 u17 17) u26 26)⟩,⟨Z2081,(R (R Z7030 u64 64) u128 128),Z2081,Z2081⟩,(R Z2887 u128 128)⟩,⟨⟨(R u8 Z251 8),Z5035,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1505,Z5726,Z1505,Z1505⟩,⟨(R u107 Z2270 107),(R (R (R Z7686 u24 24) u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u80 Z602 80),(R (R Z5422 u23 23) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1742,Z5812,Z1742,Z1742⟩,(R u113 Z2552 113),Z3415⟩,⟨⟨Z1016,(R (R Z5557 u23 23) u87 87),Z1016,Z1016⟩,⟨Z1956,(R (R Z6672 u64 64) u128 128),Z1956,Z1956⟩,Z2736,Z3688⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4978 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1393,(R (R Z5647 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7226 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2957⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z5055,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R (R Z1544 u14 14) u26 26),Z5746,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2310 45),(R (R Z7775 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z5447,(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R Z1781 u97 97),Z5839,(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u113 Z2612 113),Z3491⟩,⟨⟨(R (R Z1065 u17 17) u23 23),(R (R Z5583 u23 23) u87 87),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨(R Z1991 u110 110),(R Z6820 u24 24),(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2773,Z3764⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4995,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1420,Z5671,Z1420,Z1420⟩,⟨(R u43 Z2214 43),(R (R (R Z7433 u24 24) u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z2999⟩,⟨⟨Z455,(R (R Z5347 u26 26) u90 90),Z455,Z455⟩,⟨Z1579,Z5766,Z1579,Z1579⟩,⟨(R u45 Z2335 45),(R (R Z7845 u64 64) u128 128),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u80 (R u78 Z815 78) 80),(R (R (R (R Z5518 u23 23) u26 26) u87 87) u90 90),(R u80 (R u78 Z815 78) 80),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1847,Z5866,Z1847,Z1847⟩,Z2661,Z3601⟩,⟨⟨Z1113,(R (R Z5599 u26 26) u90 90),Z1113,Z1113⟩,⟨Z2035,Z6915,Z2035,Z2035⟩,Z2792,Z3848⟩⟩,⟨⟨⟨(R Z190 u72 72),Z5013,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1458,Z5703,Z1458,Z1458⟩,⟨(R u107 Z2238 107),(R (R Z7596 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3061⟩,⟨⟨(R u43 (R u15 Z525 15) 43),Z5384,(R u43 (R u15 Z525 15) 43),(R u43 (R u15 Z525 15) 43)⟩,⟨Z1625,Z5789,Z1625,Z1625⟩,(R u113 Z2506 113),Z3317⟩,⟨⟨Z970,(R (R Z5536 u23 23) u87 87),Z970,Z970⟩,⟨Z1888,(R Z6304 u24 24),Z1888,Z1888⟩,Z2679,Z3642⟩,⟨⟨Z1142,(R (R Z5615 u26 26) u90 90),Z1142,Z1142⟩,⟨(R u8 Z2058 8),(R Z6978 u24 24),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2840,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4965,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1301 u81 81) u90 90),(R (R Z5635 u26 26) u90 90),(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,⟨Z2089,(R Z7110 u24 24),Z2089,Z2089⟩,(R Z2891 u128 128)⟩,⟨⟨(R u78 Z281 78),Z5040,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1513,Z5731,Z1513,Z1513⟩,⟨(R u107 Z2274 107),Z7728,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u80 Z609 80),(R (R Z5430 u23 23) u87 87),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨(R Z1754 u33 33),Z5819,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2556 113),Z3432⟩,⟨⟨Z1027,(R (R Z5564 u23 23) u87 87),Z1027,Z1027⟩,⟨Z1965,(R (R Z6706 u64 64) u128 128),Z1965,Z1965⟩,Z2748,Z3712⟩⟩,⟨⟨⟨Z87,(R (R Z4982 u26 26) u90 90),Z87,Z87⟩,⟨Z1398,(R (R Z5651 u26 26) u90 90),Z1398,Z1398⟩,⟨Z2177,(R (R Z7282 u64 64) u128 128),Z2177,Z2177⟩,Z2973⟩,⟨⟨(R u8 Z357 8),(R (R Z5328 u23 23) u87 87),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u78 Z1553 78),Z5750,(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u109 Z2320 109),(R (R Z7790 u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3176⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z5488,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u43 Z1801 43),Z5844,(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2617 113),Z3506⟩,⟨⟨(R (R Z1090 u81 81) u87 87),(R (R Z5587 u26 26) u90 90),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1996,(R (R Z6855 u64 64) u128 128),Z1996,Z1996⟩,Z2777,Z3773⟩⟩,⟨⟨⟨(R u8 Z146 8),Z5000,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1431,Z5685,Z1431,Z1431⟩,⟨(R u43 Z2223 43),(R (R Z7460 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3009 43)⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R Z5351 u26 26) u90 90),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u15 Z1588 15),Z5771,(R u15 Z1588 15),(R u15 Z1588 15)⟩,(R u109 (R u107 Z2420 107) 109),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z883,(R (R Z5522 u23 23) u87 87),Z883,Z883⟩,⟨Z1858,Z5871,Z1858,Z1858⟩,Z2666,Z3614⟩,⟨⟨Z1123,(R (R Z5603 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2044,Z6937,Z2044,Z2044⟩,Z2815,Z3860⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5020,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1462 u90 90),Z5710,(R Z1462 u90 90),(R Z1462 u90 90)⟩,⟨Z2242,(R (R Z7622 u64 64) u128 128),Z2242,Z2242⟩,(R Z3075 u64 64)⟩,⟨⟨(R u107 Z547 107),Z5396,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5794,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,(R u113 Z2512 113),Z3325⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z5541 u23 23) u87 87),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u45 Z1898 45),(R (R Z6446 u64 64) u128 128),(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R u49 Z2700 49),Z3652⟩,⟨⟨Z1146,(R (R Z5619 u26 26) u90 90),Z1146,Z1146⟩,⟨(R u8 Z2062 8),Z6993,(R u8 Z2062 8),(R u8 Z2062 8)⟩,(R (R Z2865 u24 24) u64 64),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4969 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,(R (R Z5639 u26 26) u90 90),Z1360,Z1360⟩,⟨(R Z2099 u72 72),Z7139,(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 Z291 78),Z5046,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1517,Z5736,Z1517,Z1517⟩,⟨(R u107 Z2278 107),Z7748,(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u45 (R u15 Z631 15) 45),(R (R Z5435 u26 26) u90 90),(R u45 (R u15 Z631 15) 45),(R u45 (R u15 Z631 15) 45)⟩,⟨Z1770,Z5829,Z1770,Z1770⟩,(R u49 Z2576 49),Z3437⟩,⟨⟨Z1033,(R (R Z5570 u23 23) u87 87),Z1033,Z1033⟩,⟨Z1969,Z6733,Z1969,Z1969⟩,Z2754,Z3735⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4986 u26 26) u90 90),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1408,Z5658,Z1408,Z1408⟩,⟨Z2201,(R Z7411 u24 24),Z2201,Z2201⟩,Z2984⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u24 24),(R (R Z5338 u23 23) u87 87),(R (R (R u8 Z377 8) u16 16) u24 24),(R (R (R u8 Z377 8) u16 16) u24 24)⟩,⟨Z1560,Z5755,Z1560,Z1560⟩,⟨(R u109 Z2325 109),(R (R Z7811 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R (R (R (R Z5510 u23 23) u26 26) u87 87) u90 90),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u107 Z1819 107),Z5852,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2639,Z3553⟩,⟨⟨Z1095,(R (R Z5591 u26 26) u90 90),Z1095,Z1095⟩,⟨(R Z2018 u47 47),(R (R Z6877 u64 64) u128 128),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2781,Z3800⟩⟩,⟨⟨⟨(R u8 Z159 8),Z5004,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1444,Z5690,Z1444,Z1444⟩,⟨(R u107 Z2227 107),(R (R Z7485 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u78 Z496 78),Z5360,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1602,Z5776,Z1602,Z1602⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3250⟩,⟨⟨Z925,(R (R Z5527 u23 23) u87 87),Z925,Z925⟩,⟨Z1864,(R Z6054 u24 24),Z1864,Z1864⟩,Z2670,Z3618⟩,⟨⟨Z1132,(R (R Z5607 u26 26) u90 90),Z1132,Z1132⟩,⟨Z2049,(R (R Z6945 u64 64) u128 128),Z2049,Z2049⟩,Z2821,Z3864⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5026,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1466,Z5715,Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R Z7656 u24 24),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3080⟩,⟨⟨(R Z559 u79 79),Z5409,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨(R u80 Z1654 80),Z5800,(R u80 Z1654 80),(R u80 Z1654 80)⟩,(R u49 Z2524 49),Z3375⟩,⟨⟨Z989,(R (R Z5545 u23 23) u87 87),Z989,Z989⟩,⟨(R u109 Z1925 109),(R (R (R Z6490 u24 24) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2714 113),Z3660⟩,⟨⟨Z1242,(R (R Z5623 u26 26) u90 90),Z1242,Z1242⟩,⟨Z2066,(R (R Z7008 u64 64) u128 128),Z2066,Z2066⟩,Z2870,Z4940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25347 ok25347)

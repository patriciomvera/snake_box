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
private def s15749 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 7527136360068471586846) (lf 90119) (lf 90119)) (node (lf 1044936279962468488) (lf 1062953972912341004) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 1062970472097464516) (lf 3211559)) (node (node (lf 2885787659) (lf 864791192066850870) (lf 2885787659) (lf 2885787659)) (node (lf 131403384971407) (lf 1098979475154468900) (lf 131403384971407) (lf 131403384971407)) (lf 5973385241) (lf 3482023)) (node (node (lf 10268876933) (lf 1004393987374891044) (lf 10268876933) (lf 10268876933)) (node (lf 66524816023607) (lf 1098981675117281330) (lf 66524816023607) (lf 66524816023607)) (lf 7315726437) (lf 123156242088032)) (node (node (lf 6510092305) (lf 7674692286165279014920) (lf 6510092305) (lf 6510092305)) (lf 4362592305) (lf 15973810384) (lf 8264852997332330070040))) (node (node (node (lf 1089541) (lf 7084369471799921393704) (lf 1089541) (lf 1089541)) (node (lf 8633913991695749628042) (lf 8560136005003482988558) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 53331750395921) (lf 3522869)) (node (node (lf 87420906365067) (lf 918836587021303866) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132681310224) (lf 1044926379994775590) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 2056413) (lf 878304191582781456)) (node (node (lf 1253401) (lf 16376389680) (lf 1253401) (lf 1253401)) (lf 1531963) (lf 7047274535) (lf 711647914015047696)) (node (node (lf 8412490009117514285188) (lf 738671705165299724) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926681115943859833552900) (lf 8523800631) (lf 7084369463003828371480))) (node (node (node (lf 11208302727) (lf 92367433433128) (lf 11208302727) (lf 11208302727)) (node (lf 59927477755949) (lf 1098982772615659540) (lf 59927477755949) (lf 59927477755949)) (lf 1990867) (lf 3424585)) (node (node (lf 7600842271574514024582) (lf 1008911878103760960) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4094107685) (lf 8707664936990316838954) (lf 4094107685) (lf 4094107685)) (lf 1810637) (lf 1008898686447255592)) (node (node (lf 972878684850651272) (lf 1062924286097981448) (lf 972878684850651272) (lf 972878684850651272)) (lf 1548349) (lf 1925227) (lf 8264961079325340647440)) (node (node (lf 8486322024707295297670) (lf 765703198936973324) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 57729796874309) (lf 115457101795695841518534718) (lf 8265006119719660945432))) (node (node (node (lf 84122371432581) (lf 900814491527741484) (lf 84122371432581) (lf 84122371432581)) (node (lf 26941189349415) (lf 8707628904894762926116) (lf 26941189349415) (lf 26941189349415)) (lf 103367511432038938879508502) (lf 3359063)) (node (node (lf 44533509398537) (lf 1008922872817385556) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015777091751) (lf 1044936275599491120) (lf 105015777091751) (lf 105015777091751)) (lf 106994141370981130044981282) (lf 954870336271843392)) (node (node (lf 14765490324) (lf 765686706665242632) (lf 14765490324) (lf 14765490324)) (lf 34638307647519) (lf 15906676941) (lf 900799098364952592)) (node (node (lf 57727112224777) (lf 104457765781516) (lf 57727112224777) (lf 57727112224777)) (lf 8634004080183119200394) (lf 3293443) (lf 83571340410904)))) (node (node (node (node (lf 1138821) (lf 900806794946347038) (lf 1138821) (lf 1138821)) (node (lf 58827026571307) (lf 1071986461069115404) (lf 58827026571307) (lf 58827026571307)) (lf 100949364644900102929432590) (lf 3326247)) (node (node (lf 11476787339) (lf 918834387998048310) (lf 11476787339) (lf 11476787339)) (node (lf 131404458745999) (lf 8707709969688055742500) (lf 131404458745999) (lf 131404458745999)) (lf 8120901657) (lf 3449251)) (node (node (lf 954846693886673028) (lf 1004403882979688484) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8120639529) (lf 7010609525898806263864) (lf 8120639529) (lf 8120639529)) (lf 6778560549) (lf 6198790635077291409424)) (node (node (lf 417827) (lf 7674701293364533772296) (lf 417827) (lf 417827)) (lf 106115691421881) (lf 16846332147) (lf 7084306412609045069848))) (node (node (node (lf 4630618117) (lf 837761897721184296) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1098968478964285460) (lf 26941055131661) (lf 26941055131661)) (lf 14027448465) (lf 3359035)) (node (node (lf 96216999387271) (lf 1008908579568877626) (lf 96216999387271) (lf 96216999387271)) (node (lf 92487031319406406267060242) (lf 7231970444888118886438) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (lf 1663131) (lf 878304192119652376)) (node (node (lf 3825410057) (lf 1062972119954849848) (lf 3825410057) (lf 3825410057)) (lf 105016045559987) (lf 15638257863) (lf 7600815242275805528080)) (node (node (lf 88859811120685952419553314) (lf 134150350864396) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 125907840311429) (lf 8121147497) (lf 819738703521300504))) (node (node (node (lf 11208417415) (lf 7822203208151649861676) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 6272640672762163413028) (lf 59926403915789) (lf 59926403915789)) (lf 102762089264516544363790356) (lf 3457357)) (node (node (lf 26939175854093) (lf 954873080621727816) (lf 26939175854093) (lf 26939175854093)) (node (lf 1387141674337452068) (lf 7674692304856976687146) (lf 1387141674337452068) (lf 1387141674337452068)) (lf 1843423) (lf 1008913530458210348)) (node (node (lf 1269899) (lf 7674512142180183867400) (lf 1269899) (lf 1269899)) (lf 499757) (lf 7449960491) (lf 7822257235954015617040)) (node (node (lf 22542605918217) (lf 93461709930508) (lf 22542605918217) (lf 22542605918217)) (lf 99135754527527676485877828) (lf 8523817057) (lf 8265042148516679974936))) (node (node (node (lf 110511187370117) (lf 927836089292013612) (lf 110511187370117) (lf 110511187370117)) (node (lf 34637904994343) (lf 846766893926055972) (lf 34637904994343) (lf 34637904994343)) (lf 2023641) (lf 3318163)) (node (node (lf 13959831694) (lf 950362884595482632) (lf 13959831694) (lf 13959831694)) (node (lf 135802505322663) (lf 936852081955274800) (lf 135802505322663) (lf 135802505322663)) (lf 1876163) (lf 107215269593152)) (node (node (lf 999903581552459926) (lf 828737101985349640) (lf 999903581552459926) (lf 999903581552459926)) (lf 106115691405487) (lf 69826438094895) (lf 927820696129224720)) (node (node (lf 101716168335525) (lf 130849266073612) (lf 101716168335525) (lf 101716168335525)) (lf 59928551661581) (lf 3178761) (lf 6715389548831227346974)))) (node (node (node (node (lf 1138823) (lf 927828393113272350) (lf 1138823) (lf 1138823)) (node (lf 90068884532266470469812234) (lf 8707601871202370748430) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 8781650092566125297862) (lf 3326251)) (node (node (lf 909820593553129611) (lf 954863185017077814) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1071961176664227982) (lf 1098992669294198820) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 15101272265) (lf 3375485)) (node (node (lf 10268893331) (lf 134155385208868) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719529) (lf 1099008063799394360) (lf 106115288719529) (lf 106115288719529)) (lf 16443613413) (lf 7600743184681767469072)) (node (node (lf 1466531) (lf 8707800026287440527368) (lf 1466531) (lf 1466531)) (lf 12953551032) (lf 16443654372) (lf 8264898033328603856920))) (node (node (node (lf 13221568645) (lf 864783495888109608) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 801722100888240148) (lf 59926403964965) (lf 59926403964965)) (lf 15101206729) (lf 3522875)) (node (node (lf 96217938911371) (lf 900825487046672448) (lf 96217938911371) (lf 96217938911371)) (node (lf 1089971177395601554) (lf 801734195516145706) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6241820749) (lf 83570937323544)) (node (node (lf 101715094446217) (lf 1044951124644003900) (lf 101715094446217) (lf 101715094446217)) (lf 103916399583387) (lf 16577781927) (lf 756683910691487760)) (node (node (lf 127005338443943) (lf 801730896981164044) (lf 127005338443943) (lf 127005338443943)) (lf 8412670172895966150788) (lf 1007675) (lf 7822257240352062128152))) (node (node (node (lf 40133852274697) (lf 819749698234925100) (lf 40133852274697) (lf 40133852274697)) (node (lf 130304812884139) (lf 8560036937906308562980) (lf 130304812884139) (lf 130304812884139)) (lf 134705007206549) (lf 3440975)) (node (node (lf 3288473615) (lf 954875279242330188) (lf 3288473615) (lf 3288473615)) (node (lf 34638307680295) (lf 8707718980185845383210) (lf 34638307680295) (lf 34638307680295)) (lf 794705) (lf 100066497855542)) (node (node (lf 12550660251) (lf 738665108900970504) (lf 12550660251) (lf 12550660251)) (lf 12953559213) (lf 16040943819) (lf 7379562399781945344016)) (node (node (lf 57727649128487) (lf 855777391849848844) (lf 57727649128487) (lf 57727649128487)) (lf 8560226109437932765320) (lf 991297) (lf 918817894920978456))) (node (node (node (lf 6198790635083801870468) (lf 1008900882584829996) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 25841409253391) (lf 1062939679261065252) (lf 25841409253391) (lf 25841409253391)) (lf 1826967) (lf 3342691)) (node (node (lf 12013723795) (lf 122606552645644) (lf 12013723795) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 134153035546672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1892547) (lf 109962102554696)) (node (node (lf 4362330137) (lf 1062924286098276360) (lf 4362330137) (lf 4362330137)) (lf 106115691307167) (lf 1076488969238724782) (lf 1008885489422041104)) (node (node (lf 128105521160359) (lf 134152364376076) (lf 128105521160359) (lf 128105521160359)) (lf 100344827939109294114897932) (lf 3244301) (lf 7527091324072197799966)))) (node (node (node (node (lf 1204363) (lf 1008893186406088734) (lf 1204363) (lf 1204363)) (node (lf 6862972516324592599178) (lf 846754799298150414) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 44535523155985) (lf 3195187)) (node (node (lf 81000834017446539126980612) (lf 8265042167208377647162) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416622097) (lf 6936741474914936373286) (lf 35737416622097) (lf 35737416622097)) (lf 104576584825608356753915930) (lf 3539325)) (node (node (lf 10671546515) (lf 134154579951658) (lf 10671546515) (lf 10671546515)) (node (lf 864792845495894168) (lf 1099008064067829820) (lf 864792845495894168) (lf 864792845495894168)) (lf 16443547813) (lf 684626316653428752)) (node (node (lf 125905692598437) (lf 1099008060578168840) (lf 125905692598437) (lf 125905692598437)) (lf 1663171) (lf 16443539668) (lf 7084324427007554584600))) (node (node (node (lf 2617319431) (lf 927833890268758056) (lf 2617319431) (lf 2617319431)) (node (lf 33538393350181) (lf 1098976175545794580) (lf 33538393350181) (lf 33538393350181)) (lf 8265082710607389065360) (lf 3195205)) (node (node (lf 7600770206283894702214) (lf 927847084810944576) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3825623061) (lf 882798990016774186) (lf 3825623061) (lf 3825623061)) (lf 15101305037) (lf 89620801847326)) (node (node (lf 828746454143238280) (lf 74770012012552) (lf 828746454143238280) (lf 828746454143238280)) (lf 102816351084699) (lf 13282196222757368004648) (lf 774698308798349328)) (node (node (lf 6715398561535624495238) (lf 936838887815544844) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8486430125394151096454) (lf 138004951548090) (lf 7379562404179991855128))) (node (node (node (lf 84122371432583) (lf 7600923344060025405484) (lf 84122371432583) (lf 84122371432583)) (node (lf 129753983303844) (lf 6789167521225479897124) (lf 129753983303844) (lf 129753983303844)) (lf 9003002018649834406036) (lf 3424597)) (node (node (lf 44531361882121) (lf 112158642733132) (lf 44531361882121) (lf 44531361882121)) (node (lf 105015777091763) (lf 828760191729549360) (lf 105015777091763) (lf 105015777091763)) (lf 123709958095056) (lf 102265521111098)) (node (node (lf 14765211796) (lf 747672308155727880) (lf 14765211796) (lf 14765211796)) (lf 34638576148511) (lf 1941613) (lf 864770301345923088)) (node (node (lf 31339370061861) (lf 134151827439628) (lf 31339370061861) (lf 31339370061861)) (lf 5302231115) (lf 3195139) (lf 954846691940007960))) (node (node (node (lf 7379454317793767399558) (lf 1008901982096457774) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 96218744414351) (lf 8707664933691781955620) (lf 96218744414351) (lf 96218744414351)) (lf 1777753) (lf 3342697)) (node (node (lf 5704458261) (lf 122607894986764) (lf 5704458261) (lf 5704458261)) (node (lf 4362543159) (lf 134155988697136) (lf 4362543159) (lf 4362543159)) (lf 1925283) (lf 113262784921678)) (node (node (lf 6510092319) (lf 7674674271766769500168) (lf 6510092319) (lf 6510092319)) (lf 860289795624386718) (lf 15906709713) (lf 6715326495137909162008)) (node (node (lf 128105521160329) (lf 1044938474622779404) (lf 128105521160329) (lf 128105521160329)) (lf 130306960629957) (lf 3522841) (lf 8264979101420431556638))))) (node (node (node (node (node (lf 548871) (lf 7600923336363444011038) (lf 548871) (lf 548871)) (node (lf 1044936279962452104) (lf 1062957271447273484) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 1062970472298815684) (lf 3227943)) (node (node (lf 2885804043) (lf 900819989085880374) (lf 2885804043) (lf 2885804043)) (node (lf 105015105872015) (lf 7231970443788607258660) (lf 105015105872015) (lf 105015105872015)) (lf 8120967257) (lf 3252619)) (node (node (lf 14295441557) (lf 1004396186398179364) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136281) (lf 1098982774628925490) (lf 66524279136281) (lf 66524279136281)) (lf 7047258181) (lf 123158389571680)) (node (node (lf 303139) (lf 8560136001704948105224) (lf 303139) (lf 303139)) (lf 35738222010417) (lf 15839592656) (lf 711652312061558808))) (node (node (node (lf 872488965) (lf 8264961092519480180776) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 1098981672701362190) (lf 1417261) (lf 1417261)) (lf 114912858317001) (lf 3408183)) (node (node (lf 96216999387275) (lf 954865383637680186) (lf 96216999387275) (lf 96216999387275)) (node (lf 11215908654132547092496) (lf 1062940778772693030) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 1810587) (lf 878307490117713936)) (node (node (lf 1677893641) (lf 1062972119552196658) (lf 1677893641) (lf 1677893641)) (lf 33539064487979) (lf 7449927719) (lf 711647914417700880)) (node (node (lf 1026913085091496068) (lf 765693303332175884) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 117111747322053) (lf 7986798647) (lf 7527091320773662916632))) (node (node (node (lf 13355786375) (lf 7379481350381815316524) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416781) (lf 7674728321559367811092) (lf 59926672416781) (lf 59926672416781)) (lf 1728659) (lf 3457353)) (node (node (lf 1187857) (lf 105561572966464) (lf 1187857) (lf 1187857)) (node (lf 4094107669) (lf 1098976177022189610) (lf 4094107669) (lf 4094107669)) (lf 778319) (lf 1008913530189774888)) (node (node (lf 3959676955) (lf 639585917098639368) (lf 3959676955) (lf 3959676955)) (lf 4094124077) (lf 7449976939) (lf 819734305072136208)) (node (node (lf 1384489) (lf 91262686642188) (lf 1384489) (lf 1384489)) (lf 44535120437257) (lf 1040505) (lf 864774699392434200))) (node (node (node (lf 92918464454789) (lf 900814491930394668) (lf 92918464454789) (lf 92918464454789)) (node (lf 34637904994347) (lf 1098971778572959780) (lf 34637904994347) (lf 34637904994347)) (lf 1777875) (lf 3473751)) (node (node (lf 114908697059465) (lf 1008922873220038740) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802505339063) (lf 1062950674377408560) (lf 135802505339063) (lf 135802505339063)) (lf 1892581) (lf 1008911880586788928)) (node (node (lf 4228112399) (lf 6936741458422261956616) (lf 4228112399) (lf 4228112399)) (lf 69823216672815) (lf 15906676909) (lf 900799098767605776)) (node (node (lf 31339370061833) (lf 107756703318028) (lf 31339370061833) (lf 31339370061833)) (lf 1679437) (lf 3318163) (lf 7379454321087469649950)))) (node (node (node (node (lf 1204357) (lf 900806795349000222) (lf 1204357) (lf 1204357)) (node (lf 90067113590792198824411146) (lf 134156257165324) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 131405666967695) (lf 3162411)) (node (node (lf 13624270987) (lf 927841586850152502) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664260774) (lf 1098981674177757220) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 15101272277) (lf 3539321)) (node (node (lf 2080579607) (lf 1062965521542905892) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 8560136028093227171896) (lf 8120639513) (lf 8120639513)) (lf 15906709733) (lf 7084234350616960499728)) (node (node (lf 1351843) (lf 7674728314962298044424) (lf 1351843) (lf 1351843)) (lf 106115624304824) (lf 16443662515) (lf 7527028270378879615000))) (node (node (node (lf 4630814725) (lf 837761898123837480) (lf 4630814725) (lf 4630814725)) (node (lf 59926672416811) (lf 765693303735009300) (lf 59926672416811) (lf 59926672416811)) (lf 14027432137) (lf 3391803)) (node (node (lf 113809185431687) (lf 102263038083130) (lf 113809185431687) (lf 113809185431687)) (node (lf 133602945163411) (lf 7674692302657953431590) (lf 133602945163411) (lf 133602945163411)) (lf 2056347) (lf 878307490654584856)) (node (node (lf 84628054252196339615170568) (lf 134154580066360) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 105016045559979) (lf 15638257831) (lf 7822176171160722800656)) (node (node (lf 88859811084653856798556166) (lf 747687700647411724) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 7822338331541218279556) (lf 8121032761) (lf 7379535382582227583000))) (node (node (node (lf 13356032135) (lf 8264925065921484406828) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723149) (lf 747687701318516772) (lf 59927477723149) (lf 59927477723149)) (lf 12544200349672429731860) (lf 3490125)) (node (node (lf 44531361898509) (lf 1008916275747618888) (lf 44531361898509) (lf 44531361898509)) (node (lf 1387141674337452052) (lf 8560136020396645777450) (lf 1387141674337452052) (lf 1387141674337452052)) (lf 1827023) (lf 107213927415852)) (node (node (lf 1532059) (lf 8707529810309797806088) (lf 1532059) (lf 1532059)) (lf 106115557187757) (lf 16040960235) (lf 8264979093723850162192)) (node (node (lf 57727112241189) (lf 801734195516096524) (lf 57727112241189) (lf 57727112241189)) (lf 99135164195684672269221896) (lf 8523817025) (lf 900803496411463704))) (node (node (node (lf 92919001391241) (lf 927836089694666796) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941189316623) (lf 855774093315014692) (lf 26941189316623) (lf 26941189316623)) (lf 1777815) (lf 3514795)) (node (node (lf 13959831688) (lf 950373879711924232) (lf 13959831688) (lf 13959831688)) (node (lf 7010591510958326464662) (lf 1044938474622779440) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1876131) (lf 107215269642304)) (node (node (lf 999903581552459918) (lf 846751500763267080) (lf 999903581552459918) (lf 999903581552459918)) (lf 106115691405471) (lf 16040943791) (lf 927820696531877904)) (node (node (lf 92919941079177) (lf 16374956044) (lf 92919941079177) (lf 92919941079177)) (lf 100344827939109294114947140) (lf 3293449) (lf 774706005379743774)))) (node (node (node (node (lf 1204359) (lf 954849990474891294) (lf 1204359) (lf 1204359)) (node (lf 102816082665643) (lf 1098968478561632270) (lf 102816082665643) (lf 102816082665643)) (lf 8191291231262545068174) (lf 3178801)) (node (node (lf 42332338626571) (lf 1008906380142968886) (lf 42332338626571) (lf 42332338626571)) (node (lf 26941189365801) (lf 1099005863433928740) (lf 26941189365801) (lf 26941189365801)) (lf 15101272217) (lf 3416479)) (node (node (lf 10671562903) (lf 122606686961702) (lf 10671562903) (lf 10671562903)) (node (lf 106115288719513) (lf 7674728343549600366652) (lf 106115288719513) (lf 106115288719513)) (lf 15906676933) (lf 7822104113566684741648)) (node (node (lf 3020234789) (lf 8781587002582412951560) (lf 3020234789) (lf 3020234789)) (lf 565315) (lf 16443654356) (lf 756688308335345688))) (node (node (node (lf 11074183301) (lf 7527172394363048755240) (lf 11074183301) (lf 11074183301)) (node (lf 33538124898317) (lf 828743699055116308) (lf 33538124898317) (lf 33538124898317)) (lf 123709085524113) (lf 3350935)) (node (node (lf 96217938911367) (lf 918839885153534016) (lf 96217938911367) (lf 96217938911367)) (node (lf 1089973376418857106) (lf 828755793683021866) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 761941) (lf 107212585238552)) (node (node (lf 119307280490633) (lf 1062965523153518652) (lf 119307280490633) (lf 119307280490633)) (lf 105015911276715) (lf 15503777959) (lf 6420241635954756255760)) (node (node (lf 100616656707719) (lf 828752495148040204) (lf 100616656707719) (lf 100616656707719)) (lf 5302198343) (lf 8523833403) (lf 8264979098121896673304))) (node (node (node (lf 40134926016521) (lf 837764096744439852) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884133) (lf 8707610890496253411364) (lf 130304812884133) (lf 130304812884133)) (lf 134704470204565) (lf 3457359)) (node (node (lf 44533509398543) (lf 954875279644983372) (lf 44533509398543) (lf 44533509398543)) (node (lf 93694038668630720082395158) (lf 8707746001783609655338) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 1013431976714764496) (lf 107214598504502)) (node (node (lf 12684845205) (lf 7674584199774221926408) (lf 12684845205) (lf 12684845205)) (lf 105565801365676) (lf 16040943787) (lf 7527136352371890192400)) (node (node (lf 31338833174537) (lf 882798990016725004) (lf 31338833174537) (lf 31338833174537)) (lf 8560262138234951729288) (lf 794689) (lf 918817895323631640))) (node (node (node (lf 7379382255801213173892) (lf 1008900882987483180) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049810471) (lf 1071946878650023972) (lf 61026049810471) (lf 61026049810471)) (lf 1630359) (lf 3211625)) (node (node (lf 12013756563) (lf 122606955347980) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 1062953972912341040) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1892515) (lf 1008918479804039244)) (node (node (lf 6509813785) (lf 7674647250169005228040) (lf 6509813785) (lf 6509813785)) (lf 105015911309471) (lf 16040960233) (lf 1008885489824694288)) (node (node (lf 101716168319113) (lf 1062950674377408524) (lf 101716168319113) (lf 101716168319113)) (lf 130306155323595) (lf 3293453) (lf 8264961087021922041886)))) (node (node (node (node (lf 1597579) (lf 86869875294238) (lf 1597579) (lf 1597579)) (node (lf 8633913991695816810658) (lf 1062927584633159694) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 44535523123217) (lf 3277107)) (node (node (lf 9887797121270128132100) (lf 900822188109135930) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 26941055115281) (lf 8707628905994274553894) (lf 26941055115281) (lf 26941055115281)) (lf 1827037) (lf 3359103)) (node (node (lf 10671546503) (lf 122607492284464) (lf 10671546503) (lf 10671546503)) (node (lf 105565532897432) (lf 1098992671441682500) (lf 105565532897432) (lf 105565532897432)) (lf 15369543845) (lf 6198817656675055681552)) (node (node (lf 125905424130181) (lf 738668406630367244) (lf 125905424130181) (lf 125905424130181)) (lf 46734412161093) (lf 2023543) (lf 7379472332187444281368))) (node (node (node (lf 2617368583) (lf 954855488033030184) (lf 2617368583) (lf 2617368583)) (node (lf 26941055082509) (lf 8707691946493453205524) (lf 26941055082509) (lf 26941055082509)) (lf 696403) (lf 3227973)) (node (node (lf 7600842263877932630150) (lf 954868682172563520) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094058533) (lf 1044928579018031146) (lf 4094058533) (lf 4094058533)) (lf 1843421) (lf 107212987891742)) (node (node (lf 972861642219094152) (lf 828737101985054728) (lf 972861642219094152) (lf 972861642219094152)) (lf 138001260109995) (lf 13282128667113555558440) (lf 774698309201002512)) (node (node (lf 8486322024707362447522) (lf 1062939679260966924) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 57729259987013) (lf 892989) (lf 7527136356769936703512))) (node (node (node (lf 92918464454791) (lf 7822284272944942678060) (lf 92918464454791) (lf 92918464454791)) (node (lf 129754989961386) (lf 6936741473815424745508) (lf 129754989961386) (lf 129754989961386)) (lf 9003002017000365523092) (lf 3473749)) (node (node (lf 3288473613) (lf 954876379156611150) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957927) (lf 1062947375842476080) (lf 101717107957927) (lf 101717107957927)) (lf 123709958062288) (lf 107214866939962)) (node (node (lf 120958896783508) (lf 6936723444023752441864) (lf 120958896783508) (lf 120958896783508)) (lf 69823216705591) (lf 7315497005) (lf 864770301748576272)) (node (node (lf 26940786647049) (lf 97859890708492) (lf 26940786647049) (lf 26940786647049)) (lf 13893214411) (lf 3219847) (lf 954846692342661144))) (node (node (node (lf 7379454317793767399556) (lf 1008901982499110958) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131403384971431) (lf 1098976176619536420) (lf 131403384971431) (lf 131403384971431)) (lf 6510288981) (lf 3178861)) (node (node (lf 5704425477) (lf 116011093688332) (lf 5704425477) (lf 5704425477)) (node (lf 3825655833) (lf 1071986461069115440) (lf 3825655833) (lf 3825655833)) (lf 1990851) (lf 1008922877850550356)) (node (node (lf 4362280977) (lf 8707691939896383438856) (lf 4362280977) (lf 4362280977)) (lf 1581121) (lf 15973843176) (lf 6862900447727854010392)) (node (node (lf 828755251310133384) (lf 1062952873400696844) (lf 828755251310133384) (lf 828755251310133384)) (lf 990906280989769924) (lf 3490079) (lf 837756400163045406))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7822284265248361283614) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 1062977062656868364) (lf 1400875) (lf 1400875)) (lf 100949364644900102929465414) (lf 3260711)) (node (node (lf 5033287691) (lf 900819989488533558) (lf 5033287691) (lf 5033287691)) (node (lf 131404458746023) (lf 7674692301558441803812) (lf 131404458746023) (lf 131404458746023)) (lf 8120901705) (lf 3375481)) (node (node (lf 117108257235077) (lf 116009482977316) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543129) (lf 1098992670233722930) (lf 4362543129) (lf 4362543129)) (lf 7315693637) (lf 13087260792)) (node (node (lf 319523) (lf 8781496930589865377800) (lf 319523) (lf 319523)) (lf 4362575921) (lf 1990771) (lf 711652312464211992))) (node (node (node (lf 4630585349) (lf 819747499211669544) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 6272631656766815633428) (lf 26941055131685) (lf 26941055131685)) (lf 14027448525) (lf 3424567)) (node (node (lf 113809185431691) (lf 954865384040333370) (lf 113809185431691) (lf 113809185431691)) (node (lf 3959873587) (lf 134151559053350) (lf 3959873587) (lf 3959873587)) (lf 1827019) (lf 1008913528579162128)) (node (node (lf 3825410069) (lf 134154580017202) (lf 3825410069) (lf 3825410069)) (lf 34638576115755) (lf 16040927463) (lf 7379454313390888255504)) (node (node (lf 1026915284114751620) (lf 81367081844748) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 117111478853765) (lf 16577781943) (lf 8264961083723387158552))) (node (node (node (lf 11208351879) (lf 7527055302971760164908) (lf 11208351879) (lf 11208351879)) (node (lf 33538124849165) (lf 1098992668220456980) (lf 33538124849165) (lf 33538124849165)) (lf 1744981) (lf 3375437)) (node (node (lf 9346855575561) (lf 927851482857455688) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825508373) (lf 8707691958588081111082) (lf 3825508373) (lf 3825508373)) (lf 1040479) (lf 918828887084204067)) (node (node (lf 1302683) (lf 6936615357632695353352) (lf 1302683) (lf 1302683)) (lf 499771) (lf 7315742795) (lf 819734305474789392)) (node (node (lf 26940786663461) (lf 846767993437601804) (lf 26940786663461) (lf 26940786663461)) (lf 57729259970569) (lf 1040481) (lf 864774699795087384))) (node (node (node (lf 110510650499205) (lf 918828890037256236) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941189349391) (lf 801730896981262372) (lf 26941189349391) (lf 26941189349391)) (lf 1827033) (lf 3359067)) (node (node (lf 9731948680) (lf 116556689244244) (lf 9731948680) (lf 9731948680)) (node (lf 105015642841255) (lf 134152767078448) (lf 105015642841255) (lf 105015642841255)) (lf 1925349) (lf 1008913531800387648)) (node (node (lf 86441664369572064459407374) (lf 7674611221371986198536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 69823216672799) (lf 15906480301) (lf 918813496874467344)) (node (node (lf 57728186064937) (lf 127550328537100) (lf 57728186064937) (lf 57728186064937)) (lf 44535388872717) (lf 3350935) (lf 8264898036627138740254)))) (node (node (node (node (lf 1335429) (lf 918821193455861790) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622626) (lf 738668407435853838) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (lf 131405532717199) (lf 3195179)) (node (node (lf 11476885643) (lf 927841587252805686) (lf 11476885643) (lf 11476885643)) (node (lf 1071952929991475342) (lf 8707718976887310499876) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14564368585) (lf 3187075)) (node (node (lf 3691192343) (lf 1062972118612672548) (lf 3691192343) (lf 3691192343)) (node (lf 66524816023593) (lf 1098981675519934520) (lf 66524816023593) (lf 66524816023593)) (lf 15638241477) (lf 7379382255796850196496)) (node (node (lf 1368227) (lf 8560172030501967134728) (lf 1368227) (lf 1368227)) (lf 12953567420) (lf 16846315699) (lf 7600815246673852039192))) (node (node (node (lf 10000343173) (lf 8265006128515753967656) (lf 10000343173) (lf 10000343173)) (node (lf 33538124898341) (lf 8707628896098669903892) (lf 33538124898341) (lf 33538124898341)) (lf 15101206733) (lf 3440955)) (node (node (lf 96217938927759) (lf 8265042170506912530496) (lf 96217938927759) (lf 96217938927759)) (node (lf 837769598262853778) (lf 8560136018197622521894) (lf 837769598262853778) (lf 837769598262853778)) (lf 9224371956932425629850) (lf 83570937061400)) (node (node (lf 101715094462613) (lf 134155385372728) (lf 101715094462613) (lf 101715094462613)) (lf 103916399648939) (lf 16040911047) (lf 8264898028930557345808)) (node (node (lf 88859811120682653817520134) (lf 765702099425329164) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 8412634141899923931268) (lf 13872496543862660726840) (lf 7527109335172172431384))) (node (node (node (lf 1122313) (lf 783720901215895596) (lf 1122313) (lf 1122313)) (node (lf 103915460059301) (lf 6789149506826970382372) (lf 103915460059301) (lf 103915460059301)) (lf 12544182333624451366932) (lf 3359055)) (node (node (lf 1140973577) (lf 1008916276150272072) (lf 1140973577) (lf 1140973577)) (node (lf 1387141674337337364) (lf 8707709972986590625834) (lf 1387141674337337364) (lf 1387141674337337364)) (lf 1826975) (lf 878307492130979886)) (node (node (lf 10671579283) (lf 1098959682065825800) (lf 10671579283) (lf 10671579283)) (lf 12953559227) (lf 15906726059) (lf 837748703581650960)) (node (node (lf 31339370061863) (lf 828755793682972684) (lf 31339370061863) (lf 31339370061863)) (lf 128106595131529) (lf 8523620417) (lf 900803496814116888))) (node (node (node (lf 110511187435657) (lf 954857687056285740) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026184060967) (lf 936838887815643172) (lf 61026184060967) (lf 61026184060967)) (lf 1728663) (lf 3228003)) (node (node (lf 3422724115) (lf 1004417075240370184) (lf 3422724115) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1062952873400696880) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1925351) (lf 1008916280780783688)) (node (node (lf 999903581552427150) (lf 936823494652854280) (lf 999903581552427150) (lf 999903581552427150)) (lf 106115691372719) (lf 16040911023) (lf 954842293893496848)) (node (node (lf 128104447402149) (lf 855781789896425484) (lf 128104447402149) (lf 128104447402149)) (lf 100344237589254090412032012) (lf 3178765) (lf 774706005782396958)))) (node (node (node (node (lf 1335431) (lf 954849990877544478) (lf 1335431) (lf 1335431)) (node (lf 102815948431499) (lf 6936723447322287325198) (lf 102815948431499) (lf 102815948431499)) (lf 1712209) (lf 3211569)) (node (node (lf 42334217707533) (lf 1008906380545622070) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941189365777) (lf 1099008062457217060) (lf 26941189365777) (lf 26941189365777)) (lf 14564270233) (lf 3441021)) (node (node (lf 10268893319) (lf 1004403883113906214) (lf 10268893319) (lf 10268893319)) (node (lf 101717107875993) (lf 8560172059089269456956) (lf 101717107875993) (lf 101717107875993)) (lf 15906676901) (lf 8264825971336519286800)) (node (node (lf 88255274378863047984037892) (lf 1098992667415150600) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 1614019) (lf 134706416615636) (lf 756688308737998872))) (node (node (node (lf 13221666949) (lf 7822320299542938452008) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723179) (lf 1062930883168043028) (lf 59927477723179) (lf 59927477723179)) (lf 14027399313) (lf 3547567)) (node (node (lf 113811198828687) (lf 918839885556187200) (lf 113811198828687) (lf 113811198828687)) (node (lf 4094107699) (lf 846770192460939306) (lf 4094107699) (lf 4094107699)) (lf 761933) (lf 864780749256523806)) (node (node (lf 119309428007061) (lf 639585914816921608) (lf 119309428007061) (lf 119309428007061)) (lf 105015911211163) (lf 1908841) (lf 7084324422609508073488)) (node (node (lf 127005875364007) (lf 846766893925957644) (lf 127005875364007) (lf 127005875364007)) (lf 13893181639) (lf 16846315707) (lf 837753101628162072))) (node (node (node (lf 40134926082057) (lf 7379562415175108132908) (lf 40134926082057) (lf 40134926082057)) (node (lf 103365704237220) (lf 765702099828031524) (lf 103365704237220) (lf 103365704237220)) (lf 9003002018649834406084) (lf 3375445)) (node (node (lf 1140957193) (lf 1008918474770874444) (lf 1140957193) (lf 1140957193)) (node (lf 93696104730989123407855638) (lf 8707908131370195288106) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1013431976714764496) (lf 1008908582051905594)) (node (node (lf 14832607381) (lf 8560027915313891016712) (lf 14832607381) (lf 14832607381)) (lf 1564735) (lf 16846250155) (lf 7600923328666862616592)) (node (node (lf 57728185999399) (lf 1044928579017981964) (lf 57728185999399) (lf 57728185999399)) (lf 8560262142083443769480) (lf 8120967233) (lf 7822347312344609701912))) (node (node (node (lf 7379454313395251101828) (lf 94566456688684) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 61026049777679) (lf 134151424835620) (lf 61026049777679) (lf 61026049777679)) (lf 2023575) (lf 3228009)) (node (node (lf 1220629) (lf 14160363532) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1062957271447273520) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1990891) (lf 112163273244748)) (node (node (lf 4362330129) (lf 1098976174740488200) (lf 4362330129) (lf 4362330129)) (lf 105015911243935) (lf 16040960209) (lf 79173293899792)) (node (node (lf 128105521160357) (lf 134152767078412) (lf 128105521160357) (lf 128105521160357)) (lf 130305886871749) (lf 3375385) (lf 819742001653530654)))) (node (node (node (node (lf 1597587) (lf 7527046293573482151976) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 7231970431693979353102) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 53331750395977) (lf 3424565)) (node (node (lf 1171471) (lf 900822188511789114) (lf 1171471) (lf 1171471)) (node (lf 11215908654132681343016) (lf 828753594659766310) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 1810643) (lf 3383707)) (node (node (lf 12282224791) (lf 122607894986800) (lf 12282224791) (lf 12282224791)) (lf 101717040758936) (lf 9003074085041038983332) (lf 7084261372214724771856)) (node (node (lf 774711505958748292) (lf 78068546912268) (lf 774711505958748292) (lf 774711505958748292)) (lf 97926090784102505085681668) (lf 8121147447) (lf 774702706844860440))) (node (node (node (lf 9597689991) (lf 1008898683561574440) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 1098979474080727060) (lf 59926672416805) (lf 59926672416805)) (lf 1745107) (lf 3375433)) (node (node (lf 7600842271574581174410) (lf 954868682575216704) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 4094058517) (lf 1062942977795948586) (lf 4094058517) (lf 4094058517)) (lf 14832804045) (lf 107212987940894)) (node (node (lf 972878684850667668) (lf 846751500762972168) (lf 972878684850667668) (lf 972878684850667668)) (lf 9224227824150619963546) (lf 15638012073) (lf 7379517363785671557136)) (node (node (lf 8486285992611741450374) (lf 1071946878649925644) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 40136939708425) (lf 1711434935858593852) (lf 7600923333064909127704))) (node (node (node (lf 92919001325703) (lf 8265006130714777223212) (lf 92919001325703) (lf 92919001325703)) (node (lf 129754989961380) (lf 7010528450110397169700) (lf 129754989961380) (lf 129754989961380)) (lf 778329) (lf 3490133)) (node (node (lf 44533509398541) (lf 1008919574282502222) (lf 44533509398541) (lf 44533509398541)) (node (lf 101717107957911) (lf 134152364376112) (lf 101717107957911) (lf 101717107957911)) (lf 843877) (lf 900827140743299136)) (node (node (lf 14765490330) (lf 7674593206973476683784) (lf 14765490330) (lf 14765490330)) (lf 69823216705583) (lf 13429720636300764741676) (lf 7600959357463881646096)) (node (node (lf 57727649128485) (lf 101158828245004) (lf 57727649128485) (lf 57727649128485)) (lf 13758980235) (lf 3252619) (lf 1008889887468552216))) (node (node (node (lf 1138699) (lf 95665968316462) (lf 1138699) (lf 1138699)) (node (lf 105015105904783) (lf 8560118002699601379364) (lf 105015105904783) (lf 105015105904783)) (lf 5973385289) (lf 3244397)) (node (node (lf 10268876947) (lf 1004392886386851854) (lf 10268876947) (lf 10268876947)) (node (lf 8120639543) (lf 134156257165360) (lf 8120639543) (lf 8120639543)) (lf 1990819) (lf 116561319755860)) (node (node (lf 6509764625) (lf 1098979473275420680) (lf 6509764625) (lf 6509764625)) (lf 35738356260913) (lf 130857723298000) (lf 7084261376612771282968)) (node (node (lf 1044936279962468516) (lf 1071960072789655564) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 1062963875027697860) (lf 3227941) (lf 837756400565698590))))) (node (node (node (node (node (lf 1106053) (lf 8265006123018195828766) (lf 1106053) (lf 1106053)) (node (lf 25841543503883) (lf 134155988697100) (lf 25841543503883) (lf 25841543503883)) (lf 100948774286038799349235726) (lf 3309863)) (node (node (lf 10403045515) (lf 918834387595395126) (lf 10403045515) (lf 10403045515)) (node (lf 131403384938639) (lf 8560136017098110894116) (lf 131403384938639) (lf 131403384938639)) (lf 5973286937) (lf 3408249)) (node (node (lf 14295408773) (lf 122606552743972) (lf 14295408773) (lf 14295408773)) (node (lf 8120705081) (lf 1099008063396741170) (lf 8120705081) (lf 8120705081)) (lf 7315693605) (lf 5829855753602429288464)) (node (node (lf 352291) (lf 1098981672298709000) (lf 352291) (lf 352291)) (lf 4362543153) (lf 16577896691) (lf 6715371531134182948888))) (node (node (node (lf 2483134469) (lf 8264979106917989695528) (lf 2483134469) (lf 2483134469)) (node (lf 33538393350187) (lf 738671705970737172) (lf 33538393350187) (lf 33538393350187)) (lf 15101206735) (lf 3506487)) (node (node (lf 87420906365063) (lf 1008908579166224442) (lf 87420906365063) (lf 87420906365063)) (node (lf 7717969971) (lf 8560118003799113007142) (lf 7717969971) (lf 7717969971)) (lf 1826971) (lf 107212048367632)) (node (node (lf 31337759285257) (lf 134155385323570) (lf 31337759285257) (lf 31337759285257)) (lf 94905178124558541550665754) (lf 16577798375) (lf 7527028265980833103888)) (node (node (lf 30239724216359) (lf 1062930883167813644) (lf 30239724216359) (lf 30239724216359)) (lf 117111747289221) (lf 135805928259766) (lf 819738703118647320))) (node (node (node (lf 13355835527) (lf 7600842279266732589100) (lf 13355835527) (lf 13355835527)) (node (lf 59927477723173) (lf 1099008061383475220) (lf 59927477723173) (lf 59927477723173)) (lf 12544200349672429731908) (lf 3391821)) (node (node (lf 1140973581) (lf 954873080219074632) (lf 1140973581) (lf 1140973581)) (node (lf 4093943829) (lf 1098979475557122090) (lf 4093943829) (lf 4093943829)) (lf 778271) (lf 918828892922937388)) (node (node (lf 1269907) (lf 7674485120582419595272) (lf 1269907) (lf 1269907)) (lf 4094124077) (lf 7315742763) (lf 7379535378184181071888)) (node (node (lf 31338833174565) (lf 1062940778772611084) (lf 31338833174565) (lf 31338833174565)) (lf 57729796874249) (lf 1040449) (lf 7822320290746845429784))) (node (node (node (lf 92919001325701) (lf 918828890439909420) (lf 92919001325701) (lf 92919001325701)) (node (lf 61026184060971) (lf 828752495148138532) (lf 61026184060971) (lf 61026184060971)) (lf 1777863) (lf 3490139)) (node (node (lf 114358941237384) (lf 123153759010912) (lf 114358941237384) (lf 114358941237384)) (node (lf 105015642742935) (lf 882808885621522480) (lf 105015642742935) (lf 105015642742935)) (lf 1990885) (lf 105564055994432)) (node (node (lf 999886538786652302) (lf 8707628889501600137224) (lf 999886538786652302) (lf 999886538786652302)) (lf 106115691405495) (lf 1067481769849749676) (lf 918813497277120528)) (node (node (lf 57727649128457) (lf 129749620228108) (lf 57727649128457) (lf 57727649128457)) (lf 59928820162573) (lf 3547567) (lf 756691606870229022)))) (node (node (node (node (lf 1597573) (lf 918821193858514974) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 6936714440123032567822) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 131405532684431) (lf 3244331)) (node (node (lf 13624500363) (lf 954863184614424630) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 1098982773689401380) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 14564368537) (lf 3219847)) (node (node (lf 3691241495) (lf 134154579902500) (lf 3691241495) (lf 3691241495)) (node (lf 66524816023577) (lf 1098992670636376120) (lf 66524816023577) (lf 66524816023577)) (lf 15638241445) (lf 7526956208386795044880)) (node (node (lf 1400995) (lf 8560226073697495678984) (lf 1400995) (lf 1400995)) (lf 12953567416) (lf 134706416615636) (lf 7822176175558769311768))) (node (node (node (lf 11074084997) (lf 864783495485456424) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 1098971777499217940) (lf 24741897609229) (lf 24741897609229)) (lf 14027432081) (lf 3506491)) (node (node (lf 113811198713999) (lf 900825486644019264) (lf 113811198713999) (lf 113811198713999)) (node (lf 1089973376620322978) (lf 8781496947082539794470) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 6510321749) (lf 89620399194136)) (node (node (lf 101715094462601) (lf 950367286131720252) (lf 101715094462601) (lf 101715094462601)) (lf 103916399648923) (lf 16040911015) (lf 756683910288834576)) (node (node (lf 100617059377319) (lf 90163174998028) (lf 100617059377319) (lf 100617059377319)) (lf 8412670170696942895236) (lf 1040507) (lf 7600896311467144855576))) (node (node (node (lf 22541666230281) (lf 8264961094718503436332) (lf 22541666230281) (lf 22541666230281)) (node (lf 130303739125925) (lf 6936723459416915230756) (lf 130303739125925) (lf 130303739125925)) (lf 134704738771093) (lf 3408207)) (node (node (lf 26939175854089) (lf 109959619477576) (lf 26939175854089) (lf 26939175854089)) (node (lf 1499191) (lf 8781496949281563050026) (lf 1499191) (lf 1499191)) (lf 1843297) (lf 1008906383028650038)) (node (node (lf 10671579275) (lf 6125057697579801018376) (lf 10671579275) (lf 10671579275)) (lf 12685107373) (lf 16846282987) (lf 837748703984304144)) (node (node (lf 26940786663433) (lf 846770192460890124) (lf 26940786663433) (lf 26940786663433)) (lf 7969930299079227113608) (lf 991329) (lf 8265060162915189489688))) (node (node (node (lf 110512261177481) (lf 954857687458938924) (lf 110512261177481) (lf 110512261177481)) (node (lf 34637770743847) (lf 1044925280483147812) (lf 34637770743847) (lf 34637770743847)) (lf 2023647) (lf 3309923)) (node (node (lf 12013707411) (lf 116009482878988) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1071960072789655600) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1990887) (lf 109964249989192)) (node (node (lf 2080579601) (lf 1044909887320358920) (lf 2080579601) (lf 2080579601)) (lf 106115691372703) (lf 16040714415) (lf 954842294296150032)) (node (node (lf 101716168335497) (lf 1062947375842476044) (lf 101716168335497) (lf 101716168335497)) (lf 100344827939109294114947084) (lf 3195149) (lf 6863008537417445982238)))) (node (node (node (node (lf 1597575) (lf 1008893186003435550) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 6936741461720796839950) (lf 129205167038635) (lf 129205167038635)) (lf 44535523156041) (lf 3244337)) (node (node (lf 9887797105876965343236) (lf 100064014827574) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 26941189333009) (lf 765703199339659302) (lf 26941189333009) (lf 26941189333009)) (lf 778333) (lf 3506557)) (node (node (lf 12282175639) (lf 122606955397162) (lf 12282175639) (lf 12282175639)) (node (lf 106115288604825) (lf 8781695117560772362300) (lf 106115288604825) (lf 106115288604825)) (lf 16443547845) (lf 684626316250775568)) (node (node (lf 95119098552453) (lf 1099005861554880520) (lf 95119098552453) (lf 95119098552453)) (lf 1630403) (lf 134706416615636) (lf 6420241640352802766872))) (node (node (node (lf 13221798021) (lf 900812292504485928) (lf 13221798021) (lf 13221798021)) (node (lf 59926403964941) (lf 134150351093780) (lf 59926403964941) (lf 59926403964941)) (lf 15101206673) (lf 3178821)) (node (node (lf 6420178585566483398790) (lf 927847084408291392) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3825623077) (lf 855777391849898026) (lf 3825623077) (lf 3825623077)) (lf 15101305045) (lf 878307491057238046)) (node (node (lf 119309428007049) (lf 765686706262343688) (lf 119309428007049) (lf 119309428007049)) (lf 138001528610987) (lf 66527500509225) (lf 7527046280379342618640)) (node (node (lf 127005875298439) (lf 855774093314916364) (lf 127005875298439) (lf 127005875298439)) (lf 15503777927) (lf 16846250171) (lf 837753102030815256))) (node (node (node (lf 79791760605864921497911300) (lf 7527136367765052981292) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1062952877763674276) (lf 6567806592340562624548) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 8117540287063797563540) (lf 3391829)) (node (node (lf 26939175837705) (lf 1008918475173527628) (lf 26939175837705) (lf 26939175837705)) (node (lf 93696104730989123407757334) (lf 1099008062859870250) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 123709958095064) (lf 1008913531397734458)) (node (node (lf 12617728148) (lf 1098968478158979080) (lf 12617728148) (lf 12617728148)) (lf 34638576148527) (lf 15772246187) (lf 8265006115321614434320)) (node (node (lf 57727112241161) (lf 1062942977795899404) (lf 57727112241161) (lf 57727112241161)) (lf 8560262142083443753096) (lf 3187075) (lf 8265096191712208519192))) (node (node (node (lf 7379454317793297612932) (lf 8264961095818015064110) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 105015105904807) (lf 7010564478907416199204) (lf 105015105904807) (lf 105015105904807)) (lf 9076798002143725928598) (lf 3309929)) (node (node (lf 5704425491) (lf 14965669900) (lf 5704425491) (lf 5704425491)) (node (lf 1515577) (lf 1062977062656868400) (lf 1515577) (lf 1515577)) (lf 1925315) (lf 113262784872526)) (node (node (lf 6509813777) (lf 6936804508817045258248) (lf 6509813777) (lf 6509813777)) (lf 105015642808479) (lf 16040927441) (lf 6198817661073102192664)) (node (node (lf 128104447385737) (lf 936852081955274764) (lf 128104447385737) (lf 128104447385737)) (lf 130306960662733) (lf 3490073) (lf 7379535385880762466334)))) (node (node (node (node (lf 7158066364012550996100) (lf 7527055300772736909352) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913990596238000266) (lf 7674692289463813898254) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 44535388905489) (lf 3506485)) (node (node (lf 43432789811215) (lf 918836586618650682) (lf 43432789811215) (lf 43432789811215)) (node (lf 11215841098488869093392) (lf 846767993437683750) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 1810635) (lf 3473791)) (node (node (lf 12282159239) (lf 16376291376) (lf 12282159239) (lf 12282159239)) (lf 105565532782744) (lf 1892455) (lf 8264852992934283558928)) (node (node (lf 1026915284316102818) (lf 846754799297871884) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 97926681079912863791333380) (lf 7986896951) (lf 774702707247513624))) (node (node (node (lf 10134560903) (lf 1008898683964227624) (lf 10134560903) (lf 10134560903)) (node (lf 33538393350157) (lf 1098981673104015380) (lf 33538393350157) (lf 33538393350157)) (lf 1728707) (lf 3408201)) (node (node (lf 7600842271574581174406) (lf 1008911877701107776) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3422855189) (lf 134151827488810) (lf 3422855189) (lf 3422855189)) (lf 1810645) (lf 878307491728326696)) (node (node (lf 972878684850667656) (lf 936823494652559368) (lf 972878684850667656) (lf 972878684850667656)) (lf 9224227823600260169882) (lf 1049465172316979368) (lf 7527091316375616405520)) (node (node (lf 8486322021408760414342) (lf 134151424737292) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 57729259986953) (lf 8523800687) (lf 7822284261949826400280))) (node (node (node (lf 110511187370119) (lf 864785694508711980) (lf 110511187370119) (lf 110511187370119)) (node (lf 1433647) (lf 7674611236765148987428) (lf 1433647) (lf 1433647)) (lf 974919) (lf 3539285)) (node (node (lf 3288473609) (lf 113258154360910) (lf 3288473609) (lf 3288473609)) (node (lf 135802102669491) (lf 846777889042399280) (lf 135802102669491) (lf 135802102669491)) (lf 876647) (lf 918841539252813888)) (node (node (lf 120958896783508) (lf 8560036922513145774088) (lf 120958896783508) (lf 120958896783508)) (lf 69823216705567) (lf 15906726093) (lf 7822320286348798918672)) (node (node (lf 57728185999397) (lf 103358119936012) (lf 57728185999397) (lf 57728185999397)) (lf 15772246155) (lf 3285391) (lf 1008889887871205400))) (node (node (node (lf 1006739467) (lf 8264979114614571089974) (lf 1006739467) (lf 1006739467)) (node (lf 131404458746027) (lf 8707691955289546227748) (lf 131404458746027) (lf 131404458746027)) (lf 8120901717) (lf 3309933)) (node (node (lf 14295408787) (lf 134150351478804) (lf 14295408787) (lf 14295408787)) (node (lf 35737953558553) (lf 1098979476093993010) (lf 35737953558553) (lf 35737953558553)) (lf 8929278100447367282850) (lf 123158389522528)) (node (node (lf 6510092313) (lf 7231970428395444469768) (lf 6510092313) (lf 6510092313)) (lf 35738356228145) (lf 15973843152) (lf 7379409281792660979736)) (node (node (lf 1044928033423917192) (lf 134153035546636) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1062970472298815690) (lf 3162407) (lf 7379562407478526738462))))))
set_option maxRecDepth 524288 in
private def p15749 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xca20cec18712ca062c0ce819b0a2a093c0cf419d831225cc0c389650316088c5a1819c800725b40c580030416088c1dc819e841b090c49f420b8006062c1058515033e068c12980331302252415e8995169a25ca105c003033508160c580370a36068a0cdc995013726444b6818b0a32067c0d1800b001e008401b8033127e262c1fe894907d2026c2a085430a8e264c4b2824d13020b0c15e897912e6162c39b82b109fe0ccc10982db0a4a26244ae898f03a209a440f409b932214141f483930a32157433e867f0bba178c31d85f30742111404d808112ca09344c082bd061a25ca001c96d0386098c4b98211000625e415a82b906fe0e144c08949132a2594111819704a60c5449f89910c1618342a385d70bb6184c33d860107620a742ae82f909ba14040d4898f03da2572001c19b0006093c0fa85828007103c0fa898f03d22574290821104c625cc0e1896506fa0c54153860d0bb618040d58003040a2644280820c840b070c108819b12ca0c5430585d7081e25b412989810c260bca0cdc40f03ea263c0f4895d0a4208441318973038625b40c582dd0012002c0108037033600cc49f898b12920e4c28182bd130226541548965040a082c59e82a70c1e0f8c1f485dd132219b427085410acd0aa6076898b0a060e4c29085350a9a087c2b3832b07c6262416881a90bfe18042eb85db0c6e18641d082a9088a16142ca4535931624fc4c883fd07d214d216ec18b05b914b62ee8602841b08342a3861109c21794338440f92da103c5a88964881f088c0c582dd081e088c0fa898f03d22574290821104c625cc0e1896d0316066c019893f1292090c11f80ed132226044ca854d043e0cac4c482d10b2206a42c286050bbe0aa2207c22312da062c00481a5077324fc28a824313210846131897312da062c12f821104460e144bc81e9167225721c2c18b05720ca64a4832913290846131897303160e144b28b3103d207b44bc898f056a0ae44c08949132a00cc28c81a504a624fc4c880810a02151c108860b0bae19ec2ae83b187c60fa41d8898a870b097c4b6818b06fe25e40f481f512ba09b41358993128e154c044821d049e160a1bfc18b056a0ae44c08949132a0934194c0330a320692172c599089e114c23b83d1072e011c207852d0771098e0c58329129200cc13182dd96aa0692106c5470419098e194894903160b74131897906fa0b3c17242f3870a0a72131c3291292062c13182e585e62c72131c2dd12ca098c18a860b0bae184c172837f069e26021bfc223038625b41c1829c862b0dfc4b6426392ca098c4b642e586522524077818b0629098e598826305ca26221dbc15509590df62f6896485bb0ca44a480ef03160b7418ac73713290b76126819906660cec19c8213042a085c16e82f38b16265216fc5ff0d1a184a16ec96d130226241be8995036f062c58e898901de00cc47588ed05ba06dc1cc84ad08a2165a0dbc4ff003e06dc27f801f0b4a047c17942dd83162c74077803312da23ac47681e906220b7416f831512ba0424134844f0d9a11dc27f83b7003d0ca61948965169e2d4e5a98b558a3226525a9c18b034a00240058b53056613d410f4b5381ea0cb419c8995061a12fc0af4b43927e00244b6818b047e090c4c08991065a2d0a5a8c229127d0ca619482cf169e26540c585190b16069400582b086530ca45a7c199132a2d362c58590865308144bc82c313020ca44ca4205840a17b60e1896d03d207d44ae8b31131e14840d486010bb618341bfc93f04170204114820a8653070c4b6818b0a32162c0d2800b001e008401b8737127e262c194808104522624131820b0c1618342eb85db0c2618042f6895d03d225e41bf829c8bdb06a428f85230bda13fc4c983e90a9626425a5c60116931a3c306461b831600240d245df8bbe186a5a3c18b03492d161ca80370a360eb25a1c54d043d127e0c5850f033d100e346860a87fb100c24f83fc96830f741ff4b3b891a116625f845892a717c440ec6830c751cde2c582b28d8f062c0ce45fd8d0617f229ac6c705720afc4bc8953034a067c4b681f503d214d44c746c58aae023c10f457d8a32162c159800b034914d659d895d0a6a074440e852104be1b14363800b0042066c49f8737167a2594140857d167f15342b34b3d810217b42eb85ff0c1606a410582cf054a0c8415689728bdb17b404d4b3b92ba1b1c4228b39966209ac1368947132602242a9821c8f0f0ab4157800b09ce069239bc93f128e039c0648736861f12dc24584d4817f061c01d8271035502f605e8011017d0c362c5859486030c34180830f0f0d2cde01c852103552cd623284630292023c256408788ca118c043808b09592cce044854d0441190e3408642966325744b6826112c910ce264849108661352597c0a70b6d25560e881c512a92cb608481588b6f05140b345b58b6e16d427f43d7829e007a1e8c3d708ce0f421d8c39508a6145c1d845518316146c0d2454f8aa2153c2564b2b8b0e1642594c1470292007a593c495027d2c96349865687db0f641f641418aa6088209cc14108d604e2198c331011a087a143c28703812c8e0a8816896430a9416a4497821a03e4095445d8876117424b844a910305140b4430596420c1417d888096431f0c17c87a689f313e42728b1f8066069258ec0ef0561) (q (ReplayFast.packedGroup 6 0x2cc00f420f808a083a34ec06b0271053e089814f0a62103a346c113027d192e08a864a8b4b169439a879902fa217425d868d0d37105426c468d8b4a1cd43cc817d10ba12ec3468479090e134c21888548d1b1e642d2873502fa217425d864110aa1a3442d86978916135a346c7990b4a1cd4028817d10ba12cc34684d88d27043417d812a8d1f12ec0ae468d885a109c42b885907360ecc33584468a8b15143334689896603e42254683805a01ca1fac3f5088d153e2a7840d07c11a061ee83fa8ceb0ecc2034433897610ca2f6c4c10bd9169633a84370c1910162d284048cff0e6c224867d87d619ee324865a814f12c41cd80a708910ee61e483b907d519e608c801e8a2f145c1d646758c1a166625d84d88b27166427385928ce30514337c4bf02b119ae1fa83ca8cd3176432a4667800a13822a8c0370aa119961ec84048a1306bc17543f387e612b2021c04308ed125e2408496805714240154217831e085a041c185010518d60e78954850f075c59b420f831a0a1a0d5c1850355061e0c3820e873f0e4c1cf439d87260e72226c43b0899101e2618406888f10ec2234165898e05922e0c4c50b8110262618408880b130c20246318c6a18c2310c6350c411266335849884231a3c10846398d1e18e2324c6810c911876344861c8cc71a7433146298d3a18a2319c6330cf117ae33485ea89c319bc27044998cce1262331c6650931118633184608cdb14840d6c18503590cce199821b09ea0864330c0190565115624684bd08a919760a2811302d10e8621e83a0861b06341864531899a14c22dbc4cd0b6d19660c78b328caf064439b4141831e05021d7c395075d0cc60c783308343062c0d041bf831a06fa0e0c18d038108660c7821889b3132426c44d38992134a0dec18d037906ee0c681ba837306340dc445b887a116a22bc43d08ad0f861cc83e087570e541d543ad872a0eb2209c4cb0825136e26484da8443063c110421b831e086a10fc18f043d08760c7821c8823132c20842b383220aca158c19105610abe0c882ae8ca7064458e416d899a05b20b3c4cd02cd05a626681688c9b063c362464b803e103c088813a8c8f12ec2ae46418976175a31dc03107f518de07a81588c571334440462587660e6c1e5461989820562308c0130211183e2f083ca82d713340b5460d90be173c42e460b897e041c0ac4605927a27140eb89f8829f13340a746038d2e19ac32545ff87660fb41e583b98772191a053c3f50791028605080a7003d17ee34486408bc317dc31e44498876112226bc4c909ad001600286690bc111ce239813a8bf319ac32e45f78d3a193228dc18f0a35115621e8454870b10f41c242ed899a2c8a16bc1a705ad0bae175847505d917ce0818117091e04f2225c43b08950dce26683728bdf102c05e455d899215722edc4c90bb517b659481588bd3018402c801e8bcf10f459d45e5864e188c349862a8bc712d42efc43b0736111a2eec43b08fe12cc22545db8926135a2ecc69d0cc2118222cc43d08b1175e26484310922134a26ac493099212ec21b84d48b4b1a7c2cac6810ca515f62ce82fd1641157621b84d886df05141b745438162007a2a0c4cd06d62c8a29ac6890c4911561d1845480f710f422a407980f2001c03d436f899a0dbc08e81688a6705140ae453182362cba0a7c14f0142059a28dc54d0439137634e869a881f040407e801e87f30a9416543f58cae0ee6349863e87631a2432c437386e60474591430f8cd617ea0cac4c9061d00ae01581948743123425f8456870b12f41d184568707015c2ff868d0bd10dfe299853108ed012e0c6853300950df633585f68587145c161433989de1642194c4f50b210c36295830c864714442b34315811a12b2186c04503810be607782ad83220ab2041c08304e2083a179c10905d312fc0ae42e789ce0b9627a856685bb14442c842c388a61662025c04b037d0aa6341867484c71a3c2f7421784f2011410e84ed038108462ec8004841b0b7c150420b83162c7a0f6c3f907ea12b20d2c5e70bf1068e0c5850f0345067e28a819d8316068a0cdc14b02ad066628c809b8316067a001c18b033a000c19081990336088c5aa81a30016265404d8737049e094c4b98965064626020cdc19912da062c0cf8515132208340cd4199833a000c1908199034a25e41c28973132a062c2be41a58332067400183210316265428c81a5001600cc39b894912e60af44c081ed12ca0c944c4838906a507b60c5819d00060c8428c81a500161cdc4b98033129224fc01b800912da087c2a68991048614d20d4c18b0f0d06664ca81a912e606645a641a984162594111819d00060a94191898104a624fc4c880810a8e08444bc8995057225240ce82230416000c15289650646260449f808104a626442a383251312065c0cc896d031623ac47683b1035207b44c785010aba19ec2eb860b041e0994133894713260114297828705ce0ba417241a992ca151c0e1895d1662083c305860d0bae176c33d8601035213742ae421192ca070c0f481f512ba2cc44c7852103522d2c107420b833a000c1268345130106de34685fe833b25b40c58185030e06244ae896512e606740f4897904160664126898105860e0c4a4899501de1cdc2c58215042e084c199833b067206da105c18912e6061c4b2818b16a6) (ReplayFast.packedGroup 6 0xd142d88a3f06a228dc283c88f109d0c3e0a2830e81e303c40428507069a1a1a283c68709330dac1c640f1877a03e417c831106420a942c98a39055a03c40a681690712117e1a28a3e82b7050c1a285b102b50ef618b80850b861f7a193c14b061f0d340ab42d58a76015c2f58676838301140e042d38b921e12165c11b0cf10b261b5816586960e320adc2a506b2179416940f788fe12143e340a78972220a04fc0b502d50216188831705f2029c042809f02ca11fc25d873505ee0a940ad80f90b26184407b415b82ca11fc39e84bb0b260b2c25882c90736111c1d8869502b50b4e087857c82b70a9439a83450b62170c0ad85bd06a2156c3cf42cb8976170c44187d285930a9425d87350962175c16483450ab6056c1a8879a85930a943bf83450b62050c1ac86310b79059639e84bb0e6a0bdc2c986470b3a0b243bd84c7021e11fc21d85d70f56222c44187af02ca0ecc33442c988fe167407c810d11fe04ac2eb83bd0fed05962598689088e1eac1cd87ac813f12ec2ae82f90e7a027c0b2881482b7056c5808147055905962e18084813f12ec17c8735062e027c22f87b0813f12ec053810f010a167418b82f7054a050c1ac82d50c4e0c3c0b282c902de027c44587d48593021407dc5c30edd021617c873d062e021432388ea810b0c5c18882f9014e12ec17b87350e7a021407c873e81ef28e416582ad0682051c0ad408588761f5c35886ad0f6a1e0c152814306b2131c25985b1068a0c9c316862f0c52187429a830f09321a441fc82c905a60b540b285bd01f603dc2cf85a3010a00ec2838544814f0c44053831705f21cf430f40a786220be439e80a70b86224239ec4bb028a21740ad40a785f212ec053873582960d340ad43f189620e6c1f840a785f20c5c18885930e6a0c4405383170622170c3d440a789760bdc07c855d014d1cd617b87ef0ef216c41a280f9147e0d4439a8a368afb0d642be444b8966112c2e7865f0ff218841fc4735911e1fa222fc16f0e910ef62ce810b098e04ac0b78746814f042c26384d708f2136420a85d702de1cf4095845f0b52029c44183bc8c4b27ac1178abe8be317f42f8461f8f4e1fd40b9816f1126191c3a1437d8bf20fe217cc735062e0c441be82f887a314f421a83d085f30be407a82f70c4a187c3db87451102171425d88928f6f217c2e284bb11c11d1631280f505ee12cc240844b0cbe18842e2868b0e7f12ec440468b87f2229a312c59305f203d417b88ab11ca1f8444b8345054a2c040aa888086fb1cd418b80f506220bdc34584cf0976135c23c85c306fa12cc39f844b0f52196c321862486fb170c1be87da8e7f170c25d84d7092211e4259844b0cbe18840d283f9113a1edc24b86470e891a2e1888735062e03d417b86858d0a1a1e2e185cf11511a1634285c30b9e2252342c3bb0b86173c47187df07f218462fc8688845b1844342822d156a09144e44685844a08ec11c89ce845b08b411789de8c23184453489af04662952308c611135a08fc52d46118452089c4da45ad844a08ec4ec4529800e1842241c03308bb14645a3444d8fbe20640b78772877f002400c81088777120c294412b88760eec32a865f164a17640d2868702560efc2d643bd8fe205bc39f43bb8876117422683bd025617d40d285d90d160eea1dec3bd078a176434285ac8faf043c08687828a5311fc24487d68a4f14a4293847691d71f64409876c901b05bc406467b89620fbc33d844a8f4b1e943f9816f0e81231e3fc87b302de1d2a451c8c7114511261cd8448919312cc25a88d0918f231c3c181770fb9231e0be816f102d228e38b872102e61dc2329c58b0ca51cd639a834d07191cd618b80f506220d541b58369110a12ec26ec4dd0b86173c4718819112a1f7c21d847f098e042c2ce868902de195432f8b250ee617640d286870d261cd402683bf01d610d446644dd89ba1f8444dc81b02e6239a26ec5af0b8a21e440b88e10fba224c24086890b4205bc32a865f0ee213740d285c10d2615a402688dd085203aa447c34908fe12cc225865f0762188434a82cd047a16f2446c4810d12156c1d886950b79222e21384d8910b052c1a6815c902705bc409485b8982057230fc59310b517e62fc861e86fb12242e185cf1122229447185d70aba0fe4464876f0c3e01441be86928e8b01443a74625912a175c2ae84d9110a1d1420a842d084e014444486251119220e21684d891031204344865b0cbe190c31081a51102125c1fc88ab0b8a229c2eb855d113601443a643f9868a0fe2440c481112e171444985d70aba13644418743082a10b42138051110e1894445485f9146223c47282a5021a17141ad85a105aa238431385d70aba0df4463876d090e0144349485d89ae0e24235816890b71ed41a287e10f4e0d6c1528b0307122c023dbc7b70b861ed21d2cb490c290e861d281070741216621780e690af0024039467f88fa19fa10bc089042d21561b3838a903f0e6425647998b8a21d21ddc3bb0b5918361cd8b128b4b18342d2878789261b3239bc51307591cd62ce82fd0b591b3625d84d68d33027c33a43f1888e19ec1f846638b62198a318c3270c621a621dac5890b2104fe1da8410822f045c09f46c5822a04ea34fc42f07fd11d62348475027519961d98664815702ac00f43af875e144c1ff40b18162))) (q (q (ReplayFast.packedGroup 6 0x3bc1594891847627ea024c1b9037601241bf488f811e0882442c64d095921fe2a6821e8f67062c0c7825486cb0d941af835911290d96454836510fd049609287b2910711a423582f0910312ec44247e988d211ac177453588d611a417885350fd1217e2c485b886531394194485d89760d441c24125824a04a44a5430986160c243c8484f88ca12b240ac58b0f6d1ece51d812312f5131e1a287b28287131c0a147f582b6209a3f8c03d01461e6a3f7c54d043502ae28a8b46814b029405545e78a32067222dc4bf0bce116a3f4c1b3003d10860448290883b1074210870c8fb70d440a647d786922a2a1f7c55b012a0fba3eac4bf0f511ede28c859088b72d1422d4459891e11623d4c14b069e05723d3c007001202da3cdc0ff020e007a3c2c21f09ca2d1a3c0c397087e11da28bc4dd091e145c22c464b88d6192a298c5310f0208f41128ad68f032bf41188abe8ef71dec121822915a51dee57a82371571198e27284ed0a7d14d60c8818d05e111ce114853487a7119c23941db80da076c1e943f5890a12d41cd83c987ea0f220a1c1430cc51c1e08a805f02751166081845885db0dd417644498962112234fc69f02ea05e438a469f8f02060438340a98152016c07242df83a20b7a2a1c2fd0a851a26260869e892f0bec24b40f7891203da340c4c10d01060e24086888057060c01547798226150234bc48b0d2d153e21e84bf095a022c2a7474982a2059a39ec39509f613a425f873c895f0e441a684af0d930d441c841db89e213a40ed853e895f13ec00e82b309ee006c10f87490f0e0e5426e84fb09d2165c25785cf0d911d26274839509ba13ec2cb86cb095f13a40078223168e13dc3c387490ede159c25785308e930e5426e87870e92088c27b84e90b9e076c3b786ef0ace1bd4298855b083a0fc411d8afc8edf0e541cc84c1085e0fea3a4c6fd0b9e1bea3a3c1310721137625f84dc896f122c25b807a8e8b0e5427d84e9091612dc39ec59100f518d62dc84ac83c3123451e82b71451076e21a873c839307840e4863514a2076c4af43d3872a0e5c24a83d28e87107c1f844af83261b0c18b84af056e1d0c562823d15651d0e112823115c51cfe18e836d0719137624784dc8e7b0e541cb806d092a0f3a2e6c70b0baa1734382470b8dd21724375460d882e1832370c9dd13e608ac4e641c983c225bc53781c915411ac625f84568d5b1b7c1cd86e08d2f12dc22b45e58112154c2f246278c4e21042e7883e8d2b05dc38546938ada15ac27f4691800e00240604287850a08020c2c185050d1a2e238846502751a16276821c8cf3063c10f84f7003d19de48e8243125119a629581ba8cbf143c0fb802f0341099e11482668c6714ac0df46318c62247448381c7122518c6318890103b22452318c1cd038a2422020c041037d18be02281b88c5b170c43c41bd808206f2314c0410371189e2e285c3107918862e288408c3b00e430e41ad807206b2265c4cb099a00f4060461f807609d430ec5230355184604481408c1714ec304c6330c1117e601e80b8874b0e943f2877702fa1c6a1d2c3a502e605dc38443a58f2205bc396429f811209e410e409780520e7c4a9809684cf02042a48267053e0e940c342df80760b7a2f2c28104390b7e290826b053e0b7c0d545c1858a0ae453243f188fa0fc2286c1030cdd0f364ef8a6904922bb21d6c0310a1a0f341d645a3849e102a26ec10308ad07860f081dd03a2079c4a741e189ba07840e5895889bb13744a8459f94ea09144f5455d8b3e15744e782311369157611b855c8b3f27ec544822f159915f60e581d114d115761248a5a8a8b021418e4543854a0bec3da453584862b42298ca63152a08ac53a4507937e2a541218a7480cf154c10d405d80ce017400f44dd83ae292a257c4af09ba2b6c1128a7889bb08ac1188a64895f2b04558823d14ad12860bb87fa891b2bfc53d82c5147111ee23d89b1044a276a23dc22f0452299222fc9cb156208ec52b440b8a2a026a107c52f041d101625b869687f30514305853101420e240d243d78b06102c2bd43d18066116a1dec033006e115a1ddc4bf00f50ec625f8734870b052c0ae43558b160b7208dc1190ce218ac0a2816b020e046c2a1433d8942128c19e4327891a0e12187c36305f1058625f810702c10be62b483b307b210142e042e9897e14ca050c11901410b364b081231455069659482e8814302840b6c11902da05ac08d83d682af028c054801e80c705240a3806300b6007a0a6c15709460582095c06f07a1021604285cf025602142e288e48233053408c816882570be41938085095e11ec17c83170622164c07880f90d12197c1d886210d2a04ac0cdc5c5115504ae17b83450b620fe451f82cd0b7a0d4451b823d10a103c62e287e0810b021417c831706220bdc07888930fba2384193848101f21a242fc868a81e3021407885c311c503c61de80f901e20c4418b808505ee0d3434240f186220c5c17c8085077a03c4187812b033621fa095c3bd01f2164c17c8311062e0214078830f11fe0eec17b859d021a04ac344865f034a1a4c0268355118e2264225c43501d50d56042831706220e341aa836909b90c3e2c980f90776117c19082f7071228dc520830f06b2112a187c3510b62141a078c3bd01f2021417c831105ee03c42c9830f10fe) (ReplayFast.packedGroup 6 0x27604e8799017e190443140bf8b86069204ec09d0f3212ec0d2888b109502760d287990f0e02fc04e879e817f1e6425d869a813b069404e88430e7502760b7805107660694242809d0ca217ec1e58799080a069405f839b0b8621ba05fc799014e06942e18866813b0ecc0d287ed0f3212ec26b846b0b6e0274203840907b206943cc84cf1072029c43385cb0ad2169405f866a809b0d840268522834b20ec3cc864110c221343cc84cf1072183c2d280bf0cd6029c4328875083e176c235854110a616cc25d836f111621440d2886885f316841b182f88c1f1e643f5860f080a21b2307c8430e721e643c384bb0d9a1e74320888b09b211e4053886110d21054432805107661a641cd860e8bb71b343cc44b9896a0df21e4c4b90bb50ef61de845c86fb11f41cd841707660f2208ac11500e902fe1b8838e804b009405f418381f2060c17d837c90d72a9c0ee8a9c84e32a7c50c8271156917fe1cd85fe908300b4084411b86e2046a41cc799108220e43c3831c909b191c39c48419076169418988410f3a1e7e2e1879e9097170c43548419082210e3238798908320ec2d2884106de210c3f6c5c30fd91cee2e1873a9087170c0b7873a90831ce40b7836f0fd520ee2e385d110e920e641c84130f331e642e785c310e51e663cc8870907316942e885a50b8e21d2209c405010906ae2098570807714840ea803b04e206aa41bc1d7102f14841e285050c17182c0c24737897a0f42097c03f025e01c2018c0310e6d1b1619485668c1322ac22d45498d0605621e8c03707a114e616584768a470ecc4ae451780d603921f7c3d907dd137e017813887431b141d0851685d713044a88400836f06440c682ea817f140c42140018a4615241398000810706dc20180bf09be020a0d5c1ab0c1214e23e3c7750b8a1dc23e0c2b7160d177659285dc8883110415945e98bd225b23cbc6a702ea1aea35bc0cd018e24e204bc3c5012d1ad60a286b70d6a2ca208ac11500851db611b8a548ebf250c06a899c8cd7212c053884d0f0e19ac3cb4749865a0aca395c1130e9103ee07d876c8d3f0474315405f822a017c5934529877e14a405d45618ac213fa30fc29d0c2e14b430f465f843a0da410f43ab87561cac02a804f0ebd0eae1d587c689b7124c26d42c78dca174437f42bd849e197a15dc2bd058e1a7c15d8a38857b28a454582bd14f51a7e51f82c7858e0afc5804621902e170c40c45f58fbe170c3ee42d385a611362e785c30ee50b4e16985c308990b4e0bb817d05a51316008800900e1061e5738a83038a2aa2000c1ab0002061a24bc49109a50436310883d097604344458838813f0dc404f410d8c4220f40868641106d043634f87930f821cbc0bd882f02de1f9c420836f104a168408684c5090e01441d988c30bb217d446384971075231e31084051079230e310883d0876101441d47c18c42191c41e4449964a112234fc6210f0e20f21d8c10307611a5634f877d0d2a1f02448c5c5103521260cf825b0d8d18de01781a28bd7022410c44498c6e11220cec19d04ba231c12a419d8066067c0ce825b09ca022413e8220848b09142f544218436108410f42c18aaa087a15ac2b514f62c041608afe856b0ad454582b716190ad615a82bb15010ffe266814507fd17ce080814c81330c4c2f9407f80fe0262303c03b04d606aa1e6ca6714fa07445264247828a05aa122c247048a08e44484245848e279c12283cc848f091c124823d13bd17ae2f58607135e092c1e646078482230a2f5ca71137608fc544430786f60c1c1824211887a11042cb40938a1614fa02bc3930c02181c31c82110bd60e7c0498056908f002c004832d049a087c27a82b2908b052c1794843878a0e7a399c24f015519ae42286470e6612ec3358405109119ae2448641111613644218847082a0e6c2f18051076619aa2abc5570439223e2e285d3116119ce2e986728a8b151418d444988fa1122187c557111d0be620b82f8834b1684187416182c206922ffc4170bfd25be12d819f04a9230e12189b4906b007400781088e571cac0288834903f143c10547a18d021e6a339c5c51185115e18582fd0f410bd623582f487ff10fc40f434f82960d3a1edc3db084a0ffa1d3c3a708ad108e31c8672827f0f6c211813e92db055c0724965895205624aec3d912b90816102825c92bf00cc363495d81ca03ac04e8415080d18760e7861c86c30ecc20b83ca85af043c1b082d687ab10d41ea49538296254a4acc06b01d525562a6833092a70d3442d463b898212a431d8b2892a312a40ae494f8ab21b8411b82431565252e07480eb014600f400f4949885e03aa1d7c3af07f5018e2178062928f10bc07440638c32018c075493f808a02da48ac7af082e1eaa332c4170cc91b16286848f020613740a48147074e007c2f486c487fb10bc1fe4913886a160a383c4dd0a2e040c0188138869f0d3c0af43a1892a040c1d0870709ba0e54594850c8bc712142f143e18aae0f821f6c41907d91a6620f83d90d31240625d87a891ff052c3474383830a00e41c148ed8282223c0a484ac8673138c19c48eb89e213ec2d387808f1f13ec27b83990c690c360fd830d04051c4e01e80b6889701b422543ab8f1e014c3894035875600d40a648e180660672463c27d0cb122ae01980aa913b139427385b89133)) (q (ReplayFast.packedGroup 6 0x2092219c1d704e60e0e011838284a71454129820a84af095c2ae809c8847095420fc22d0139107641182a5104d068e01981a2883725ac0eb8aea8833110c22043ff84fa17aa1f7c2e1050618ba1f3c4230a750f862908606879f09b430e42e38262210213ac2e304ea19cc45f43cd887a164c48c43cb88c6213a125c377046a269a113c22713f508d6111822b0416268a119c2330496272411a89de8497092c11b8ab48467279c55e823315d90e9e4a786e104522b121bec94f15c50dde1bb823b048608a4530437786e626ec11289d686e708ac11e89ac865f08ec121890a849b093445a430b8a220842171c5c30b410b1e23e85de853313041d742758b8e1682126c5d111b1077e2e3877483b7135c0ed8a67045229620edc23b045e2aca0ecc24d00d1044e25a811283ab211c2b441cd805e15020e5c25112a9023e04783e0834b023c2ab416985320a542d2413b8aa623b2095c4b10cfd049e19780f30cad049625e83a6817f049405f83cd039a07545374125824a21ac0ec81df154104965268a4b03ca294205fc1c503960692059c18f0232006c33c8219002e02cc0b640b5899a12b42368168815b1534191401b831e002400d808902d901a604d86c709ca002410f406786a219340c784cd00ce046405f85eb011202d405980ad0582087c007867909ca13d42a6806902560acc0a2862b0236197423680850b2e12b40f084c1006e00bc10082750a7a10e4163830b03b60494171812702750c2e5828a4505722c3a13ac119011217ac0598679043e13d4159818f016a003c08d808509ca165c0f0802f058219340a284cd0c5611b425684c10cba0dbc13a82c705c60c2c17d888685c7048c51e42c792fa253415c897484eb1f443e785c90fa5076e20e8715083e1f2209dc9a907ce0fa4521412b899a051431584bb08da12b2089c41907dd01a61a880bf0112087c2a684ed09ca019c08c85eb016619e42f2818f016a003c1c7857b00d20dbc08d854480d3044c29f849500d204ea05fc24700cf0d441b183710fde086c2f5821900ce1394004812b168e02fa095c09d025608f412489c313d209d44ce412b82562a8c57d8275143504ae11d89c704da282205fc0bf02ce04ac04e4167949629cc13a8a0c8257090c4d5826d137902fe5388a5304d62842038c7310b8a1cb200ec2810c21003e0b380bf00e20d34007801d108a053205fc2e300e202fc2f083b106e604ac257808503b60b1c37d86f30d861bb425a853706f904ae171812b017e0ddc2e786a486ef05dc1e7437392a601c2171c88100e1059e05f81670b861baa0b3c5d1017d01c605f807102ce173c36b41678c8e04ac03887870d4205bc354412b825601c416381670bce1b5a0b3c2c7017e0f3c0b3812b0e8a0544007801d09762cb20b3c12b099a044c0b382e309260dca171c12b02ce1de416380bf0dca172c381416782560b1c03886d7097613c408984cd09261e0427d85a709a6051408984cd09261e0400d801702d2059c1bb82e30176038c346437386e623aa163c5cf017d04ae16380bf82561dbc05f412b87fe04ac26a80be8257178403886db017e04ac37f86b300e21b6c0b9817f0d761ba41b5836f0c5611ac39e84fb09d2163c37e86d30d66151441a80f905f628f2095c6b30dea0f640a584bb120210cc3a286cb0dde232437e855b0766105c243839b089219fc31f83ca817f01c436d80bf110204aa05fc0bf0d661a9c0bd86e8825702fc35986a702fa1bfa05fc6a7017e1aec3c381770dfd02fe03886db0036005c39580bf017501c6038812b07ff1bfc1cac5c50e0904ae3c380710d6601c42fd8647025501c60388321072a01d43a280a7001e00741ff810902990ffe27d84e90b1e003c27b801b06a2087c2b38b470a6202721e7c5c30e050e562e185cf0f0e1c0a163c5c30d7901d62e185cf0e0501c603880750c8e12ec19084f709f616e41ff85d10f2d04ae353816f0d7501d603880750b9a1bfa03ac5d5058d01c62f08395001e13c427480170dd204ac35f843f0d4601c436e80750a7e106c29b8053131e2634307842d080a1ab2038c43f0256183c1ca800f072e005c248843109b601c41e7443f8b9a191c372412b887e1a8c2f0839502561b7438586e50c5a1dbc36f462d886e0e5427d84e907c6105c0ca86ad0b1e2c6a25bc697090612da21fc3210c1e10fc0b787870d5510fe25d84c9001e10fc00b86b50f1d183e2e686e48b6716cc5358a5d045226da1dbc153076d050e25a843b073611f40a18655088d17ee19085e789ee13ec2dc84bb07fd1236321836083c312340f082b9057e2a022f0c6f70b861be22edc1f70c6d019603280ea8b6716cc11d822f156d16ce4f0822513a10a7e2a6829e8b43168433988e68b4317442e788c08b2b16542d085ab150208ec4fa45a1952608ec503459595f216ac57243cb82460f2a2b4c24d065a1e122a0c1f30bcd14a625d888a8a4725ac242c0d112890d8e242878706c5135e4ee89b3044a27321b1c485080a0d8c1b8814509761b34445846b0b6e14a40ac440787660e6c1ec83610bc2101a242c37105da0dc4230c62d10f50d8e1b883630c8e21e41b883630c8e170c43d404d89860132204c161010901361d9843b07361764230863d0b2a01321b1c37105db173c2e2887c838f0d3424c41a5838e2b8205fc11305d9) (ReplayFast.packedGroup 6 0x1cc0548221011f023c2c18097044e04ec201829d052e1214017812f072216dc0a68131074904ee26484bb0d9a118c1c2815d095604ea067c4850805023e2928577032a1904201829d011e033c0de81e3133e037450f40e18342285c1308a14811f15dc113807d003a02240e38713011d02a6039825d031604140cb858301c210a41c8838d001e02141888161097e0fe4054826b86f21cd43d4820b09f20506271857081c3041412e80730282104c11080e108050996143838a84430a241c641e3819209ac4e24141820a09740a08072834309942d34141832e160c2098403012e03862e68484812f17bc0e3801d044d023e4c080dd127901f607080d713ed01ce12e810504ea191c25d87870bae01cc03c81950b0601f4047848505a5023e144831f03c60e04167407d84ea041412e84bb0bae01cc0ca8583084e1e1c3238079168a13241138553011e15c427184ef03420bc400e82210282121403e88fb126624c4497809711d10bc613a84bb11c20d3a167c82f0b8620c20cac525092501ce12e8105044e09d425d85d70f0e191c167801d032a160c1698485005e01cc009849102990b4e13a81ab0ba20bc20d5c75b0b861d620cac01d0bae2d14292857703ee07d40ca84d3090a119c07d81ab04fe15bc1c087550ea618343a841ab803a154c18781aa859f23fc13a427b84fe0e320e9c2d31145033e067898101a625120d6c5530a5e09ea082c10504ba15ec0d1819783ea0e42082c57f020a10b413a410584ba15ec0cb810503ea09d43c3831e820b15ec287857f15da2b7c13a864708621e1c5a28ae70c5e14fc03c851f0a5625ac54f81d305fe0b3c0d686010c72277c1f481050f160144393462f8afe09d42188b4515ce1e1c323857b15da07dc4b589df07d209342e385c3115e1d6402887c2806f00dc200419784ba15ec287819703ea11320cbc57f032e10b4316c39104e914f64fe826d138912de0f48390832f065c2bd4279811209e2097c12f0721118644788ac8347068c0a6419784ba143c0cb844d91c2053212dc7290e2201543ae4003927a03740014197832e0972113c25b044e02720cbc1f50a7a0e440cb4403889a1f1a0cbcb450806065c04e8275096e164c4ff82431631100e13a838789761e1c0a6815d080a051c084438187020e1a176c7870c8201e20f3c1e7039e2ab214ec2ed08c107963c885c50f2900064b1898512b6098414e86170c2614b4201800081e303c43ee41e383ca260c0f18b0a83cb079c0f28976890b037c242427784ee0e32314c1ef072109e613c893e819f03840678a1e84bb091412e809c8b73088c2a845558a2a1534280c24f0acd13c611180aa812f14041f480968927143c29f441388260e42026c47d00990f7659282c686af22a444a835710f5013e027877f00a61dda027c04f09250f562aa85b8828305042a9808d0c690ebe11d84f08733135c363803302710dce4b58ae907862b9a036c06d07a90c060048300836306c41cc430187ba0eba128c24306e504161f48300815b09440564057891e0412011c02300ad187e135861e80c71dbc031461d8a221b12178c43703bd06ce2178b40824b0f64092411f823e06cc178461b8af203aa1cbc00f08520e5a092c4170ce90416082812484f709ec2b8440788fa105c2034157801e055a1c3c3871611068610e80090341184612887ee8c1f24543d64561838a2a122afc55f0ac1175646985c311a117260178848833f00bc0cf459f821a167c417882d0b9220c22cfc5d50b9620fa11cc7d70b3e08e411d89fe8b3f167c57846078c1e181c11e87c08c1f0adc2834607936229941218a7888f70c5c34e445f88f6117a2fdc1db0bce0e7a2f5c62f0c5203922f3c2b70a6108ce2f38a0b045624e44e189e313ca08cc40b45e7845208dc57e43e184d608341f042d58072148416a45e192c62b3c2efc3cf1531104649e89fd079e27121ccc23f05150e5e1cb83990822003a1b2c3650fe61fe41ad88188b9b07cc1c845c1811203a2163c4b1058d05060c7823f028109062bf85250b0508fe2b7800f0d2508ce49c89c303ae2792113c233048208fc1148226847f0904566823f13ad090612082430456273a2d3c26b15310f5e287851507ad16963638377805e03920b6c02f015502c6058816c84630ddc11845a1845228da2c7c243156115a65638a2f05722b0a2aecabf13b2155e1218ad68a8308ac5054441888208a411b8a348883269411589a6877b086c10c84e50c350e9e055837d874e0df203dc3bd00f508c6220823104921db2118c9af04622722298c9bf0452298a27dc4fb11e214c411e8923056e24a2298c91d056e246a27dc67709f6149e4868243120d13ee15b8249124513de293853e858b13dc1628a33057e2b62162c2c5056e28c227bca670b82289a256c4ad13c113c61218a7e89d323e4484823b1239136e27284e70cc2087a26bc02f0d8d12be15782ad09ea006410f412b87b204aa256ca01047a26da249c0510fc512462028787021111b6090831c8893018409c405d862e017409c444186ee29c455e822f13cd0c0e34a8303088205f40b7880688831a540bd8302887f0cac21cc33111090e7e5728add056e29d2181c695060605fc0b8871e86071d5c0b9871c86031414014839e85ff0bfc3c483010f250bfe17f8821060620ba17fc2ff0602)))) (q (q (q (ReplayFast.packedGroup 6 0xc401d8003005500ee13a80010c5200c600e8043080500a62768566803b09d4000801d00520e440ef85ea805300a400e800100e6102c0154029803a00040398029005709dc2114029849e108c1bb8848803b18b400e8000804f12dc000401d83de0392001c19f00e50006038807304ea00042ba802900060e440f980ea800701cc0008275000601c401385650ae607fc12a81fd050200740448085071a132c19a83370a9d00a6039800104ea01c42ba840300fa17340138073000215d413a8003080601f401e82550502007404480b6804f01c40e1807300061594111827506f600042ba857300b6100c06580e700de00c4013824f03e6038414e802b054604bc30b86130c2a0aa413180291442285450f85210a060f0429d4029805201fc1f28ac901062aaa015ca1915d62ad457385030075009e01382a3025e185c2fe802b149e2a1c1f08a0e80b7016c06480b8816f071c05b407180e6000c2b180010ae6189c226815c800701cc001816d00e1032e4ef89c501b227e2038c09d00e600042ba822d0bca03a413a807100e600042b981fd010a0c5c04e822d000615d42a580cb097a03340d2821d07f60e8c04640cd8002027413d822c80e301cc000857301b9000e04e827506f601cc00085750ae6152c06985150006159c1f180710402100c0428859168e154422284bd07a2179401083fb067210342b8825f019a0dcc07181ad159208a44fb40e3959608a44fc40cd819a038c15086170a5a20741ce897f1552061458a40e3819a2a7c4ef8aeb070625aa038c0730002152c06985150ace15d42b98003019a252403840d3800201cc2b981ff019a189a02dc05b133d032e04e80790acd02e650c80cb15d101e6288823880b7277c06989f6800301cc000807900b602e42c0842f0aa902e603c8581000201cc02d824f0a2a15342b3842507ee093c28a87330416001c004851b10fe038c05c815102bd038e148833502bd016e03c80730002153402d85650b0210bc21580e303fe07f413a8317039e0236008885680b701e4000818f01c607fc0fe808d072e016c2048274811b0234111807901c607fc2018275000201cc1c68115027e022413e865906d61c4a09fc0db0329045613a837b027e277c29e827d053902360718079000201cc2a685670a22139c0fe8275062e0c441c6865f0012006404682b105e60aea071c07901bb057431340d987c2267a03cc00100f2036403982bd049e15342bc807d04ea100c42c80890cbe0e2c0fa85a281b301cc00080790a9a142c280407984ea03640e88078804f29a40718a1915ce009c01585f100fd032606e80c9143d01e6039857901b201e42b283ad0c4e05840f1818707ca134408a413f93be27f44e281610c3e267a03cc27501b20744039857904ea000403c85c1027d068e1b3836d043504fe2a681ce80f301cc0d1827501b20004260853300f21d1c0a640798a9a131403c865f0a3604fc2fc8290834701cc2858b3f000105864ef89c5038a26d206cc0730af201f4075840280fb058406c8ae900fa260206cc0d901ba25aa0b0c9df00fa24f2066c1b9019a2a7a071cae707ca2ba2066c1b903ce256a000c27506f6108c06680c3041a07ac2c080e3086a10bc5a281f7038606f40ee81610546000430b852d03462abc5678b1704c206120eeca9f156a2bbc4b58aeb03ba10ca0fbc0730a2a11320f5c0cd00e6108c28a861b03ee11320d1c2670bbd05860f582a10c2e14b420882290bc1033613a8423044217341108275080603340fc829d0346035c0b042218846088431384030b9206e4302895b01ae2a7a110c073084615e420185db0007000c4b589df01b22ba20f5c1eb034608a411041bd93be06f44e24221953209b4567420d81c20a3414e41f985160dc41c8831703a507ae54f8ab504e62bba0f1cae90ac22aaa0aec15d153e15f457541df85c20e320eecae7078a2baa0e8c1f90721073e32f838c8087010c29141bd8a7a083449e83cf13f903360de896a808712140668a18807f00fc02140e181c209c20dec0d513bd06e620d81d1039e260a0d6c1ad037105864b18161130906ee393883300a21e2a0dcc3c712fd06b61e083c31305068e4fe89c504e6273a0cbc1b903760044342416184e6256a08ac8d70b862352082c11500f102a60d5808f8ba2077a01dcadf071616ac142803b153d01ce047807304ba113428c8af0811f01cc5768105011e097c13a816115d6160c05481a3153e065c1c88913085e07cc5a2896b106e2b9a0cbc22704ea02a40cb8402834707ac0f48264832f09fc140838b143207cc4b580c513bd05860cb8274811f01cc082827502c2065c2c1825d011e0e341c88429010a0c4400784bf07f209aa047c1970806160c113808f0341065e0cb825c8343277c0cac0c7143105860c5818f04ad000e03e800282bb05740e281d1150d057652781dd15590506111821a82771544175412f962a287416f8aa8819f133429c4097859616da039c073020a033c113827b012d033e26083db044e06b42a98097014e15c414e8241085e023c20181e301b6267a054c27b04ad025e0538274811f17bc0e3801c80e7097408280730152023c1c681a30b0610a4113844d0aa609fc0a0408f815201cc12e8105011e025c06782ed08060e440e680d11445033e06787870e7e0e4204bc10504ba) (ReplayFast.packedGroup 6 0x3607880e30712062c0718027013a063c0068191069a117c00b82a505fa1b6207ac18f031606340c885b308be0b445258a49045226aa078c0e301e20e24013809d09fa063c0c5800d09d606442c8839f08be179c00b40f181c6005407886cf0b9e1b42078c0e3002a009c04e84fd031e062c2758191036e0c441898591069a0dbc22f80f10b9e1abc0b986b881e3063c0c586d50d82064c547832514c5038e0c7818b004e107a070c40b044d034e007802700fa00a2065c201103e07ea03ac00f08f601ac07e810112d9003e007852900ea173c1ca407580ea1bfa04fc145013e003c08d407d898210bc4a4830100b2103c03e40c7802a1a3a061c3dd0c9d02f625d80150a6502be024828e80f7154403d4049815e055a013c0270d9100ae1ab835b06ba21da013c351004e00ac174808480570d44013836f00560c743c380f10087032c0694027804e010c1a8802b0c8e03c4087804880870d4418b80430719012607187fa80871f6c1a8802b0262030a013c02700920c441a8802b018e12ec44582ed071a0db405e80e101ce0d1402140e781ea1cba070c8290b8620aa063c02700920c443134049818e021418b804901ce10143104049818e021418b83510056039c20280e102de0122063c02700560c743c380c70fce173c3f240c7818e208c3fa883c818f05dc0634027804e0d44323802b01f20c4c0898115819a1882089c64701e2043e06981730b9e1ed207cc02703860c741a887db038600ac09880c3071903862638000804f03840e1835101f20e34087831d06da044c2e18027022a1c82013c1c3022a100c3b284bb111619042028769004e1d82089c1c30226045439141138386044c08ac345000212ec44582ed017a010a089c4030ece12ec4458641080a1dac3b18027804e03ea087c78701e10126024877081cf133c2e788a281c3038401580e70b861d3c0b787fc81c300ac07084bb111619043c380a70f5e1eac30787b5080a1eb41d9853707ea1ec2070c02b01a6173c07040f98aca081417540f58b861cc2078c3450001039e3a6816f0ff5038e2e787f881c312843a640df8e1a1c4425c870e81b316ec4cc40d38d0e229a052c0d9112501263a5871f02b61d02015c85d01be034c1a580e306960384069802b00920d2c0a5885b0c4e1ea424d87db01ea1ecc17b831d024217cc22580fd025a04c409a80e511d60294310829d01ce16bc2e1889311aa232c17c88dc809305941b3802b01a60d2c0a6862708da188407a82f7053a039c18e83b1026a164c14e84030b860a5c4498921123e069c0248aa481cf1f7c44a88e70762167416b88e30bba188a071c21306d20cf41a7896f00660952015c02b01bf0dbc3bc80de80570d2c01580e186ce0e3206fc0d3063903760b980cc8057034c06e831d0f5212fc24e849b0fb60d2c3d9814b10b6034c2f9844b025a04c409a80fd12de039410a88eb081e029402384770b3603242e785c5119e206c47288d90056237a06ec0cd02ee100a06cc5c31129034e3ea8084819b173c44840cb899e1a1c0cd40c98b9e171444b403186e200c2063c5cf0e5d030e0ce80e48183133c2e780f08163090c058406f860e01ba036c49500d902e600a814c816f075c16a40b1846a0942046c1d70705020e2d6853080ff08b443f824480cb10d4032894a80e706043b14067848601ca032c43500c9013610b80668057043c026401d87b20ecc20b85d90c8a0faa00ac341014e0054015801d06a2101404e807f0c8e1dd203fc7870c8e1d9438b80fb096216bc446402b802a029c0158787097619041a884d9080a105404e864701f6222c2e187670e321d8c3b5855b01f204aa015c0150039009e1ec8142803b191c0544015880a1e1c0158027014e0d341a8807f013a025400e87d9002a204a00ec0950ab612ec26c84150c82020c00a816f07e2202200ac6cd08d6190425d80c306de0054315854506c60a5400e408387e21f2a00ec01d025224e203fc7d10baa227c0c1888706de2032015c78700fe009c1a085c3010612ec1a68351096a229443785b10ab6222c2de802b11b5020e2e1807f004e11fc25d864106a2136404e8415012a156c1f887cd01f2222c33d83d9118901fe053807f0b8605bc3e9407f814e175401385c3101e1f4c1b7834d1112060c45040278f0e101403f80a7010622ec32088af0f86120402884bb004e222c45b408380fe020c2e187c4810701fc20280a7010612ec2eb84890b8622f445885e300a20e6c32d864306c2222c45c40838b86093203fc17b0b8e17443f040038966000a03ec61900fa12a4003829880fb1864254863b001a0a62039c24914d501c647a822f1209005e1d381da802b051400a80170a9100560a28549011a001c00a803d012d01be22b830480b7016c35b875e80b7037c06880db126900ee00e80db01be24ea018c1190161009e45988af1176009c06384068057180c0894027896217fa00ec96901aa2772001c4b50ba9000613a8001000600741c883ef07190076000801d03de18b200ec2750056009c00e8001000601cc2118659093209e2015c027003a000c000807304ea108c022829f0cb2022416480c1085200ac0f88311041e1602015c8550619009e0138274803b09d4000800305060e32001c0030076007414e862708060a5c0d0402989c600a2001c2750002)) (q (ReplayFast.packedGroup 6 0x7fc0e4859e833b29d451b82bf15b9061e0c38a40833710640b6419987ee0fca0cbc2db05b20a2a0cac04b067d06360988302830f2a3c15f8b0283072a4458282bf14890606013808682530cb409440c381960562043c01504e901fe061866480c70ca40494047820e10f4031807f008e021a0b9c9650801050e2ae814315f905a6558812b046e276a05bc503078a02da0b3ca5f137208a4536415d8b26020a0adc22305cd0276111815c80f7088c03d4027804e0272014c2230051053e11181a28277088c26d41398446207a099c223077904a611184ae8243088c21c4117844610fa059c22301650446111887e821b088c0b441018446182207ec2230c3903d6111832281df088c0cc40e584460b02070c2230841036e111845c81a7088c45540cf84461fba066c2230815032e11184828193088c19940bf8446082a055c2230c99029611181a88147088c27c40a184462d1a04dc22306610266111809a812f088c2b340938446087a048c2230439019e1118352809b12b4033804c80030d24000408b8452036a018c0c10be9003e007803080cb003c0324087801e033a03fc00f012d01f6007855e80bb003c02e4075801e1fc2035c00f0c95018e007879a80c3003c0504059801e053a025c00f0b69012600784fe803f003c00f403d8092003c013809d001a0164025842f128e252401e863b0c32020c007800d0b26114c3d0404b8096009c2a883fd00bf009c006825300c6102a02cc02712a6193402c887f0d110166260895300960164051894680b3009c10c86110365012e4a98027013a216c0a4807f029a22ac09d40498c8e170c2e788d6808b0f64163839b0ab619f2009c013062e0112009c4d50026189a022c391001e012402c805f0022021c0068101020603f40358013004e02742f480e504320114065895f046201f40254049801e021c00680fd00d6009c04e840f0126012432683df0116145c2d282310ace0c8c27382b301e9012604380930896040c0098027009202ac0ad804b804e02ac04e8593021a01842ca4049801e021c006840f020201ac013809d009201d428b80890462012c1054075810e040c07e806b004e02744af82310436139427a82b30b2e03e2024c00f010e00342078153020203f40358027009201d42d280910206164c013809d01f204a42834093801e021c0068103089601f2043c00f029a112400683a1027201642f6802708f60e64035859303c201b426d80870e920b94013809d0242141a043c027003221fc09480ee80db009c041809c80d70d341c8404b801e139c271806b0d3a03f444c804b022e14d444e8517044e0554043404b801e1a7407e806b004e032c28b896d0381004e00983130386009c1cc8099071d010608785068027012c013809d00260104116406981920292030c0290125004e02580130386009c1a680e08097070c0138041009617cc363404b8082004c26a838d0386009c1b48197004e0274122851b053a0224149819301d215d40b34041869a004e26a8027013a004c02083890cba012c03084af0086064c03480a506ca0a9453b4069819a0324152835914ed0186025801300820e24013865d09aa02742d9804306ca03341ac80c88097004c0208389004e19740e1809d0aa21b1c034840b0332026c24f85a509ae001c27183d7037e1a4412f82330ab9010626a8027013a00041a18042802702fc0e185eb001a004c09c80e5020203f40244013801e070c01380bf0096004c0368399001a02740308041074213bc19c80d3055e03e2009c00f038600343198669000e004400985e8817f003c01381c3073202fc08884950cc6123c006809d026608c4285807d0acd04ce0e18399017e1254331848f0b2612bc10f808901ca04cc0f04111804e070c1cc80bf0c62003404e844b02e6044421785790e0e08c42c984af01f104460078663004e027407480eb014601842f4821f08860444118850b09ed05ce01381c307320034331821b02e6142c29f833908b2034a0b9c0270462027204cc4d50132164c1b68027013a0a740c9829314e905b6495890f056e24920b0c16111e105964fa82b713e10586114890682a3117c16281db056e0ae40a8415f8b4226a20aec09d06a608b20adc06b12b215e4101415791e6240c11d891682a3289411489a0828708dc4f540b18286054415c80b1145505462c789ca8287110411582370572276a06ac12301aa0b34121893681ab08ac11b8938811b1dec1148af3154625c457b826f01aa023206dcabd15a62b4454d896715aa036c4eb408d878a023209fc37d02560ae405a412f9622291c15c8b0682572b6c4f782291581036e06d83c504d2023205ac4411459013654684ad04762bca00dc34d004e0514123836f003602d40aa804c8253009c26d8b4d0243009c087809c8237126c253815881e70edc29388f081df009c26d84af013a03cc07782ab0cde165c2834113920a0cbc477410f821e08ec1248afc821f282c11e89ea81f30e7c30383af13e902ae12984df015503d62fd845e81e32a5c12189c081c71dec4e940838106189453a40b58c9a0ffc16080b4802f096404e400d801a038c37385cf002d038e2e98017801a005c37185c70e01005e00a818f03161ecc20f400d804e027427e818f03160634275819101e200342d9845f01ea0b442c885ad1549) (ReplayFast.packedGroup 6 0x108c005854d0792022c2a2401d804a02e4019801c804b009400684e309ce0142012c025080a12ec00a84d90b26023428e4025880a12ec2eb8015006a0ea4012405180fa002a024c4c102e500ee2ae814300761502022c12f008a090c0248ae4809706844964049946e0ae456e403b8452155a01cc11301e5001e04380210b26114421e8329002a003417b80270712001c1a6809f10be00e402680170242024c018808901ba0d94310831102c6189c0c988fc80730ca41618593087a1144013834d10be003404f80ff020e0e24010801500de00ec0908039015e074a01dc4a507f610bc0e94039801a144411f85890ada15ac024806f04a615d42b9830b0302013c22f8039069a054c0f6803b009603ac07480750b25012e0a98389002a00340e9800f06de027c0b5802d010a083c0e480e703ca05f420e403b89ba057201cc2530302013c2ba85730a220c2c00a856b00ce052c01c837505120a14074818d033d00e600680390ada01240ca4039801a0a2c01d833f009600e40da812d063100ee0cb865280530f340388225045223ba012c015070d00860818592800700540018772803b12440a380c6800702a401080270806190436680a7097602f4445800308f2122c3b287210ed21c5c3b080fb096a156c1cd810b00fe10ec2df801c80431e1c201400b801615340c78027004a00541a681cb015a00a40ad8097019e044428a851302760044004801900a20e2405983d500ba0674337808500760c4c31380310536064c201802100ca01da01dc187022200442a681bf06ca00ec070405d8012022400c801502aa2cd41dd810900ab0b8c009805c80a3002c012834d004e153404b813b0a2a02ac0ad80ad02ca05b40f081a107aa0eda012c027004a002c2a68079012d0096005854d0122009a005c00b004e00940a6800b804e0d340ad80510a2a094c00280cd0142040400580850566014e2b4815f008a08a456e82b915c9011602289f480a3009c0408082809f055c0b0822f044a23da022c9a9057227c201dc4d10aea060a010ca290246255a001c0150722025420280850c82029c00a86470a521e1c2cc82ed00aa013c20a8085004e000c01d802100a601441d581bb008a1e3201dc085004e156402f8053075600ec0dd405f804e0d244c3404f80aa191c202808505da1e1c25d80bd012a19040138015009e261c1a3838500bd013e02785c302de1f3202fc7f702de1eaa02ac027014e10143208085012a191c294878705da166420a80bd01ee03ec04d80b50ab215e405880f70a6e265c07d805504b61c3c02f83d9076612c41dc40b5804e029c3208405010a025432380bd0a521e1c07b8599082a03ec04d82ed002a02d429b802100aa037a05ac6410c8e02c62e18762813710ec38487250e521c9c38d839b0962042c2ad83b307b20ee42d4801c812b10142c940918a2a025a046c57904b900ae190802a807313cc01c40238b1a008a045c14f004d005e1188016810303f40c0406f81ea0602024c1910b16012200ec4c30039018e32d848d0cb6192432a85f7073612c41f680c50249017e07d870f07361c3201dc0950e8500e627784e3036100de2e38810804b089c069822c80470cec1ea402181b2261a002c0050b72164c01184dd002a0082011c5b90196164c3588465097e14641da8329102a0844011800505ee036c07787e91106045c0d7813f01fa0094033814b0cdd009617b813f005e00541b7805f0f4e0172011c02301b600240ea800505ee16e407785930652024c048832b0a12018c26e806e8047156400280cb0a3220540584021834600c2002c0210f6e162c0024021800e019c077808d03d200ec06d80090b72032c0ea832b0116026c18d4005800e03bc04681f503d200dc0e180db005e00842dc80b7034a05a43bd8005046e03c428283e9157625842908025078a0f9a002c0370b7206943bd8393031203bc04681f503d2070c06d802f0042032c05a8abd12e22a8c57b80ed01020f1401c85210a0606a40028023054e061410484e0816f02dc1218229035a035c4b340b7816e275c4a08a03138e281413083c50a06148430540b7845603c407189d5126e20dc08680b6813711a417a400781de023400380cb0cde0212046c087006e0df4031c0db00120d34031408b8d62164a01dc0070a1a164a01bc519006e13041948096806f030c003c0db005e002400385b901de128c254803703961edc0ad83fb0aea10bc21281a7002a00ec1c781e9051602ec02ec05b080500ee00a83890076100a01bc0db0016002407780cb0316069c02e81a701b6128c2548037024e00bc2dc80ef002a032c28c834d028a0ca404d837d03d20c440fa838903660d9404581a502d21dec060808d1579030611b80f107d20b3416887a28117022c125812b01aa0302095c12b138e0b44034408b8486022a0d9c06900860a940b4847313d906b6114877b15aa2a6c05b8966835303bc0e180db005e16e40d2897115ea2a8c57b80390cda140c1e28022834f052c03341a581b600bc49c80cb134a008400480ef0b72278c1c989e70a0a1edc27a85850b16276c0c482b901da27740fa81e913ca270c0d280390a42097c04889c90a8e081c33341a5839a16e449c883713c5068e17d80688343244415b892682cb0ad40c0839f150204d611d8164825b04b409a837e833f))) (q (q (ReplayFast.packedGroup 5 0x232c00085cb1159000e0bf87cc800300740018001004d00160a68003800600340c084f1005e001406680d3000e005400d80670012002c02980a506de25242018003030203342788005001200bc1c7805b06da1e9a006c18100060014003803a800700340018007001e052c00b8181013a2524005400f801e001c00a86190021003600a8275001a060400c8015010a100c2c986270326007a006c00d000e0054008c01304e900360068003001e00443388020802312fc01180570021008e0a48158804300540e94011887a11d41e9868b091e01ac23b400f8042021c005800312920064043800703020e242d9834d001e06040038015008604540ae840306be05dc0b781030fbd003e00c800f0712021a007c181000e005434f8119001e0d34156845f00860a94034400f80220062001c08700320034001802d001e0e2403080270262001c00a80170b66002c1f1834d007a0454018804306be226a007c019010e0e240138003005a04c4003800d002a0d342d980310806010c0be816f022a0dbc007802a8007005413a80070006004e00580168007001c00b83e300320e240138023000e0c2c16e85930b0e0c9c02785b300060c5c009813700ae0412001c01500620d343388043022a03740b7835f000600f44734023800e01b40434021800e005a00fc29b14e900660c08007002e008c00d80670a22002c00c81db06aa117c15b802102a6013c014800d002a164c1da82c31656150c227810701fe0664340801f02ce011c01f84d11292228c3d2811f0611008e003808280370d340434019800e005c0a8835501050046315865d023a0c6a004c00b0e6e0212003c181010e006c00581cb002a0d342608111003202240048159000e01541df400780360d3430880090396002c2608159000e04440448011002a116422a894708061a0c02d4009804a006c1a6811100121ccc044800b0a9a0054011885f073e04d4509894701a2100a012c01b00160d3408880090e66006405584c1039615341e580330616009432b847108de13a401a80150b2601a417d8031020604f201ac08b05dd00ce00d834d02220024399800b098215340cd8121009604a4045838e80370d34019801b071200d41b6827f025203e402281390af500d6064813301f100ce1a68593065210f425f80930282006432b8025000a13ec003811a80370d340198155071e006c0ec80a3017e0214049807b113a2cd200dc03300360d340558015009a043c01c80e5011200d40b18114806b28344cd8243142100ce1c7834d008216e40ec804908b60212012c09310be02ac18a401d803a009c20280150722021404c838d04ba) (ReplayFast.packedGroup 3 0x1a643278b250012178c202800c801f003c00a87870a520004008800f003705d4000400f802a02f42948037001d00060008014802f029c00a400180021662001c003002d000621b8000803311f403140038862000a008c16f002100060478000802f125c0014001800206aa00ac00104e9004e0008800802300043de400f8002200a006c0010f7d002e00087ba801300043e1400780022012002c0010ef9000e00680090006003c0034003801a0024039800d0de20024005880b000a0164001400f8f0e1f340b880bd101500362e38008801705e4004c00108c200043c387b9017a1ffc25d816f09b210dc3a84007919a)) (q (ReplayFast.packedGroup 1 0x2001c009001e005425d80030f0e02f40028487080a005c0098001000e12c41cd8019088d0026000816f002e000400780150976000c00d87870016) (ReplayFast.packedGroup 0 0x18009002a1e1c05e80010ba21e0a000c00302f6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15749 : (runProg 6 (evenMask 217) (s15749,get4 s15749 0) p15749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h26 h58 h62 h64 h70 h78 h88 h90 h120 h124 h126 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s15749 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z5269,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1040 u88 88),(R Z7012 u70 70),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R Z1994 u70 70),Z3500⟩,⟨⟨(R u1 Z200 1),(R Z5669 u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1190,(R Z7451 u58 58),Z1190,Z1190⟩,(R u43 Z2246 43),Z3830⟩,⟨⟨(R u78 Z496 78),Z6296,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1420,(R Z7703 u58 58),Z1420,Z1420⟩,(R u49 Z2523 49),(R Z4706 u127 127)⟩,⟨⟨(R u16 Z797 16),Z6850,(R u16 Z797 16),(R u16 Z797 16)⟩,(R u64 Z1634 64),(R (R u120 (R Z2891 u88 88) 120) u128 128),Z4932⟩⟩,⟨⟨⟨Z35,Z5353,Z35,Z35⟩,⟨Z1094,Z7140,Z1094,Z1094⟩,Z2064,Z3570⟩,⟨⟨Z328,(R Z5731 u127 127),Z328,Z328⟩,⟨(R Z1226 u56 56),(R Z7507 u88 88),(R Z1226 u56 56),(R Z1226 u56 56)⟩,(R u109 Z2316 109),Z4008⟩,⟨⟨Z565,(R (R Z6488 u58 58) u88 88),Z565,Z565⟩,Z1466,(R u49 Z2579 49),(R Z4781 u124 124)⟩,⟨⟨Z932,(R Z6902 u70 70),Z932,Z932⟩,Z1756,(R u43 Z3018 43),Z4992⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5416 u124 124) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1110,(R Z7270 u58 58),Z1110,Z1110⟩,(R u109 (R u107 Z2140 107) 109),Z3654⟩,⟨⟨Z352,(R Z5782 u127 127),Z352,Z352⟩,⟨(R u26 Z1318 26),Z7584,(R u26 Z1318 26),(R u26 Z1318 26)⟩,(R u109 (R u78 Z2364 78) 109),Z4294⟩,⟨⟨(R Z617 u80 80),(R Z6727 u70 70),(R Z617 u80 80),(R Z617 u80 80)⟩,Z1519,Z2681,Z4844⟩,⟨⟨Z988,(R Z6946 u70 70),Z988,Z988⟩,Z1849,Z3237,Z5016⟩⟩,⟨⟨⟨Z178,(R Z5478 u124 124),Z178,Z178⟩,⟨Z1149,Z7419,Z1149,Z1149⟩,(R u43 Z2225 43),Z3716⟩,⟨⟨Z372,(R Z5854 u124 124),Z372,Z372⟩,⟨Z1391,(R Z7647 u88 88),Z1391,Z1391⟩,(R u49 Z2505 49),Z4568⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z6806 u88 88),(R (R u78 (R Z723 u70 70) 78) u80 80),(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,Z1589,(R u120 Z2772 120),(R Z4873 u124 124)⟩,⟨⟨Z1005,(R (R Z6974 u70 70) u88 88),Z1005,Z1005⟩,Z1939,Z3325,(R (R Z5055 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5282 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R Z7031 u70 70),Z1046,Z1046⟩,Z2021,Z3506⟩,⟨⟨(R u65 Z232 65),(R Z5686 u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1194,Z7457,Z1194,Z1194⟩,(R u43 Z2252 43),Z3861⟩,⟨⟨(R Z509 u90 90),Z6312,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u26 Z1428 26),Z7733,(R u26 Z1428 26),(R u26 Z1428 26)⟩,(R u49 Z2532 49),Z4735⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z6857,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1652,(R u113 Z2924 113),Z4942⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5370 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1098,(R Z7200 u58 58),Z1098,Z1098⟩,(R u120 Z2085 120),Z3589⟩,⟨⟨Z332,(R Z5746 u127 127),Z332,Z332⟩,⟨Z1280,Z7532,Z1280,Z1280⟩,(R u109 Z2326 109),Z4080⟩,⟨⟨(R u16 Z582 16),Z6556,(R u16 Z582 16),(R u16 Z582 16)⟩,Z1493,(R u113 Z2604 113),Z4792⟩,⟨⟨Z958,(R (R Z6915 u58 58) u70 70),Z958,Z958⟩,Z1776,(R u64 Z3057 64),(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5425,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,Z7398,Z1114,Z1114⟩,Z2177,Z3675⟩,⟨⟨Z356,(R Z5806 u127 127),Z356,Z356⟩,⟨(R (R u26 Z1329 26) u58 58),Z7599,(R (R u26 Z1329 26) u58 58),(R (R u26 Z1329 26) u58 58)⟩,(R u109 (R u107 Z2409 107) 109),Z4352⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z6758,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,(R u62 (R u26 Z1537 26) 62),(R u49 Z2694 49),Z4853⟩,⟨⟨Z992,(R (R Z6959 u70 70) u88 88),Z992,Z992⟩,Z1858,(R u64 Z3270 64),Z5024⟩⟩,⟨⟨⟨Z182,(R Z5491 u124 124),Z182,Z182⟩,⟨Z1153,(R Z7425 u88 88),Z1153,Z1153⟩,(R u107 Z2229 107),Z3756⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z5994,(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1404,(R Z7654 u88 88),Z1404,Z1404⟩,(R u113 Z2509 113),(R Z4580 u124 124)⟩,⟨⟨(R Z773 u80 80),(R Z6819 u88 88),(R Z773 u80 80),(R Z773 u80 80)⟩,Z1600,Z2807,(R Z4886 u124 124)⟩,⟨⟨Z1017,(R (R Z6979 u70 70) u88 88),Z1017,Z1017⟩,Z1962,Z3351,Z5210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5297 u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1067,Z7078,Z1067,Z1067⟩,Z2043,Z3525⟩,⟨⟨(R Z244 u70 70),(R Z5697 u127 127),(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1199 u88 88),(R Z7477 u58 58),(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u107 Z2273 107),Z3873⟩,⟨⟨(R u107 Z542 107),(R Z6344 u58 58),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1444,(R Z7764 u58 58),Z1444,Z1444⟩,(R u113 Z2553 113),Z4744⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z6870,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R (R (R Z1677 u80 80) u88 88) u128 128),(R (R (R Z2994 u90 90) u124 124) u126 126),Z4947⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5381 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1102,(R Z7227 u88 88),Z1102,Z1102⟩,(R u120 Z2092 120),Z3596⟩,⟨⟨Z340,(R Z5760 u127 127),Z340,Z340⟩,⟨(R Z1304 u90 90),(R Z7567 u88 88),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2334 45),(R Z4111 u124 124)⟩,⟨⟨Z605,Z6582,Z605,Z605⟩,Z1500,(R u113 Z2616 113),(R Z4798 u127 127)⟩,⟨⟨Z969,(R Z6935 u70 70),Z969,Z969⟩,Z1782,(R u62 (R u45 Z3115 45) 62),Z5006⟩⟩,⟨⟨⟨Z159,(R Z5451 u124 124),Z159,Z159⟩,⟨Z1130,Z7406,Z1130,Z1130⟩,Z2200,Z3683⟩,⟨⟨(R u16 Z361 16),(R Z5825 u124 124),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1371,Z7608,Z1371,Z1371⟩,(R u64 (R u16 Z2455 16) 64),(R Z4502 u124 124)⟩,⟨⟨(R u109 Z660 109),(R Z6781 u88 88),(R u109 Z660 109),(R u109 Z660 109)⟩,(R u78 Z1559 78),(R u113 Z2719 113),Z4859⟩,⟨⟨Z996,(R Z6963 u70 70),Z996,Z996⟩,Z1886,(R u64 (R u62 Z3277 62) 64),(R Z5033 u124 124)⟩⟩,⟨⟨⟨Z188,(R Z5500 u124 124),Z188,Z188⟩,⟨Z1160,(R Z7430 u88 88),Z1160,Z1160⟩,(R u107 Z2237 107),Z3774⟩,⟨⟨(R u65 Z446 65),(R Z6044 u70 70),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1410,(R (R Z7658 u58 58) u88 88),Z1410,Z1410⟩,(R u113 Z2513 113),(R Z4618 u127 127)⟩,⟨⟨(R u16 Z783 16),(R Z6825 u88 88),(R u16 Z783 16),(R u16 Z783 16)⟩,Z1606,(R Z2839 u127 127),(R Z4895 u124 124)⟩,⟨⟨Z1024,(R (R Z6990 u58 58) u70 70),Z1024,Z1024⟩,Z1969,Z3375,Z5250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5306 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1089,(R Z7109 u88 88),Z1089,Z1089⟩,Z2053,Z3555⟩,⟨⟨Z270,Z5720,Z270,Z270⟩,⟨Z1209,Z7492,Z1209,Z1209⟩,(R u45 Z2312 45),Z3879⟩,⟨⟨(R u107 Z551 107),(R Z6442 u58 58),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1460 u90 90),(R Z7792 u58 58),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u113 Z2557 113),(R Z4750 u127 127)⟩,⟨⟨Z922,(R Z6879 u58 58),Z922,Z922⟩,(R u113 (R u65 Z1723 65) 113),(R (R (R Z2998 u90 90) u124 124) u126 126),Z4956⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5400 u124 124),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1106,(R Z7246 u58 58),Z1106,Z1106⟩,Z2097,Z3633⟩,⟨⟨Z348,(R Z5773 u127 127),Z348,Z348⟩,⟨(R u26 Z1310 26),(R Z7571 u88 88),(R u26 Z1310 26),(R u26 Z1310 26)⟩,(R u109 Z2357 109),(R Z4242 u124 124)⟩,⟨⟨(R Z612 u80 80),(R (R Z6719 u70 70) u88 88),(R Z612 u80 80),(R Z612 u80 80)⟩,Z1509,(R Z2650 u56 56),(R Z4810 u124 124)⟩,⟨⟨Z983,(R Z6940 u70 70),Z983,Z983⟩,Z1833,(R (R Z3153 u126 126) u127 127),Z5012⟩⟩,⟨⟨⟨Z172,Z5466,Z172,Z172⟩,⟨(R (R Z1144 u70 70) u88 88),Z7413,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,Z2204,Z3710⟩,⟨⟨Z366,(R (R Z5836 u124 124) u127 127),Z366,Z366⟩,⟨Z1387,(R Z7633 u88 88),Z1387,Z1387⟩,(R (R Z2485 u80 80) u128 128),(R Z4542 u124 124)⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),(R Z6794 u88 88),(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,Z1584,Z2734,(R Z4865 u124 124)⟩,⟨⟨Z1000,(R (R Z6969 u58 58) u70 70),Z1000,Z1000⟩,(R u45 Z1892 45),Z3319,(R Z5044 u124 124)⟩⟩,⟨⟨⟨Z192,(R Z5578 u124 124),Z192,Z192⟩,⟨Z1186,Z7440,Z1186,Z1186⟩,Z2242,Z3800⟩,⟨⟨(R u26 Z475 26),(R Z6064 u70 70),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨(R u26 Z1414 26),(R (R Z7680 u58 58) u88 88),(R u26 Z1414 26),(R u26 Z1414 26)⟩,(R u113 Z2517 113),(R Z4672 u127 127)⟩,⟨⟨(R u16 Z787 16),Z6842,(R u16 Z787 16),(R u16 Z787 16)⟩,(R Z1624 u127 127),(R u120 Z2878 120),Z4925⟩,⟨⟨Z1035,(R Z7004 u70 70),Z1035,Z1035⟩,Z1986,Z3439,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5270,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1041 u88 88),(R Z7018 u70 70),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R Z1995 u70 70),Z3501⟩,⟨⟨(R u1 Z206 1),(R Z5677 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1191,Z7454,Z1191,Z1191⟩,(R u43 Z2248 43),Z3854⟩,⟨⟨(R u78 Z498 78),Z6300,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1423,(R Z7710 u58 58),Z1423,Z1423⟩,(R u49 Z2525 49),(R Z4708 u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6851,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1636,(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z4934 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5358,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R Z7143 u58 58),Z1095,Z1095⟩,Z2076,Z3574⟩,⟨⟨Z329,(R Z5740 u124 124),Z329,Z329⟩,⟨(R Z1227 u56 56),(R Z7508 u88 88),(R Z1227 u56 56),(R Z1227 u56 56)⟩,(R u109 Z2317 109),Z4012⟩,⟨⟨(R u16 Z576 16),Z6520,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1471,(R u49 Z2588 49),(R Z4783 u127 127)⟩,⟨⟨(R Z933 u90 90),(R Z6904 u70 70),(R Z933 u90 90),(R Z933 u90 90)⟩,Z1768,(R u43 Z3019 43),Z4994⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5422,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1111,Z7272,Z1111,Z1111⟩,(R u109 (R u107 Z2141 107) 109),Z3656⟩,⟨⟨Z353,(R (R Z5787 u124 124) u127 127),Z353,Z353⟩,⟨(R u26 Z1319 26),(R Z7586 u58 58),(R u26 Z1319 26),(R u26 Z1319 26)⟩,(R u45 (R u43 Z2393 43) 45),Z4296⟩,⟨⟨(R u45 Z634 45),(R Z6736 u88 88),(R u45 Z634 45),(R u45 Z634 45)⟩,(R u26 Z1524 26),(R u49 Z2682 49),(R Z4846 u124 124)⟩,⟨⟨Z989,(R (R Z6947 u70 70) u88 88),Z989,Z989⟩,Z1850,(R u64 (R u62 Z3265 62) 64),(R Z5018 u124 124)⟩⟩,⟨⟨⟨Z179,(R Z5480 u127 127),Z179,Z179⟩,⟨Z1150,(R Z7421 u58 58),Z1150,Z1150⟩,(R u107 Z2226 107),Z3721⟩,⟨⟨Z386,(R Z5856 u127 127),Z386,Z386⟩,⟨Z1393,(R Z7648 u88 88),Z1393,Z1393⟩,(R u113 Z2506 113),Z4570⟩,⟨⟨(R u16 Z732 16),Z6809,(R u16 Z732 16),(R u16 Z732 16)⟩,Z1590,(R u120 Z2773 120),(R Z4875 u127 127)⟩,⟨⟨Z1006,(R (R Z6975 u70 70) u88 88),Z1006,Z1006⟩,Z1943,Z3326,Z5199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5284 u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1063,(R (R Z7032 u58 58) u70 70),Z1063,Z1063⟩,Z2032,Z3517⟩,⟨⟨(R u65 Z233 65),(R Z5690 u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1196 u88 88),(R Z7459 u58 58),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u107 Z2269 107),Z3864⟩,⟨⟨(R u43 Z519 43),Z6334,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u26 Z1429 26),Z7736,(R u26 Z1429 26),(R u26 Z1429 26)⟩,(R u113 Z2549 113),Z4741⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6863,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R (R Z1673 u88 88) u128 128),(R u113 Z2928 113),Z4944⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5372 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1099,(R Z7215 u88 88),Z1099,Z1099⟩,(R u120 Z2087 120),Z3591⟩,⟨⟨Z333,(R (R Z5751 u124 124) u127 127),Z333,Z333⟩,⟨Z1296,Z7533,Z1296,Z1296⟩,(R u109 Z2327 109),Z4084⟩,⟨⟨Z589,(R Z6562 u58 58),Z589,Z589⟩,Z1494,(R u113 Z2605 113),Z4793⟩,⟨⟨Z959,(R Z6932 u70 70),Z959,Z959⟩,Z1779,(R u64 Z3070 64),Z5003⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5426,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1115,(R Z7399 u88 88),Z1115,Z1115⟩,(R Z2178 u58 58),Z3677⟩,⟨⟨Z357,(R Z5808 u124 124),Z357,Z357⟩,⟨(R (R u26 Z1330 26) u58 58),Z7600,(R (R u26 Z1330 26) u58 58),(R (R u26 Z1330 26) u58 58)⟩,(R u109 (R u107 Z2419 107) 109),(R Z4360 u124 124)⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z6760,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,Z1547,(R u113 Z2708 113),Z4854⟩,⟨⟨Z993,(R Z6960 u70 70),Z993,Z993⟩,Z1859,(R u64 Z3271 64),(R Z5026 u124 124)⟩⟩,⟨⟨⟨Z184,(R Z5493 u127 127),Z184,Z184⟩,⟨Z1154,(R Z7426 u88 88),Z1154,Z1154⟩,(R u107 Z2230 107),Z3763⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z6006,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1407,(R Z7655 u88 88),Z1407,Z1407⟩,(R u113 Z2510 113),(R Z4588 u127 127)⟩,⟨⟨(R Z774 u80 80),(R Z6820 u88 88),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1601,(R u120 Z2817 120),(R Z4888 u127 127)⟩,⟨⟨Z1018,(R (R (R Z6980 u58 58) u70 70) u88 88),Z1018,Z1018⟩,Z1964,Z3357,(R Z5219 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5300 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,(R Z7080 u58 58),Z1070,Z1070⟩,Z2044,Z3545⟩,⟨⟨Z251,(R Z5699 u124 124),Z251,Z251⟩,⟨Z1202,(R Z7481 u58 58),Z1202,Z1202⟩,(R u107 Z2275 107),Z3875⟩,⟨⟨(R u107 Z545 107),(R Z6356 u88 88),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1445,Z7776,Z1445,Z1445⟩,(R u113 Z2554 113),Z4745⟩,⟨⟨(R u26 Z894 26),Z6871,(R u26 Z894 26),(R u26 Z894 26)⟩,(R u49 (R u1 Z1688 1) 49),(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z4949 u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5382,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,(R Z7228 u88 88),Z1103,Z1103⟩,Z2093,Z3613⟩,⟨⟨Z343,(R Z5765 u124 124),Z343,Z343⟩,⟨(R Z1305 u90 90),(R Z7568 u88 88),(R Z1305 u90 90),(R Z1305 u90 90)⟩,(R u62 (R u45 Z2335 45) 62),(R Z4112 u124 124)⟩,⟨⟨Z606,Z6586,Z606,Z606⟩,Z1503,(R u113 Z2617 113),Z4799⟩,⟨⟨Z970,(R Z6936 u70 70),Z970,Z970⟩,(R u43 Z1789 43),(R u45 Z3121 45),Z5007⟩⟩,⟨⟨⟨Z160,(R Z5461 u124 124),Z160,Z160⟩,⟨Z1139,Z7407,Z1139,Z1139⟩,Z2201,Z3684⟩,⟨⟨Z363,(R Z5827 u127 127),Z363,Z363⟩,⟨Z1381,Z7614,Z1381,Z1381⟩,(R Z2482 u128 128),(R Z4504 u124 124)⟩,⟨⟨(R u78 Z703 78),Z6787,(R u78 Z703 78),(R u78 Z703 78)⟩,(R (R Z1567 u90 90) u126 126),(R u113 Z2720 113),Z4860⟩,⟨⟨Z997,(R Z6964 u70 70),Z997,Z997⟩,Z1887,(R u64 (R u62 Z3280 62) 64),(R Z5035 u127 127)⟩⟩,⟨⟨⟨Z189,(R Z5502 u127 127),Z189,Z189⟩,⟨Z1161,(R Z7431 u88 88),Z1161,Z1161⟩,(R u107 Z2239 107),Z3794⟩,⟨⟨(R u65 Z449 65),(R Z6052 u70 70),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1411,(R Z7663 u88 88),Z1411,Z1411⟩,(R u113 Z2514 113),Z4632⟩,⟨⟨(R u16 Z784 16),Z6833,(R u16 Z784 16),(R u16 Z784 16)⟩,Z1610,(R u120 Z2867 120),(R Z4897 u127 127)⟩,⟨⟨Z1029,(R Z6997 u70 70),Z1029,Z1029⟩,Z1972,Z3378,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5311 u124 124) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1090,(R Z7114 u88 88),Z1090,Z1090⟩,Z2056,Z3559⟩,⟨⟨(R Z272 u14 14),(R Z5722 u124 124),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1213,Z7497,Z1213,Z1213⟩,(R u109 Z2313 109),Z3880⟩,⟨⟨(R u107 Z556 107),(R Z6452 u88 88),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1462 u90 90) u124 124),(R Z7821 u58 58),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,(R u113 Z2558 113),Z4768⟩,⟨⟨Z925,(R Z6886 u70 70),Z925,Z925⟩,Z1742,Z2999,Z4957⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5405 u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1107,Z7253,Z1107,Z1107⟩,(R u45 (R u43 Z2103 43) 45),Z3635⟩,⟨⟨Z349,(R Z5776 u124 124),Z349,Z349⟩,⟨(R u26 Z1312 26),(R Z7573 u88 88),(R u26 Z1312 26),(R u26 Z1312 26)⟩,(R u109 (R u78 Z2359 78) 109),(R Z4244 u124 124)⟩,⟨⟨(R Z613 u80 80),(R Z6721 u70 70),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1510,(R Z2651 u56 56),(R Z4812 u127 127)⟩,⟨⟨Z984,(R Z6942 u70 70),Z984,Z984⟩,Z1840,(R u64 (R u62 Z3173 62) 64),Z5013⟩⟩,⟨⟨⟨Z173,Z5467,Z173,Z173⟩,⟨(R (R Z1145 u70 70) u88 88),Z7414,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,Z2206,Z3712⟩,⟨⟨(R u16 Z367 16),(R Z5842 u127 127),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1388,(R Z7639 u88 88),Z1388,Z1388⟩,(R (R Z2486 u80 80) u128 128),(R Z4544 u124 124)⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z6797,(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,Z1585,(R u62 Z2754 62),(R Z4867 u127 127)⟩,⟨⟨Z1001,(R (R Z6971 u70 70) u88 88),Z1001,Z1001⟩,(R u109 Z1918 109),Z3320,(R Z5046 u127 127)⟩⟩,⟨⟨⟨Z193,(R Z5580 u127 127),Z193,Z193⟩,⟨Z1187,(R Z7442 u58 58),Z1187,Z1187⟩,(R u43 Z2243 43),Z3810⟩,⟨⟨(R u26 Z479 26),(R Z6066 u70 70),(R u26 Z479 26),(R u26 Z479 26)⟩,⟨(R u26 Z1416 26),(R Z7682 u88 88),(R u26 Z1416 26),(R u26 Z1416 26)⟩,(R u113 Z2518 113),Z4676⟩,⟨⟨(R u16 Z794 16),Z6844,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1625,(R (R u120 (R Z2888 u88 88) 120) u128 128),Z4926⟩,⟨⟨(R Z1036 u88 88),(R Z7005 u70 70),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R Z1991 u70 70),Z3465,(R Z5265 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5271,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,(R Z7027 u70 70),Z1042,Z1042⟩,Z2017,Z3503⟩,⟨⟨(R u1 Z207 1),(R Z5679 u127 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1192,Z7455,Z1192,Z1192⟩,(R u43 Z2250 43),Z3858⟩,⟨⟨Z500,(R Z6302 u88 88),Z500,Z500⟩,⟨(R u26 Z1425 26),(R Z7721 u58 58),(R u26 Z1425 26),(R u26 Z1425 26)⟩,(R u49 Z2528 49),(R (R Z4728 u124 124) u127 127)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6853,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u16 Z1639 16),Z2893,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5360 u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1096,Z7189,Z1096,Z1096⟩,(R u120 Z2078 120),Z3575⟩,⟨⟨Z330,(R Z5742 u127 127),Z330,Z330⟩,⟨(R u26 Z1255 26),(R (R Z7510 u58 58) u88 88),(R u26 Z1255 26),(R u26 Z1255 26)⟩,(R u109 Z2319 109),Z4032⟩,⟨⟨(R u16 Z577 16),(R Z6526 u58 58),(R u16 Z577 16),(R u16 Z577 16)⟩,Z1477,(R u113 Z2602 113),Z4790⟩,⟨⟨(R Z934 u90 90),(R (R Z6905 u70 70) u88 88),(R Z934 u90 90),(R Z934 u90 90)⟩,Z1772,(R u107 Z3045 107),Z4997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5423,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1112,(R Z7281 u58 58),Z1112,Z1112⟩,Z2155,Z3671⟩,⟨⟨Z354,(R Z5801 u127 127),Z354,Z354⟩,⟨(R u26 Z1321 26),Z7593,(R u26 Z1321 26),(R u26 Z1321 26)⟩,(R u45 (R u43 Z2394 43) 45),Z4337⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z6739,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,(R u62 (R u26 Z1526 26) 62),(R u49 Z2687 49),(R Z4848 u127 127)⟩,⟨⟨Z990,(R Z6950 u70 70),Z990,Z990⟩,Z1853,(R u64 (R u62 Z3267 62) 64),(R Z5020 u127 127)⟩⟩,⟨⟨⟨Z180,(R Z5485 u124 124),Z180,Z180⟩,⟨Z1151,(R Z7423 u88 88),Z1151,Z1151⟩,(R u107 Z2227 107),Z3733⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R (R Z5861 u124 124) u127 127),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1397,(R (R Z7650 u58 58) u88 88),Z1397,Z1397⟩,(R u113 Z2507 113),Z4572⟩,⟨⟨Z750,Z6812,Z750,Z750⟩,Z1591,(R u120 Z2776 120),(R Z4880 u124 124)⟩,⟨⟨Z1007,(R (R Z6977 u70 70) u88 88),Z1007,Z1007⟩,Z1956,Z3328,Z5203⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5289 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1064,(R Z7070 u88 88),Z1064,Z1064⟩,Z2038,Z3519⟩,⟨⟨(R u65 Z237 65),(R Z5692 u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1197 u88 88),Z7464,(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u107 Z2270 107),Z3866⟩,⟨⟨(R u43 Z522 43),Z6336,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1431,(R Z7739 u58 58),Z1431,Z1431⟩,(R u113 Z2551 113),Z4742⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6864,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R (R Z1675 u80 80) u88 88) u128 128),(R u113 Z2937 113),Z4945⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5377,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1100,Z7223,Z1100,Z1100⟩,(R u120 Z2089 120),Z3593⟩,⟨⟨Z334,Z5756,Z334,Z334⟩,⟨(R Z1301 u90 90),Z7534,(R Z1301 u90 90),(R Z1301 u90 90)⟩,(R u109 Z2328 109),(R Z4109 u124 124)⟩,⟨⟨Z594,(R Z6564 u58 58),Z594,Z594⟩,Z1497,(R u113 Z2613 113),Z4794⟩,⟨⟨Z960,(R Z6933 u70 70),Z960,Z960⟩,Z1780,(R Z3076 u58 58),Z5004⟩⟩,⟨⟨⟨Z141,(R Z5428 u124 124),Z141,Z141⟩,⟨Z1126,Z7401,Z1126,Z1126⟩,(R Z2179 u58 58),Z3680⟩,⟨⟨(R u16 Z358 16),(R Z5810 u127 127),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R u26 Z1333 26) u58 58),Z7601,(R (R u26 Z1333 26) u58 58),(R (R u26 Z1333 26) u58 58)⟩,(R u109 (R u107 Z2421 107) 109),Z4384⟩,⟨⟨(R u109 Z657 109),(R Z6762 u58 58),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u78 Z1548 78),(R u113 Z2714 113),(R Z4856 u124 124)⟩,⟨⟨Z994,(R Z6961 u70 70),Z994,Z994⟩,Z1879,(R u64 Z3274 64),(R Z5028 u127 127)⟩⟩,⟨⟨⟨Z185,(R Z5496 u124 124),Z185,Z185⟩,⟨Z1155,(R Z7428 u88 88),Z1155,Z1155⟩,(R u107 Z2234 107),Z3769⟩,⟨⟨(R u1 Z414 1),Z6008,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1408,(R Z7656 u88 88),Z1408,Z1408⟩,(R u113 Z2511 113),Z4604⟩,⟨⟨(R Z775 u80 80),(R Z6823 u88 88),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1603,(R u120 Z2820 120),(R Z4891 u124 124)⟩,⟨⟨Z1019,(R Z6984 u70 70),Z1019,Z1019⟩,Z1965,Z3372,(R Z5221 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5302 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z7086,Z1076,Z1076⟩,Z2049,Z3546⟩,⟨⟨Z263,(R Z5701 u127 127),Z263,Z263⟩,⟨Z1204,(R Z7484 u58 58),Z1204,Z1204⟩,(R u107 Z2277 107),Z3876⟩,⟨⟨(R u107 Z547 107),Z6364,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1447,Z7777,Z1447,Z1447⟩,(R u113 Z2555 113),Z4746⟩,⟨⟨Z906,(R Z6872 u58 58),Z906,Z906⟩,(R u113 (R u65 Z1714 65) 113),(R (R Z2996 u90 90) u124 124),(R Z4951 u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5384,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1104,(R Z7234 u88 88),Z1104,Z1104⟩,(R u120 Z2094 120),Z3620⟩,⟨⟨Z346,(R Z5767 u127 127),Z346,Z346⟩,⟨(R u26 Z1308 26),(R Z7569 u88 88),(R u26 Z1308 26),(R u26 Z1308 26)⟩,(R u62 (R u45 Z2337 45) 62),Z4214⟩,⟨⟨Z607,(R Z6713 u70 70),Z607,Z607⟩,Z1506,Z2628,Z4803⟩,⟨⟨Z980,(R Z6937 u70 70),Z980,Z980⟩,(R u107 Z1815 107),(R u109 Z3150 109),(R Z5009 u124 124)⟩⟩,⟨⟨⟨Z161,Z5464,Z161,Z161⟩,⟨(R (R Z1142 u70 70) u88 88),(R Z7411 u88 88),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,Z2202,Z3707⟩,⟨⟨(R u16 Z364 16),(R Z5829 u124 124),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1383,Z7623,Z1383,Z1383⟩,(R Z2483 u80 80),Z4534⟩,⟨⟨(R u78 Z716 78),Z6788,(R u78 Z716 78),(R u78 Z716 78)⟩,Z1572,(R u113 Z2725 113),Z4861⟩,⟨⟨Z998,(R Z6966 u70 70),Z998,Z998⟩,Z1888,(R u64 Z3283 64),Z5036⟩⟩,⟨⟨⟨Z190,(R (R Z5507 u124 124) u127 127),Z190,Z190⟩,⟨Z1167,(R (R Z7432 u58 58) u88 88),Z1167,Z1167⟩,(R u107 Z2240 107),Z3795⟩,⟨⟨Z459,(R (R Z6054 u70 70) u88 88),Z459,Z459⟩,⟨Z1412,(R Z7669 u88 88),Z1412,Z1412⟩,(R u113 Z2515 113),(R Z4640 u124 124)⟩,⟨⟨(R u16 Z785 16),(R Z6837 u58 58),(R u16 Z785 16),(R u16 Z785 16)⟩,Z1612,(R u120 Z2869 120),(R (R Z4902 u124 124) u127 127)⟩,⟨⟨Z1030,(R (R Z6999 u58 58) u70 70),Z1030,Z1030⟩,Z1975,Z3432,(R Z5255 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5319,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,Z7138,Z1091,Z1091⟩,Z2060,Z3566⟩,⟨⟨Z300,(R Z5724 u127 127),Z300,Z300⟩,⟨(R Z1223 u56 56),(R Z7502 u88 88),(R Z1223 u56 56),(R Z1223 u56 56)⟩,(R u109 Z2314 109),Z3881⟩,⟨⟨(R u107 Z557 107),(R Z6456 u88 88),(R u107 Z557 107),(R u107 Z557 107)⟩,(R (R Z1463 u90 90) u124 124),Z2574,Z4774⟩,⟨⟨(R Z930 u90 90),(R (R Z6889 u70 70) u88 88),(R Z930 u90 90),(R Z930 u90 90)⟩,Z1753,(R u43 Z3009 43),(R Z4963 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5409 u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R Z7255 u58 58),Z1108,Z1108⟩,(R u109 (R u107 Z2129 107) 109),Z3652⟩,⟨⟨Z350,(R Z5778 u127 127),Z350,Z350⟩,⟨(R u26 Z1313 26),(R Z7574 u88 88),(R u26 Z1313 26),(R u26 Z1313 26)⟩,(R u109 Z2360 109),(R Z4252 u127 127)⟩,⟨⟨(R Z614 u80 80),(R Z6722 u70 70),(R Z614 u80 80),(R Z614 u80 80)⟩,Z1516,(R u120 Z2673 120),Z4840⟩,⟨⟨Z985,(R Z6943 u70 70),Z985,Z985⟩,Z1841,(R u62 (R Z3183 u58 58) 62),Z5014⟩⟩,⟨⟨⟨Z175,Z5468,Z175,Z175⟩,⟨(R (R Z1147 u70 70) u88 88),Z7415,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,(R u43 Z2211 43),Z3713⟩,⟨⟨Z369,(R Z5844 u124 124),Z369,Z369⟩,⟨Z1389,(R (R Z7641 u58 58) u88 88),Z1389,Z1389⟩,(R u49 Z2490 49),Z4556⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z6800,(R (R u78 (R Z721 u70 70) 78) u80 80),(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,Z1587,(R Z2757 u56 56),Z4869⟩,⟨⟨Z1002,(R (R Z6972 u70 70) u88 88),Z1002,Z1002⟩,(R u109 Z1925 109),Z3322,(R Z5048 u124 124)⟩⟩,⟨⟨⟨Z194,(R (R Z5585 u124 124) u127 127),Z194,Z194⟩,⟨Z1188,Z7448,Z1188,Z1188⟩,(R u43 Z2244 43),Z3813⟩,⟨⟨(R u78 Z486 78),Z6112,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u26 Z1417 26),(R (R Z7683 u58 58) u88 88),(R u26 Z1417 26),(R u26 Z1417 26)⟩,(R u113 Z2519 113),(R Z4684 u124 124)⟩,⟨⟨(R u16 Z795 16),(R Z6846 u58 58),(R u16 Z795 16),(R u16 Z795 16)⟩,Z1627,(R u120 (R Z2889 u88 88) 120),Z4927⟩,⟨⟨(R Z1037 u88 88),(R Z7006 u70 70),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R Z1992 u70 70),Z3491,(R Z5267 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z5272,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1045,(R (R Z7029 u58 58) u70 70),Z1045,Z1045⟩,Z2018,Z3505⟩,⟨⟨(R u65 Z231 65),(R Z5684 u124 124),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1193,Z7456,Z1193,Z1193⟩,(R u43 Z2251 43),Z3859⟩,⟨⟨(R u78 Z503 78),(R Z6304 u88 88),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u26 Z1426 26),(R Z7728 u58 58),(R u26 Z1426 26),(R u26 Z1426 26)⟩,(R u49 Z2529 49),Z4734⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z6854 u58 58),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u64 Z1643 64),(R u113 Z2921 113),Z4940⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5368,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1097,(R Z7190 u88 88),Z1097,Z1097⟩,(R u120 Z2083 120),Z3578⟩,⟨⟨Z331,(R Z5744 u124 124),Z331,Z331⟩,⟨(R u26 Z1258 26),Z7526,(R u26 Z1258 26),(R u26 Z1258 26)⟩,(R u109 Z2321 109),(R Z4040 u124 124)⟩,⟨⟨Z579,(R Z6528 u58 58),Z579,Z579⟩,Z1489,(R u113 Z2603 113),Z4791⟩,⟨⟨Z941,(R Z6913 u70 70),Z941,Z941⟩,Z1775,(R (R Z3047 u124 124) u127 127),(R Z4999 u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5424,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1113,(R Z7288 u58 58),Z1113,Z1113⟩,(R Z2176 u58 58),Z3672⟩,⟨⟨(R u16 Z355 16),(R Z5804 u124 124),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u26 Z1324 26),(R Z7595 u58 58),(R u26 Z1324 26),(R u26 Z1324 26)⟩,(R u45 (R u43 Z2395 43) 45),Z4338⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z6742,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,(R u62 Z1528 62),(R u49 Z2688 49),Z4850⟩,⟨⟨Z991,(R Z6955 u70 70),Z991,Z991⟩,Z1856,(R u64 (R u62 Z3268 62) 64),Z5023⟩⟩,⟨⟨⟨Z181,(R Z5487 u127 127),Z181,Z181⟩,⟨Z1152,(R Z7424 u88 88),Z1152,Z1152⟩,(R u107 Z2228 107),Z3739⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5867 u124 124) u127 127),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1403,(R Z7653 u88 88),Z1403,Z1403⟩,(R u113 Z2508 113),(R Z4578 u124 124)⟩,⟨⟨(R Z772 u80 80),Z6814,(R Z772 u80 80),(R Z772 u80 80)⟩,Z1599,(R Z2785 u126 126),(R Z4882 u127 127)⟩,⟨⟨Z1008,(R (R Z6978 u70 70) u88 88),Z1008,Z1008⟩,Z1959,Z3339,(R Z5205 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5291 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1065,Z7073,Z1065,Z1065⟩,Z2041,Z3521⟩,⟨⟨(R u65 Z239 65),(R Z5695 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1198 u88 88),(R Z7466 u58 58),(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u107 Z2272 107),Z3868⟩,⟨⟨(R u43 Z531 43),(R Z6342 u58 58),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1432,(R Z7757 u58 58),Z1432,Z1432⟩,(R u113 Z2552 113),Z4743⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6869,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R (R (R Z1676 u80 80) u88 88) u128 128),(R (R Z2993 u124 124) u126 126),Z4946⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5379 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R Z7225 u58 58),Z1101,Z1101⟩,(R u120 Z2091 120),Z3595⟩,⟨⟨Z336,(R Z5758 u124 124),Z336,Z336⟩,⟨(R Z1302 u90 90),Z7536,(R Z1302 u90 90),(R Z1302 u90 90)⟩,(R u45 Z2330 45),(R Z4110 u124 124)⟩,⟨⟨Z599,Z6574,Z599,Z599⟩,Z1498,(R u113 Z2614 113),(R Z4796 u124 124)⟩,⟨⟨Z967,(R (R Z6934 u70 70) u88 88),Z967,Z967⟩,Z1781,(R u62 (R u45 Z3108 45) 62),Z5005⟩⟩,⟨⟨⟨Z158,Z5449,Z158,Z158⟩,⟨Z1128,Z7402,Z1128,Z1128⟩,Z2197,Z3682⟩,⟨⟨Z359,(R (R Z5815 u124 124) u127 127),Z359,Z359⟩,⟨Z1360,Z7602,Z1360,Z1360⟩,Z2435,Z4494⟩,⟨⟨(R u109 Z659 109),Z6779,(R u109 Z659 109),(R u109 Z659 109)⟩,(R u78 Z1553 78),(R u113 Z2718 113),(R Z4858 u127 127)⟩,⟨⟨Z995,(R Z6962 u70 70),Z995,Z995⟩,Z1885,(R u64 (R u62 Z3276 62) 64),Z5031⟩⟩,⟨⟨⟨Z186,(R Z5498 u127 127),Z186,Z186⟩,⟨Z1159,(R Z7429 u88 88),Z1159,Z1159⟩,(R u107 Z2236 107),Z3773⟩,⟨⟨(R u65 Z440 65),(R Z6042 u70 70),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1409,(R Z7657 u88 88),Z1409,Z1409⟩,(R u113 Z2512 113),(R Z4612 u124 124)⟩,⟨⟨(R u16 Z782 16),(R Z6824 u88 88),(R u16 Z782 16),(R u16 Z782 16)⟩,Z1604,(R u120 Z2823 120),(R Z4893 u127 127)⟩,⟨⟨Z1023,(R Z6988 u70 70),Z1023,Z1023⟩,Z1967,Z3373,Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5304 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z7098,Z1077,Z1077⟩,Z2050,Z3547⟩,⟨⟨(R Z269 u14 14),(R (R Z5706 u124 124) u127 127),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1207,(R Z7489 u88 88),Z1207,Z1207⟩,(R u45 Z2297 45),Z3878⟩,⟨⟨(R u107 Z548 107),(R Z6404 u88 88),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1456,Z7788,Z1456,Z1456⟩,(R u113 Z2556 113),(R Z4748 u124 124)⟩,⟨⟨Z921,(R Z6876 u58 58),Z921,Z921⟩,(R u113 (R u65 Z1720 65) 113),(R (R Z2997 u90 90) u126 126),Z4952⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5387 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R (R Z7236 u58 58) u88 88),Z1105,Z1105⟩,(R u120 Z2095 120),Z3632⟩,⟨⟨Z347,(R Z5771 u124 124),Z347,Z347⟩,⟨(R u26 Z1309 26),(R Z7570 u88 88),(R u26 Z1309 26),(R u26 Z1309 26)⟩,(R u109 Z2356 109),Z4216⟩,⟨⟨Z611,(R Z6718 u70 70),Z611,Z611⟩,Z1507,Z2648,Z4805⟩,⟨⟨Z982,(R Z6938 u70 70),Z982,Z982⟩,(R u107 Z1830 107),(R u109 Z3151 109),(R Z5011 u127 127)⟩⟩,⟨⟨⟨Z164,Z5465,Z164,Z164⟩,⟨(R Z1143 u88 88),Z7412,(R Z1143 u88 88),(R Z1143 u88 88)⟩,Z2203,Z3708⟩,⟨⟨Z365,(R Z5831 u127 127),Z365,Z365⟩,⟨Z1385,(R Z7628 u58 58),Z1385,Z1385⟩,(R (R Z2484 u80 80) u128 128),Z4536⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z6791 u58 58),(R (R u78 (R Z718 u70 70) 78) u80 80),(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,Z1583,(R u113 Z2726 113),Z4863⟩,⟨⟨Z999,(R Z6967 u70 70),Z999,Z999⟩,Z1889,Z3318,Z5042⟩⟩,⟨⟨⟨Z191,Z5527,Z191,Z191⟩,⟨Z1185,Z7436,Z1185,Z1185⟩,(R u107 Z2241 107),Z3799⟩,⟨⟨(R u26 Z469 26),(R (R Z6056 u70 70) u88 88),(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1413,(R Z7678 u88 88),Z1413,Z1413⟩,(R u113 Z2516 113),(R Z4664 u124 124)⟩,⟨⟨(R u16 Z786 16),Z6839,(R u16 Z786 16),(R u16 Z786 16)⟩,Z1615,(R u120 Z2872 120),Z4921⟩,⟨⟨Z1031,(R Z7003 u70 70),Z1031,Z1031⟩,Z1983,Z3437,Z5259⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5332,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1093,Z7139,Z1093,Z1093⟩,Z2062,Z3569⟩,⟨⟨Z309,(R Z5729 u124 124),Z309,Z309⟩,⟨(R Z1224 u56 56),(R Z7503 u88 88),(R Z1224 u56 56),(R Z1224 u56 56)⟩,(R u109 Z2315 109),Z3884⟩,⟨⟨(R u107 Z558 107),(R (R Z6486 u58 58) u88 88),(R u107 Z558 107),(R u107 Z558 107)⟩,(R (R Z1465 u90 90) u124 124),Z2575,Z4779⟩,⟨⟨(R Z931 u90 90),(R Z6892 u70 70),(R Z931 u90 90),(R Z931 u90 90)⟩,Z1754,(R u43 Z3015 43),(R Z4965 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5411 u127 127),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1109,(R Z7263 u58 58),Z1109,Z1109⟩,(R u109 (R u107 Z2139 107) 109),Z3653⟩,⟨⟨Z351,(R Z5780 u124 124),Z351,Z351⟩,⟨(R u26 Z1315 26),(R (R Z7576 u58 58) u88 88),(R u26 Z1315 26),(R u26 Z1315 26)⟩,(R u109 (R u78 Z2362 78) 109),Z4276⟩,⟨⟨(R Z616 u80 80),(R Z6725 u70 70),(R Z616 u80 80),(R Z616 u80 80)⟩,Z1518,(R Z2678 u124 124),Z4841⟩,⟨⟨Z986,(R (R Z6944 u58 58) u70 70),Z986,Z986⟩,Z1847,(R u64 Z3216 64),Z5015⟩⟩,⟨⟨⟨Z176,(R Z5470 u124 124),Z176,Z176⟩,⟨Z1148,Z7417,Z1148,Z1148⟩,(R u43 Z2222 43),Z3715⟩,⟨⟨(R u16 Z370 16),(R (R Z5851 u124 124) u127 127),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1390,(R Z7643 u88 88),Z1390,Z1390⟩,(R u49 Z2495 49),Z4560⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z6801,(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,Z1588,(R u120 Z2763 120),Z4870⟩,⟨⟨Z1004,(R (R Z6973 u70 70) u88 88),Z1004,Z1004⟩,(R u109 Z1936 109),Z3324,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5658,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1189,Z7449,Z1189,Z1189⟩,(R u43 Z2245 43),Z3816⟩,⟨⟨(R u78 Z492 78),(R Z6227 u58 58),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1419,(R Z7695 u58 58),Z1419,Z1419⟩,(R u113 Z2521 113),(R Z4700 u124 124)⟩,⟨⟨(R u16 Z796 16),Z6849,(R u16 Z796 16),(R u16 Z796 16)⟩,Z1630,(R (R u120 (R Z2890 u88 88) 120) u128 128),Z4928⟩,⟨⟨(R Z1038 u88 88),(R (R Z7007 u58 58) u70 70),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R Z1993 u70 70),Z3498,Z5268⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15749 ok15749)

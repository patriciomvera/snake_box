import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s14209 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 129756533588076) (lf 57349) (lf 57349)) (lf 64324987412517) (lf 942187) (lf 3539325)) (node (lf 7453250302387237781643) (lf 106115624304800) (lf 140203773452495) (lf 105563719991326)) (node (lf 10330428896601853558792) (lf 8707800064226900869260) (lf 14093884496544902398014) (lf 113261777895476)) (node (lf 15436415143) (lf 2023635) (lf 3178809) (lf 116010423418930))) (node (node (node (lf 4630683653) (lf 12617777172) (lf 4630683653) (lf 4630683653)) (lf 35737953443865) (lf 15638241477) (lf 105562780467216)) (node (lf 87420906365063) (lf 5302198343) (lf 2007157) (lf 9371873817837565493278)) (node (lf 10671579275) (lf 5436465225) (lf 3227907) (lf 139651399532616)) (node (lf 31339370061833) (lf 614427) (lf 3506497) (lf 1098994318561935396))) (node (node (node (lf 11208417415) (lf 882809991307231294) (lf 11208417415) (lf 11208417415)) (lf 9224227824150619963546) (lf 16040911015) (lf 7600977371862391160848)) (node (lf 114908697059469) (lf 128107132035269) (lf 8523800691) (lf 1474612)) (node (lf 8191210140627843104918) (lf 123709085573321) (lf 3424537) (lf 1004392885984198664)) (node (lf 128655344099466) (lf 8389402717) (lf 3457359) (lf 950373881993625642))) (node (node (node (lf 110511187370117) (lf 104466221613104) (lf 110511187370117) (lf 110511187370117)) (lf 106115691405471) (lf 16040960235) (lf 139648178307096)) (node (lf 5704425477) (lf 44535388921869) (lf 17114816755) (lf 113262180548666)) (node (lf 1315079681179164676) (lf 102762974726248130400632900) (lf 3309861) (lf 1044951121556996110)) (node (lf 4362477585) (lf 1843423) (lf 3285391) (lf 1044951123972915250)))) (node (node (node (node (lf 1106053) (lf 1071972722542493758) (lf 1106053) (lf 1106053)) (lf 64324987297813) (lf 1990887) (lf 3473791)) (node (lf 9887797105876965343236) (lf 11953940565910847266820) (lf 7449976881) (lf 123155906297886)) (node (lf 10330573028832560971784) (lf 100949364644900102929465414) (lf 17114816703) (lf 7379535397975390371892)) (node (lf 26940786663461) (lf 2023575) (lf 3309881) (lf 950352990869733412))) (node (node (node (lf 13221568645) (lf 134153036005396) (lf 13221568645) (lf 13221568645)) (lf 1531963) (lf 15906676901) (lf 138548129792016)) (node (lf 1187857) (lf 13893165191) (lf 68727329169461) (lf 138549740404776)) (node (lf 156132396138508) (lf 53331750395977) (lf 3178761) (lf 139654889193596)) (node (lf 128104447402149) (lf 1810635) (lf 3227973) (lf 116011094556710))) (node (node (node (lf 40133852274697) (lf 8560036937906308562980) (lf 40133852274697) (lf 40133852274697)) (lf 139100906021045) (lf 7047258185) (lf 9371657641756916432920)) (node (lf 114909770817677) (lf 1044949476249747652) (lf 2023655) (lf 139650057355316)) (node (lf 88521357598865) (lf 123709085556881) (lf 3473693) (lf 116007603994632)) (node (lf 15906349227) (lf 8389369933) (lf 3359067) (lf 1098994318964588586))) (node (node (node (lf 110512261243017) (lf 104466221613112) (lf 110512261243017) (lf 110512261243017)) (lf 139650863194298) (lf 16040943787) (lf 109961363914776)) (node (lf 1677910035) (lf 59928820162573) (lf 16846250171) (lf 123158187999296)) (node (lf 1315106070263537668) (lf 120960574963908) (lf 3227943) (lf 116009617113108)) (node (lf 1378164161628233746) (lf 12986944728738600517712) (lf 3228021) (lf 14161510456)))) (node (node (node (node (lf 1204363) (lf 1062977069569114216) (lf 1204363) (lf 1204363)) (lf 134702859460773) (lf 7852630117) (lf 83572547584016)) (node (lf 918813498284261508) (lf 117111747289221) (lf 7315726385) (lf 109961766567966)) (node (lf 87971199107208) (lf 131405666967695) (lf 2089185) (lf 112162668904506)) (node (lf 57727649128487) (lf 5973385241) (lf 3522875) (lf 116011094540324))) (node (node (node (lf 1006706695) (lf 12617777200) (lf 1006706695) (lf 1006706695)) (lf 11585104749883086422042) (lf 1892455) (lf 105562780467216)) (node (lf 26939175854089) (lf 44535120437257) (lf 16443662549) (lf 112161460944936)) (node (lf 156136825323532) (lf 5436448785) (lf 3244301) (lf 9372080998813587701818)) (node (lf 127554691580068) (lf 1728715) (lf 3424585) (lf 1062965521677123622))) (node (node (node (lf 79791760605864921497911300) (lf 1044925280483213348) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1135012671898730676) (lf 15638241481) (lf 7822176175558769311768)) (node (lf 3422724115) (lf 5302231115) (lf 2007273) (lf 1671244)) (node (lf 123705863954577) (lf 1008921229322158224) (lf 3408159) (lf 1062965519663857672)) (node (lf 103365502861452) (lf 15101305037) (lf 3408225) (lf 122608700391472))) (node (node (node (lf 7379454317793767399556) (lf 1071961177536184382) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 1581121) (lf 15906726093) (lf 139648178307096)) (node (lf 2080563207) (lf 100344827885064449117683724) (lf 1711436586065756252) (lf 139651667968076)) (node (lf 12148056197) (lf 974937) (lf 3244331) (lf 14160429076)) (node (lf 133053390684339) (lf 1585320401457315920) (lf 3187075) (lf 127557509644344)))) (node (node (node (node (lf 1409392645) (lf 1099009165123027054) (lf 1409392645) (lf 1409392645)) (lf 134153036538020) (lf 7852564517) (lf 92368640737296)) (node (lf 9961376916589078724614) (lf 1026932878649892996) (lf 7852679219) (lf 139648580960286)) (node (lf 221195) (lf 8781650092016033906830) (lf 1843393) (lf 113262583201856)) (node (lf 57727649128485) (lf 761931) (lf 3375425) (lf 1044951123033391140))) (node (node (node (lf 11208302727) (lf 104464342564920) (lf 11208302727) (lf 11208302727)) (lf 102816351084699) (lf 16577798375) (lf 139647641436176)) (node (lf 44533509398537) (lf 99135164195684672269221896) (lf 16443547861) (lf 138549740404776)) (node (lf 10551960982613777399822) (lf 6510223377) (lf 3522833) (lf 7822338327135587500096)) (node (lf 163834346430474) (lf 2056347) (lf 3457357) (lf 950357389318963242))) (node (node (node (lf 92919001325703) (lf 1044926379994775590) (lf 92919001325703) (lf 92919001325703)) (lf 69823350956063) (lf 1925227) (lf 105563317338136)) (node (lf 1677893637) (lf 15772262603) (lf 8389615675) (lf 2064508)) (node (lf 1008894837821472912) (lf 1990867) (lf 3178789) (lf 950352989393338382)) (node (lf 129754989887628) (lf 794719) (lf 3514795) (lf 116010422566962))) (node (node (node (lf 2885804043) (lf 1071971073140834384) (lf 2885804043) (lf 2885804043)) (lf 175926222979120) (lf 8523735147) (lf 92369580261406)) (node (lf 10671546515) (lf 114912724033677) (lf 139104664527037) (lf 139653010145376)) (node (lf 161635054714919) (lf 974919) (lf 3195187) (lf 129756532932628)) (node (lf 31339638579237) (lf 876645) (lf 3416479) (lf 134154579509304))))) (node (node (node (node (node (lf 90119) (lf 130856045215854) (lf 90119) (lf 90119)) (lf 64324987412501) (lf 1594336947366314084) (lf 3359103)) (node (lf 1155085) (lf 1613893) (lf 131407344877774) (lf 109961766567966)) (node (lf 10330573011789929414664) (lf 8707854109071898132620) (lf 14093884496544365527102) (lf 123157382692916)) (node (lf 126455112851590) (lf 1728663) (lf 3211577) (lf 14161281080))) (node (node (node (lf 4630814725) (lf 104464342564884) (lf 4630814725) (lf 4630814725)) (lf 1405158271937314856) (lf 15638241445) (lf 112159850332176)) (node (lf 113810124972175) (lf 13893181639) (lf 68727329415253) (lf 9372080983420424912926)) (node (lf 12550660251) (lf 6510223439) (lf 3252619) (lf 123158993305676)) (node (lf 57728186064937) (lf 1007643) (lf 3522881) (lf 950352991003951142))) (node (node (node (lf 1122313) (lf 1062953976402378814) (lf 1122313) (lf 1122313)) (lf 9224227823600260169882) (lf 15503777959) (lf 9371864802941729341456)) (node (lf 88520417992841) (lf 114912455598217) (lf 8523800679) (lf 102266661453876)) (node (lf 8191210140627843104910) (lf 123709085573265) (lf 3375389) (lf 950352988990685192)) (node (lf 12684976293) (lf 794717) (lf 3391829) (lf 1044951123436044330))) (node (node (node (lf 92919001391241) (lf 936853181466918960) (lf 92919001391241) (lf 92919001391241)) (lf 140200686117023) (lf 15906726059) (lf 7822230218754297856024)) (node (lf 5704687637) (lf 59928551710733) (lf 17114816747) (lf 123157785346106)) (node (lf 1315106070263562277) (lf 102762089264516544363790356) (lf 3326245) (lf 1062965520066510862)) (node (lf 1466419) (lf 1827023) (lf 3457393) (lf 1062965522482430002)))) (node (node (node (node (lf 1204357) (lf 1062965523690389572) (lf 1204357) (lf 1204357)) (lf 103915996995749) (lf 1990891) (lf 3506559)) (node (lf 9731940491) (lf 11953940565911115702276) (lf 7449944145) (lf 138549069316126)) (node (lf 88520954929289) (lf 100948774286038799349235726) (lf 17114718399) (lf 9371783757939645825076)) (node (lf 31338833174565) (lf 1108007568218308758) (lf 3359035) (lf 950357388916310052))) (node (node (node (lf 13221601413) (lf 103365100175396) (lf 13221601413) (lf 13221601413)) (lf 34638576115755) (lf 16443547845) (lf 139647641436176)) (node (lf 9346855575561) (lf 1035941177416278150) (lf 13724936101522781798452) (lf 7822230227550390878248)) (node (lf 1279072873453092876) (lf 5436448841) (lf 3227913) (lf 9298059835337991585850)) (node (lf 128104447402121) (lf 2056413) (lf 3260741) (lf 950367284655325222))) (node (node (node (lf 40134926016521) (lf 90163711967268) (lf 40134926016521) (lf 40134926016521)) (lf 16980091067) (lf 7047028777) (lf 92369177608216)) (node (lf 114909770817673) (lf 1044945627757707400) (lf 17114783987) (lf 1523770)) (node (lf 106113677910169) (lf 123709085524113) (lf 3490077) (lf 122604673761288)) (node (lf 12684927117) (lf 761933) (lf 3391835) (lf 116010422517808))) (node (node (node (lf 7379382255801213173892) (lf 114361826410552) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1144019871287689374) (lf 9224444023324234301610) (lf 112160387203096)) (node (lf 2080579607) (lf 59928551661581) (lf 2072701) (lf 138551351017536)) (node (lf 12148088997) (lf 134155184283858) (lf 3260711) (lf 116009885581332)) (node (lf 11289920815357093109778) (lf 12986944728738600517712) (lf 3277173) (lf 116011227922488)))) (node (node (node (node (lf 80273610948740) (lf 1071984268823871592) (lf 80273610948740) (lf 80273610948740)) (lf 103366241173668) (lf 7315693637) (lf 86871082516496)) (node (lf 1171471) (lf 125908377182341) (lf 7315529777) (lf 112160789856286)) (node (lf 10738671752) (lf 131405532684431) (lf 2089153) (lf 138550948364346)) (node (lf 57728185999399) (lf 6510288969) (lf 3162431) (lf 950363985986175012))) (node (node (node (lf 2617319431) (lf 104464342564912) (lf 2617319431) (lf 2617319431)) (lf 105016045559987) (lf 7047274535) (lf 112159850332176)) (node (lf 26939175837705) (lf 57729259970569) (lf 16443662517) (lf 113260972589096)) (node (lf 1302559) (lf 6510223433) (lf 3293453) (lf 7527172407557188288576)) (node (lf 127554691563656) (lf 2056403) (lf 3244363) (lf 1071972720931880998))) (node (node (node (lf 79791760605869320014209030) (lf 1098981674178215972) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 1564735) (lf 15638241449) (lf 98966247473176)) (node (lf 945853788618670227) (lf 7181295691) (lf 16510779624) (lf 1687630)) (node (lf 106113677861009) (lf 1008921229187940496) (lf 3473695) (lf 950352989259120652)) (node (lf 129754989936804) (lf 14832804045) (lf 3440993) (lf 116012436029488))) (node (node (node (lf 1138699) (lf 1098982775300456510) (lf 1138699) (lf 1138699)) (lf 35738356228145) (lf 16980484301) (lf 7379535382582227583000)) (node (lf 10268893331) (lf 100344827939109294114947084) (lf 1711436586065690716) (lf 138552290541646)) (node (lf 15369412773) (lf 729111) (lf 3260715) (lf 14161510420)) (node (lf 133052988022930) (lf 15101206689) (lf 3219847) (lf 127558314950712)))) (node (node (node (node (lf 2483134469) (lf 855771899526365196) (lf 2483134469) (lf 2483134469)) (lf 35737953542185) (lf 6778560549) (lf 98965710602256)) (node (lf 9961593089371192508422) (lf 1026937276696404100) (lf 16443662515) (lf 9371783745845017919518)) (node (lf 483355) (lf 1712209) (lf 139654889996480) (lf 116561118134336)) (node (lf 31338833158153) (lf 1007709) (lf 3408193) (lf 1044957720103157796))) (node (node (node (lf 13355786375) (lf 104466222415934) (lf 13355786375) (lf 13355786375)) (lf 7010609527555859234970) (lf 15638257863) (lf 9371783738148436525072)) (node (lf 10035389090457605750796) (lf 99135754527527676485877768) (lf 16443547829) (lf 9371783751342576058408)) (node (lf 10551960982613777367054) (lf 114912858317001) (lf 3227925) (lf 9298167931624653324364)) (node (lf 1342130966965346314) (lf 9224371956932425629850) (lf 3490125) (lf 116009885696042))) (node (node (node (lf 110511187370119) (lf 1044926379994841126) (lf 110511187370119) (lf 110511187370119)) (lf 69823216705567) (lf 7315742763) (lf 112160387203096)) (node (lf 3556974613) (lf 13758980235) (lf 8523833403) (lf 2080894)) (node (lf 1008911880453079184) (lf 1728659) (lf 3195173) (lf 950357387439915022)) (node (lf 35737416572945) (lf 778319) (lf 3539297) (lf 116011094655026))) (node (node (node (lf 9597722763) (lf 1062977068025610344) (lf 9597722763) (lf 9597722763)) (lf 106115691421857) (lf 8523735143) (lf 98966650126366)) (node (lf 10671546503) (lf 130305886822541) (lf 9335178535360133824700) (lf 139654889193596)) (node (lf 1324114368224616454) (lf 581655) (lf 3227955) (lf 130856044576788)) (node (lf 31339638579221) (lf 942181) (lf 3441021) (lf 116011631607876))))) (node (node (node (node (node (lf 155655) (lf 134154580099188) (lf 155655) (lf 155655)) (lf 31339638464533) (lf 1892581) (lf 3383707)) (node (lf 1140957195) (lf 46734412161093) (lf 7449976937) (lf 112160789856286)) (node (lf 10330573028832560988180) (lf 8707854107422429315212) (lf 14093884494345342271550) (lf 138550545711156)) (node (lf 15436406918) (lf 2023623) (lf 3227961) (lf 130856044986478))) (node (node (node (lf 9463472261) (lf 103365099159572) (lf 9463472261) (lf 9463472261)) (lf 1405154423310975000) (lf 16443613413) (lf 116557896908816)) (node (lf 711647915559436422) (lf 15503794375) (lf 68727329300565) (lf 1376296)) (node (lf 12550627475) (lf 53331750412305) (lf 3285391) (lf 139651667968076)) (node (lf 57728185999369) (lf 104576584825608356753915930) (lf 3547567) (lf 950357389050527782))) (node (node (node (lf 40133852209159) (lf 747687701318516772) (lf 40133852209159) (lf 40133852209159)) (lf 12953559227) (lf 9076870068535266164902) (lf 86871619387416)) (node (lf 114909770817679) (lf 128106595131529) (lf 2023667) (lf 105565196386356)) (node (lf 8191210140627843072142) (lf 123709085556937) (lf 3391773) (lf 116007603929096)) (node (lf 11476967565) (lf 8389369941) (lf 3424597) (lf 1062965521945559082))) (node (node (node (lf 110511187435657) (lf 855787295239290930) (lf 110511187435657) (lf 110511187435657)) (lf 140200551866527) (lf 16846282987) (lf 102264782405656)) (node (lf 83418980840614172431630340) (lf 59928820162629) (lf 17114816699) (lf 138550948364346)) (node (lf 1315106069458231300) (lf 102762974726248130400632852) (lf 3162407) (lf 1071972719321268238)) (node (lf 1378133375302656018) (lf 2089183) (lf 3482023) (lf 1071972721737187378)))) (node (node (node (node (lf 1138823) (lf 1071972722945146948) (lf 1138823) (lf 1138823)) (lf 134702859460787) (lf 133056612319460) (lf 3539327)) (node (lf 9731940485) (lf 117111747322053) (lf 7449944113) (lf 139648580960286)) (node (lf 10738671766) (lf 100949364644900102929465358) (lf 9408965512754617893054) (lf 105565599039546)) (node (lf 57727112241189) (lf 6510288981) (lf 3391803) (lf 116009483042852))) (node (node (node (lf 13221798021) (lf 855774099891798052) (lf 13221798021) (lf 13221798021)) (lf 11585104751532957909018) (lf 16443547813) (lf 98965710602256)) (node (lf 26939175854093) (lf 1646665) (lf 13724904574675183108148) (lf 102265856147496)) (node (lf 156136825372692) (lf 6510223437) (lf 3293449) (lf 9371846811632964010042)) (node (lf 128104447385737) (lf 1810587) (lf 3293509) (lf 950373881725190182))) (node (node (node (lf 40134926082057) (lf 1044925280483147812) (lf 40134926082057) (lf 40134926082057)) (lf 12953559221) (lf 15638257865) (lf 6641584554839210524696)) (node (lf 936828446616682632) (lf 1044949476249747592) (lf 17114783975) (lf 1572928)) (node (lf 123705863954585) (lf 1008921229322191048) (lf 3522845) (lf 116011094310920)) (node (lf 15906349221) (lf 1024093) (lf 3318163) (lf 14160429104))) (node (node (node (lf 7379454313395251101828) (lf 936853181466918968) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 139650863194270) (lf 1941613) (lf 116558433779736)) (node (lf 1677910023) (lf 100344827939109294114947140) (lf 14020088513050675347548) (lf 123158993305676)) (node (lf 11342749829) (lf 134154714497220) (lf 3162411) (lf 14160363540)) (node (lf 102816485367955) (lf 1585320401457348696) (lf 3252619) (lf 116011630624824)))) (node (node (node (node (lf 872488965) (lf 1071986467847127148) (lf 872488965) (lf 872488965)) (lf 134153036538034) (lf 7315693605) (lf 86871082516496)) (node (lf 43432789811215) (lf 1026937276964864197) (lf 7047094321) (lf 113260301500446)) (node (lf 253979) (lf 8781650092566125297862) (lf 2072801) (lf 109964048269376)) (node (lf 31339370061861) (lf 6510288921) (lf 3244351) (lf 950367284521107492))) (node (node (node (lf 2617368583) (lf 103366039699506) (lf 2617368583) (lf 2617368583)) (lf 105016045559979) (lf 7449927719) (lf 123154966773776)) (node (lf 44531361882121) (lf 57729796874249) (lf 16980549845) (lf 116559507521576)) (node (lf 10551960965571011592206) (lf 53331750363153) (lf 3293455) (lf 7600959383852160712768)) (node (lf 1400875) (lf 1728667) (lf 3375437) (lf 1098994318696153126))) (node (node (node (lf 79791760605869320014209028) (lf 91263223595046) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 35738356244511) (lf 15638012073) (lf 1245208)) (node (lf 1677893651) (lf 12175328513094859710474) (lf 2056315) (lf 1736788)) (node (lf 123705863905425) (lf 696403) (lf 3490079) (lf 116008006352910)) (node (lf 129753781928076) (lf 16980353237) (lf 3473761) (lf 129756532932656))) (node (node (node (lf 1006739467) (lf 1044949475376562256) (lf 1006739467) (lf 1006739467)) (lf 175926223028280) (lf 1135037413930598604) (lf 9371783742546483036184)) (node (lf 10671562903) (lf 100344827939109294114897932) (lf 1711436585663037532) (lf 139652204838996)) (node (lf 1026919682362613892) (lf 974931) (lf 3309867) (lf 116011630624788)) (node (lf 133053390676114) (lf 1013431976714698912) (lf 3375485) (lf 129756532932664)))) (node (node (node (node (lf 4630618117) (lf 10737811476) (lf 4630618117) (lf 4630618117)) (lf 35737953542169) (lf 15906709733) (lf 1179664)) (node (lf 87420906365067) (lf 1026937276964839556) (lf 16846315699) (lf 7379562407478526738462)) (node (lf 3959676955) (lf 5436465229) (lf 3162371) (lf 123158187999296)) (node (lf 57728185999397) (lf 761883) (lf 3440961) (lf 1062965521542905892))) (node (node (node (lf 11208351879) (lf 114361827065936) (lf 11208351879) (lf 11208351879)) (lf 9224227824150620029098) (lf 15638257831) (lf 7379562399781945344016)) (node (lf 10035389090457605750792) (lf 99135754527527676485861384) (lf 16443416757) (lf 7527136365566029725736)) (node (lf 105014166282383) (lf 123709085573325) (lf 3277077) (lf 116007603699720)) (node (lf 12550758539) (lf 6510321749) (lf 3359055) (lf 116011094589482))) (node (node (node (lf 84122371432581) (lf 7674701309857208188966) (lf 84122371432581) (lf 84122371432581)) (lf 1432179870104240158) (lf 7449960491) (lf 123155503644696)) (node (lf 5704458261) (lf 1679437) (lf 17114833147) (lf 105565599039546)) (node (lf 1008911880453030032) (lf 1744981) (lf 3227941) (lf 116008006647822)) (node (lf 4362477609) (lf 1040479) (lf 3162467) (lf 950367285460631602))) (node (node (node (lf 11476770955) (lf 1071984267280367720) (lf 11476770955) (lf 11476770955)) (lf 12953575585) (lf 8523735119) (lf 1294366)) (node (lf 1253401) (lf 8707854109071898132676) (lf 2089087) (lf 102266661453876)) (node (lf 1324114368224616454) (lf 974871) (lf 3277107) (lf 134154579509268)) (node (lf 64325255864371) (lf 876647) (lf 3473789) (lf 116012436914256))))) (node (node (node (node (node (lf 1161938600137375748) (lf 1062965523287736382) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 64325255864341) (lf 1925351) (lf 3408255)) (node (lf 5167521805) (lf 11953940561512800755716) (lf 7449976913) (lf 113260301500446)) (node (lf 10330573028832560988168) (lf 8707854109071898083468) (lf 17114816751) (lf 139650057355316)) (node (lf 1384489) (lf 1630359) (lf 3277113) (lf 950350791846445092))) (node (node (node (lf 11074084997) (lf 103366038798356) (lf 11074084997) (lf 11074084997)) (lf 11511056563710483300376) (lf 15906676933) (lf 123154966773776)) (node (lf 927820697673220230) (lf 15503843527) (lf 68727329300533) (lf 123156577386536)) (node (lf 12550627467) (lf 5436465169) (lf 3293443) (lf 138553498501216)) (node (lf 92919941079177) (lf 1810643) (lf 3178821) (lf 116009617260582))) (node (node (node (lf 22541666230281) (lf 747687701855387684) (lf 22541666230281) (lf 22541666230281)) (lf 12685107381) (lf 1908841) (lf 86871619387416)) (node (lf 88520417976457) (lf 128107132035209) (lf 2089207) (lf 138550545711156)) (node (lf 8191210140077751713934) (lf 114912724066449) (lf 3440925) (lf 950357387037261832)) (node (lf 15906201765) (lf 761941) (lf 3490133) (lf 1071972721200316458))) (node (node (node (lf 110512261177481) (lf 1098981675117740082) (lf 110512261177481) (lf 110512261177481)) (lf 105565935583390) (lf 16040943819) (lf 105563317338136)) (node (lf 1237015) (lf 44535388872717) (lf 16846315707) (lf 139650460008506)) (node (lf 10773348927599102173188) (lf 1098999269653364932) (lf 3211559) (lf 116009482878996)) (node (lf 1378164162030895155) (lf 1826975) (lf 3178869) (lf 1098994319501459506)))) (node (node (node (node (lf 1204359) (lf 1062965524495695952) (lf 1204359) (lf 1204359)) (lf 134702322573477) (lf 7047258149) (lf 83572547584016)) (node (lf 13758505101) (lf 125908377247941) (lf 7315726417) (lf 98966650126366)) (node (lf 10268885128) (lf 100949364644900102929432590) (lf 2089213) (lf 109963645616186)) (node (lf 31339370061863) (lf 5973385289) (lf 3506491) (lf 122606552809508))) (node (node (node (lf 1105927) (lf 97867272699952) (lf 1105927) (lf 1105927)) (lf 11585104751532957843482) (lf 15369543845) (lf 9371756716550672252944)) (node (lf 44531361898509) (lf 57729796874309) (lf 13724936101521842143284) (lf 105564391079976)) (node (lf 156136825372684) (lf 53331750395921) (lf 3178765) (lf 9371864826031473524794)) (node (lf 92919873962120) (lf 2056415) (lf 3342661) (lf 1044951123167608870))) (node (node (node (lf 79790579942186610048679940) (lf 846774597486788644) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16980091061) (lf 15638257833) (lf 7527028270378879615000)) (node (lf 936836693155217544) (lf 1663051) (lf 2023657) (lf 1638472)) (node (lf 106113677910161) (lf 1008921229322190992) (lf 3359007) (lf 1044957718224109576)) (node (lf 15906349197) (lf 15101305045) (lf 3375457) (lf 116011630624816))) (node (node (node (lf 7379454317793767399558) (lf 1044939579771912254) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 139650796044446) (lf 8389501005) (lf 138548666662936)) (node (lf 2080563219) (lf 100344237589254090412032012) (lf 1711436586065756268) (lf 138552156323916)) (node (lf 125906229469349) (lf 729159) (lf 3195179) (lf 116010422517780)) (node (lf 133603213615283) (lf 1585320401457348688) (lf 3449251) (lf 116012436029496)))) (node (node (node (node (lf 2483101701) (lf 1099008065611399276) (lf 2483101701) (lf 2483101701)) (lf 134152566751396) (lf 7852564549) (lf 9371657637358869921808)) (node (lf 43432789794823) (lf 954875284611965060) (lf 1657385142991847472) (lf 138549069316126)) (node (lf 221203) (lf 8191291231262545068174) (lf 2072769) (lf 112163071557696)) (node (lf 26940786647049) (lf 5973286937) (lf 3350935) (lf 950373881590972452))) (node (node (node (lf 9597689991) (lf 12617777208) (lf 9597689991) (lf 9597689991)) (lf 105015911276715) (lf 16040927463) (lf 138548129792016)) (node (lf 44533509398541) (lf 99135754527527676485877828) (lf 16980549813) (lf 123156577386536)) (node (lf 10551960982613777399830) (lf 5436416017) (lf 3457297) (lf 7822320312737077985344)) (node (lf 163831125205002) (lf 2056395) (lf 3391821) (lf 116009885630506))) (node (node (node (lf 84122371432583) (lf 103365233475622) (lf 84122371432583) (lf 84122371432583)) (lf 69823350956091) (lf 1049465172316979368) (lf 102264782405656)) (node (lf 5704425491) (lf 13893214411) (lf 8523849851) (lf 1835104)) (node (lf 864779649745617040) (lf 1745107) (lf 3522847) (lf 116009215311886)) (node (lf 129754989936780) (lf 16980353229) (lf 3490145) (lf 134154579509296))) (node (node (node (lf 2885787659) (lf 1062963873886077008) (lf 2885787659) (lf 2885787659)) (lf 175926223028272) (lf 1957999) (lf 9371846792941266337816)) (node (lf 10268893319) (lf 130306155323589) (lf 16980549821) (lf 138553498501216)) (node (lf 161630893957126) (lf 778263) (lf 3162419) (lf 127557509644308)) (node (lf 1482805) (lf 843877) (lf 3391869) (lf 130856044576824)))) (node (node (node (node (lf 2483200005) (lf 10737877012) (lf 2483200005) (lf 2483200005)) (lf 31339638497305) (lf 16443580645) (lf 102264245534736)) (node (lf 113809185431691) (lf 1630279) (lf 9224480056519836713138) (lf 9371846796239801221150)) (node (lf 10671579283) (lf 53331750412361) (lf 3219847) (lf 138551351017536)) (node (lf 57727112224777) (lf 1007691) (lf 3473729) (lf 1071972720797663268))) (node (node (node (lf 13355835527) (lf 134153036365940) (lf 13355835527) (lf 13355835527)) (lf 9224227824150620029082) (lf 16040911047) (lf 7527136352371890192400)) (node (lf 10035389090457605734408) (lf 128106595147913) (lf 9298262528114529304756) (lf 7822338313941447966760)) (node (lf 8191075032088930599054) (lf 114912858316945) (lf 3408153) (lf 950349690455752712)) (node (lf 15772115115) (lf 6510321741) (lf 3408207) (lf 950367284923760682))) (node (node (node (lf 92919001325701) (lf 127550328602672) (lf 92919001325701) (lf 92919001325701)) (lf 1432213954964701214) (lf 7181262891) (lf 138548666662936)) (node (lf 46732801155093) (lf 59928820162635) (lf 16980598971) (lf 109963645616186)) (node (lf 1351717) (lf 64327135043605) (lf 3260709) (lf 950363984509779982)) (node (lf 3288670225) (lf 778271) (lf 3228003) (lf 950373882530496562))) (node (node (node (lf 11476787339) (lf 1071986466303623276) (lf 11476787339) (lf 11476787339)) (lf 12953559201) (lf 140203773485263) (lf 102265185058846)) (node (lf 31337759285257) (lf 8117504253868195217548) (lf 14093884496544902529118) (lf 112162266251316)) (node (lf 11275657350) (lf 1728711) (lf 3309875) (lf 116009886548010)) (node (lf 29140480991253) (lf 942183) (lf 3506557) (lf 127557510332520))))))
set_option maxRecDepth 524288 in
private def p14209 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16e61de88948b6f0f344874165883605922d2c3cd11850fc620988b682730f7c09c43db87b20fc2185c3db06150d961aa836486c30d541b043ef87b20fba280c3dd0a0104d61ef813482770f7c09d450387ba140a27fc3dd09fd0c3e1ed830e86130f6c184430d87b60c322c8c5a50b21152e2ec854a800f17b4003453b8bda14ea295c5ed0a5516162f685848ab717cc2ad45b38bca16e229bc5e50a6d14862fc85208b5f17e42db43a58c0a0e922c5c6050b15165e2cb85ae8a6b173429a452d8b9a14b22c3c5e10b0d14f62f0853c880717c4201451d8be214722c9c5f10b25100e2ee8402874b17241d245218b960e9216ac5b305a9001e290800687d30f641f4413787be04da1f5c3d907d50d9e1e983668a0b0f7428243e187c2242a2f5c0210bd5127e1ac849e81a70d6c06943f587c20fd21b4c35706d10c5e1f18316862b0f8c18a431987c60c62286c3e50a1905161f38144827f0f9c09f487b87ce21ea0a0c3e70281050e1f381428997132c475414787ce051a3e7c58d0aa117be26882c5057e17bc3e745fb895217ea499c3cd0a7d233e25488ce926317fc2ddc5d90b7517ee1aa83cd0bf516f62de85fe8bf713c407185fa91cb0f6447240a1813a028400948cf879a233a497c0f512250fb61ec83ec917f0f840a688be8faf0f1c06e853e8bdf0d7c3eb838a8b6317bc2d84907920e04022a6c5a50a99180e30283dd0c0614022bdc5ed0af523461e184db0236096c443c8d106e60dc4443436386aa0d8a496c087025d24ae2a2859a919f038c467492981c604b2293c0070b9a149a493c3c3022a24361ef890c8b8f107420645bd8bb2171a29cc5a50a71042630285bc820304241b98100924b0e8c1cd812c820b041445ec5410b390dae1ab836a86cf0d5c1b345e386ae22f225ac5e50bc50dae25a836a924703d40a4810c8baf175c2ec85a104f1248606e812c918f0f7c463491f91ba166a038c3cd01b6243c0388104910f0f7444348e387ba238a48ec11b121d246e16b83ba91d30f641e084d711d124662a585d90bfd221e4438136847f0eac1d6823e918b231413b491780ba015c009458d8bf216322d1c5a50b4517062f285c0922b012408348e98a0223a41f6491387ce099443d43e987260ccc1f4491186b20eea487c0db025923de1bd810287ab0f9c130887a86d70f541b548e5878623922a7c5990b4218142ec854f0bae23dc09b48b986ae22e2486c8e501d6176c09b85578b4a155a485c3d106920fd2484c3c3072a239408289078ba615062f78540898b1324262840c918f231c09b45f78bf217dc27948c5918a180a2f4c5ed0bd123061ee83c31181241618884829207138c270840c91d70d64270849e86db0d5c1b645558aaa23ac13b490187ca1394132850c91ff0d5c1e9836a91fb0d5c1b54367851a0d9a47dc33f05ae0bfa47cc35706cd23be2ec85d691830e5447783ec8a7f046c09640718a8a14fa037c11501d6230409b400980de002403848f786e60fb247ac0dd119f0d5446748f389b213c2468c3dd07da173c302854f0c062342469c3cd11a523c644188ef84ea23b62eb88eb8bb21682474c5cf11cf181430148d384b2234a472c39507d9238e28086030c0a166413a48e185460b3246fc88d09e123762fc85f691b70f7c12a811d026d17ee2fd85c506c923662e385d90bfe13c246bc4f1111a220a2e2c5ef0b8922561aa838d06ca225444148d587ba135c46185010bee17e430348d387ba135c46185f70bf2154430388d1826e0df428048cf86ca17142f785470259052e0a580f50219223644685f6919b0d5c25c84650819232e2ec85549193223c09645458bf21512463c2750a9e231630285989187135c27848c1825a153c3028542917f03d443d489787c2225a0b2c02302c922f61e9828d06d1110e26484428adf15dc2ac4565887a22c20bdc0350aca05ec1fb83fd02c622d445e45658aca159c2f885f30ab215bc0b183f9117b01e40dc48bb827a099a45cc3cf06d522de175828a916b15b42ac45ad8b9a16b2205c35f0511003e203840b030a003c0fa4409801a00440c2840903e9110e221838a9167049c0928012916300f40c248af80ee22b622d81b8915709cc1114307860e05da28fc56f0a3e159c0bc451d8a3a001a17dc2fb053917ae20b835f051515de2f8857684d3142c13445ab886e115a292c4990b5614942f584ac915300f40c145698be21592291c02d085e05d2155c5230ad100fe01f8313087e0aaa453c567114b17cc2b741e581a207922bec5250af9228e2bb85f10b0122862b6852e913f00b42178298913b00b4217829a8adb17c42b6489b882e0d7c25645798be615e2183c00503d10c0618383a9060114ce2e685328b5317b42d4455d8bda157244cc415003e05a22efc5230bbe100a44bc3cf07e91f46302854e886710cc0bd47cf8fa21f3c1c5488589d2139c2064467910a051c090c121002511962338465077522562e885c38bf2170a449c121010122461e1812b07d6223e2a2888d8bf217421bbc37d06ee1402445c3e305460b5c19d8316911311a40e048878a0215542ec860a847b046c116423b847a0ee411d488581f2047c0a340bb83c20cc404380ba90f7048c0a0448b86660cb414344878916121c43d488387b20e341de83ec85df0efc19782ee91030f6419c839507e1) (ReplayFast.packedGroup 6 0x81c09649e781ba0d924f2c0dd12b50a76213829c93c7005c20a816693bf277c13a4163882a058a2a7c54f04ed258619983da8b4325842d049e184b21b6a4efc59b0a8a24924eec54f04e90d1e25088b8819f0d1c0674919884e109447c45ed923213ca19fc33f0bd90f16250836c81bf0f1406f49db868e0a3417f490d87822432092c277125604ba069c12501a527660f0862893af018c08881b3035e03dc4c248f585f223d24eac1dd0d51100e20185e693a7078c116431f823a0c7a147c28f11f127460f18216939f0b5c19f8302939b168c13b455583c209da0f5c1eb07f605a207cc0f9012115262aa8136873711bc1e68087066204bc2a4854d0b6618041cd40cf811e033a470c4d911c213c21fac2550d850cf619e83f493970f041f642ed879213cc1cf82ec9393246409749c783c2187246cc1e10c1d1a9e0ee827880d7021c035892c8acb109c14a444383c209e2217c343112d037e06f88d8880f07743534405830a0a9c22083188733101420342f5835e15940d9429785860b040d9802d805a10ba0c0c297052a227c0148421036505fe0b58218808305fc0c0804108850bc6178839905e927160b581d88bf30b042fc49c3885205d24e0c46308e9101e2038474937f11b40eb495d885a05d2154c2a9063109be1378280923f223447945918b2208ba21dc99b087611d2470c91f04ed0d061a088e09023204441b439b89e60e6c4ae486b88de13ba408c3f310d507b63ea8811091a2052046c16b035d022e045808d0025034e0f6805581e6034a029c053000201524dec34307e926561e48994925b0f2c49645cd89521732469c11511a50fc600e83f0937707bc265496383c608c40da81d7041607520a2c47d028a140a443c0e312c516d626b8259110d0c7e116858f0b1a232c30389ba86130c7c150830885a30b441e485b4929b0cbc17a894d12e517ee46783a30bf5258e1de838d12c5236625488d89377047412dc25b0a0226c61be8136929b16cc2ea48b1877a22c44b945cb82d606ca227c44f129913d61c885ca89df13bc1cd84f48fe701a422a81b28f370f0c08a89b0833f1d2c0cf42fb8056109c17d478f88d610322b7c56f03d51d2e21e8180834b12640f5419f834a1e3c3a5819f0fe51bce23e86f28e9f11040c0474184b21b320d2c741034a066c3cd47418e9e06743a049b98072060a4dbc03902fd26d601c843d030526ce0558031009d1cde1c987369363135c44349ab806626aa4d7c03302f926b622e81b8935710d40be407f80fe22224b9c38d12e526a622088a8934f006c0b0490588c2110448243df80ee06e210fc0db043e0f7a4d2c15507c1126e24d81f29337118423a42c5858a1084014829a92930e4c4cd460b87260f6a1f5c03d09990dbe191847d06de13fc1b8837907d62524184436f8c12182c2e088ef06120dbc1f5445388a6134a4d1c4d3021e0a660148421058a0a624d0c087017d22c6447812e873b25e448e4131888222c2094c129073a04c24cfc3bf07d52676015807b012101f603e8090899b061426684410a19266e1e083ea828b0e7c184412187560eb412040f980560da2050c0f9014203e40a2814301f604823e7c12302850b2e1c382ca823f1f3c11640f9823e03e40a04999895216e2484c3bd1211265e2b182868c0b047c302434f86220d3a24ec49d03e523ae07d88ea8bcb0cac16882a10bc9265623784d909e5236646c83648877138c2864439887610e41c545bd8b7a230a4c9c1bf0819264608d83cd025d263e19c83ee92b70f0c4ad498d81b60f7a4c5c56d037126262a5858e8b930cbc04385c8930f25241874985887a06124c1c5ff0a9616da4c0c3a50a8525fe46e84f092fb01fc00942d58bbe0b524bdc4d70bf5232606e83c7022a23244724979911e23924bbc04b017925d62ed8539017925ce1de83ea92e310dc20f840c92df10944b6c4610819251604a8945061925ae1d082f28b2f025409a45638b2e158a4b4c48108fe10324b3c4270531259608a813686170c2c09a442b88560a522c8c5910c01258e4ad888f07d9258647783ec862b139428642a385460c524afc5d1119b151446e88cc92bb0e7c179495b822a04b24acc5ff11de0fba4abc05901ee043a47ac02b052d0e261c4810c86530ef41c68329050a23d2484c90906c925564a084fa92a7137c12484fa92a3018c089494f80c604424a6c453081910be217829c92970e2408849498b821752185c37b0615251e23e830f061a0dec4a2c3a10269250e23b84fe91ef0af415d835f11ed041e1bd810692830edc182493f87e60572035c2f30b66152201bc03700d524f626b84fe92770e7c27f49398246051a49bc4a111f924d616c83ba921f03ac08a813492170f0c1f681150b9e1f4409a49098b8617441f648f586c6170c2e883ea91d703e400948d789ae1402466c92509e10e1622a8385059522de02182b8912b111c269489187420c2a302c0f901a517e621082988be70f3447945f185a20c222f7c5450b6d0e161c284d2856f134c1418447056d001e00380888bdb0b5c18b45e588fa0c22003c0070a6100ee01d838a8bc3128423684ec8b6b0c7423782ed061204242da45dd899e17ba2ecc4b1119917361e088d687bf0f64484406f87be01ba2e5c3c711e9153e1ec854e8a4b07f4292446787ce119a2e4c3d91121)) (q (ReplayFast.packedGroup 6 0x8c2b1420387220d8a100c4130401069610181a48b67030443e4021882e008223fc3c30c050a3e1e9828e86ef11fc1bb4327864e177a1dfc3bf12990a5e14b8180873f0e4c4b0429187a6276a035c3cb00d60e841cf85ed125901ae1e5808705e601ac2d983a30bfa13ca0cec41b132e05920c8c3d3052106360ce818d0322063c0c9884c833b1f3c2fc8195033a21623e7c847108a068c424418d8312063442f43bb87ce0eec1c18140812f098405187ce800f01d404b8006933f0f0c1ba490981ba24224b5c96b0f9d025619380949317019408745ef8bde1742490c3c3124125e64bc87d692bf0f34499854d0c0223ca4a2c15107c1228626c83cd132224cc279801900ee179e04488a1115912b60a4894485af087416b4411882212b44c585e68d4f088435340df8722037a474c4bd06d905d60d68174875f0ecc1d7838a85a30a8414282d086eb239406d895e84c7146436b82630db623a430e899d04a60984365833909b20f041ec811b07de173c2e8858b11ce05142a288dd047a235c2818991125a17cc279849906ea130c23c808508220b5429048e991d2146436b48e991d2267628b86d891d3248c32a839504c61b6c13086cb09b60f6412983c111d20fb408d83750b9e17441d2854511ba24cc09785f309e6037425082e3130b1b544c0c8ff0da125de031894f835e26140d9494581ea253a462c0930175217e0c5885e85af25141b1841705ad224626d889090ab215418b488f810e0c5c447812886f312f445c414591ce042423e832702890c7618e846f09ae12ac23e83790be9152e23783310a952246462850290b7095c13b4855911e24b2306c1ab136917e642d819910a901c608a80708aaf0f1c44844af83fa214217cc2f90bf1102e27584ae80f301e4018851c8043008420544cd81a213320d2c0d10349154e1af852507e10aee2ce85b10a820aec2f2454f843a263211bc1150786153a04ac5570c1a154c2e0809508fa08da2b1c41b0512158c0b240a7807a029a4b5c15d02b603d449c495589121244409436381ba0d8a4a9c21d00e124c649884f2928f053c1404945878e279a05ac0db043a02d409485470a8a15042cd8101017209e205ac0b7016a22f613c88bd02010a2e042851d0b4e0a2a4a1c4bd11fd24ee2c9825c82570f1c06e812a926b0f741e3835502361f5c26d89808b6b04542da492f824603d40a481409253093c10a48c39392230a48fc05f021d245625e88fc9223244405e4907812602b40a3825304ed231e031810e915312844f6487f86e6272a239c3d708e6255243ec2f9133920a607a882890f3048c2728265048116ee0fe85ba90ef241c1f640ab8156040a43ac2db014d18fe0ef863e891f251433e403b81ee00ea243c259022a135c471837d118d1216247848710ea121443b448f90f221f4247887e91470f1c494488d829224ba2f8c3d708e6254a2ddc225114621422a5c3cd010e12ac2ff854b0b7625ac09743798212239c2f8837909fd0f461ca88e8867b0f4419e4867837a004a429c88d133d08f626c823c8b43168413b484f8be6078c2508216907f24d42064829829a04322b7c21b0d4d0fe61fc84010ade05a2413c43d11511e3e1ac83b107661e3a412c821107e081c41b440988121432104c4210535080617282b1050d07ae2b8855d0af607aa0ffc1ff104a214c101884e83ff07fc4138201105107fe10481ff10cd23de06880e490a312640f4484b8832082400f81668e77103c0b345f78316059a037c25900dd17961cb89148b7f11bc1e684d70bca17dc2df413f868604fa310c1df03ba1882301c3cb079a1cea0cfc19f008113362b48577135e0ffc0f4437b911e24ca0bac027084605d215dc37306f60aea1f5c4cd07d603ec0a34549831e05e225fc4d704b204542a4827706fa180a1d4c10911ce08da1a3c3cd11ba0d1c4794341910622342f94191909621440c88846862f0efc19783ee861b0d5c1ac84be80d311540348340846f0c3c1868379127504fe051823702a20ea41d68317070e04fa2ebc1e10bae263a46ac37111a9224606e806e8273096409c440988a21134481413991ce1f4409c41db83b625da1b0c3c107dd0a3e25c828e846f05444de41c1871a0d82007c2370812003c0e0460b872e23da2dac3c10b6917662ec836685b30b6423545958782247c4e5444b83be112c05e82bb01260a7c1bc8943063114161e0894684b7047447387d109b6096a240c25908fa14121bbc3e509010c9604a832511220fbc12985cf0a1a1f4408484770b2904ee4e685da827304e409d83a306ed0cd619a860a91230c941f788910b9d0b2615282c892ff25fc2cd46038c061662282c7d111ce140c28283a3136113a60eb89c303a102be05783ee8993139c274844f110a132426944ab89ae13ca201c35b06b207ca16bc40309550516282837902890aa616b82a88e6b0ccc39a49ef889e06ca448c1090fa2025409d813906f62242165c0690596043a109c16b042518f619983390c7927b61e088c293d7016c08744fb88e613ea4a3c88d09e50d861de8360928b0954365491b86b60d640fa49118086043a1f1c3e312350c2e08487d107460e7c185429185220da22efc095128d16562ca8325128916561bd830e8677177c2ca42a385ae0cec151448185ae1204206888512211cd6191873493d3) (q (ReplayFast.packedGroup 6 0x26600184d280671fa403b85750a6a1e0c13d803304d6142c3fb8037891207343fa4033826604f43ae80ad006a0262012c077004a00dc3c687710fd2084401987f8806f009403b81f7003600dc0688770806f0fe40f581ba804b01dc0fb8037004a0792028c3590882060c206816f042e10943ce403783ee01dc01b855900461dcc3b38211004a1df424c81f703cd013e3a7803d8352134a01bc56d036d00ce0d280258afa15cc0db4023803606540b0401f8f521ed41088786802f005c00a87cd06ae0e0c087876d0bfa0d7c3364015802e007c0b580230ea20bac041800100ee075c105873d002a1d1a011c08300020d5c1c180b303ae082c08780250342008c3bc835f01fe1942011c01d00ee008a018c56d1159009603b87f50ee21f64175801586be0052011c2eb0bcd007e0b58017003e07343b9401f86be07341c1810f06ae1fa43a686030342194200bc417000201dc0fb81ad003e008c001802506be00c416e82e710061ff44d682c7002e15c41cc85e9081500c603b85eb0b4e15b44d68802804b007c3b94023803e020c0eb401f835a0a0c04183b106ae0e9c10581cd049a0c1400f80230fb21f8c3b787a50f960bac1af818f0d7d008e00f8083074e0a0c1d88305035a008c1af87710eda1de41758769031e1ac2011c083074e0a0c1d88305035a000403b835700461afc39c801503ba1db2011c1ad06ae0bac3ea87f5003e1ec40c786b4803f06b44da4015882e17ac2d385250ada22b43fa400186ae00043c487bd002a007c0ba82c503960734108820b0f7e1d4c3e287c90f761dac3dc84170aa500563dd8015003f1f0c00087890f7a1edc0e68180802b1d0c00087890f7a1dac07f8383021e1edc0d083b106b20d5c1d38423003e1d4c00a81a9087a1944206802304221f241af87bf005a227416084710605008e3a987bd00021e241d883a70a4607343df83050f8a0bac32740158f4600cc00a87b70166068407f804f0a52008c20187b903f61332011c7b703421ef4000878903ee082c26687b8803f00043c481cb0f79005e20e8456800710dc00140018f7600043de400386b210744b640018efe1edc0018017018e00043d18025007206541ab8023003e1f0c0d582c500da1efc0e782c7033a1f1417287c0804700043d18039004a031c156806d03561f0c00fc1cf0301005e00187b702be0d5c3a1801f0f8606cc00b82ad05660ad43df88f50f81005e00b81f9032a05842b0852d00021e8c24680230f8e26a43ac401f8e86005c0ca81f900021e8c0b085610b5a14b400f80230eb21dac01880ff017100c63b5843d039e1f1420a85b3014e1efc3c78289083e0d7c3e44023806202c4028401f8ed61d0c00b81f9032a05842b0852d003e0e0c07f810f03e61efc15887c10192093449f40038f6e06540fc80010f460d5c3a9801b02c21584299852d006e00f43a180b300460ab406187bf08420a5416e876b011203fc001804e8187006c0fc81610ac214b4299855f0a7a1dac07f804f00060014044828501c9008e059802300a500f621e875302be0d5c0d582c50f7e075420e8457055a0b1c0ce82e70f8100de3a9801b03f21edc0ca81610ac214b42d6853307620e9c3e1803704fe00f43b580c30f7e05f40cd85eb033a1f2415784f70f82032c1f9815b04020c140c5420187e60ecc1d8835906fe0e0421283510a3625a418c813d0a19066e16e82e70f82032c0c5417d8f7e1f0c00d81610ac216b4156848d033a00843e382dd05d61f243e2816789f210944cd40c381860b0c24a87c0818700a41ab829b084e060201ec7c30f6e1d4c00d815f06ae1d0c059804f00a6075400182ad056602243df82dd0ac900de3e187b7006e008c3a1403781fa1d4c00087a3076a0ec41ab835b0072059c01e87bf0052004c04080c3006e189416180b70f8100f63a9801b03f206540b085610b5a00043d1835706c60fc415787c50f82032c31280ad0eb2241401e416781ba1daa01ec48d0f8d007e3b5801f0f6e06540fc80010f4600f43a1817d06ae06ac06e86aa803f00f43a1876b003e07e41ab87b7032a05f416287bf0836059c2af85870449062e1f9835282fb1edc3e1807b02fa060624887c4807b1dac0fc80010f460d641ab83830086066c07f810f0c9a198c01e87c910960d7c2b087bf0a5a01ec21e84210f6e07cc206818b0ea602cc02982ad08e206020f9c3570056082417c82ad01731f0405c805280f70e04269403d83f20e0c021810f0ed603fc0cd864d003e00043d1815f02fa1f144f185610b5a14b40f98753007a1d64018804f01621eda01ec7c500860ecc1d8835b007a01ec009802b0f7e08043e080a708d60d644f741f382fa020c0c5c15f03a905f627c830c804703fc3b540018002106420787c909a21f0a000c0010ace156c0fc85f7003e1daa000c1f903160d5c0f985770ab20004219817d0f860fdc2fb8023002e1efc16287428003062c1ab8001006617dc39d874308361f0c16287be83f307dc0fc84030f7107ce0c581790f7a062c1ff81f3060e1ee20f9c35906b607d412381f28c071dcc07f874c8bfb1db407f8744861b109418645f985d2202a22ec45d1356229c0dc450583c2189a1edc50507b503061e988f8814f01ec0608311014d17b624786cc833b008c0ce45df802a26ca2b1c38d1211104e1e684aa86c7) (ReplayFast.packedGroup 6 0x22242b0800d0a66060c04482dd003e0bac14b87ec8043000c0008005002b070c3f44005800a000c00081c3000a000c000846906b200540b9840c802b10dc00280030002071c01040058106001410c81d9005e10c422081f7002a008c3c840158ab215a42a487a8800b091c002891b042d00160018001048e093412781c9003611a40fb8005005a06c40c68015000211a400284a100fe008c2b08533005201d4056808907961ab408d86ad0d5e1ae413984d90b2223ca016c0030002091c2208889001a0612014c76309221d82012c77905d61dd200ac79d09221e62002c35912e1000e0028015000600941068028804b0014001820b002f06d404181d48007020c0da81d1000a083c00181b50702201401280170ff500961ab802d113a0bdc1608021900212443ff4003800a07dc001820b041a00c400d807b004a00843f784930fe900963ce84930f2d008603b8023032a15642b0856d0a6614b4456807706ae1de440780b70112008419582c5004a1d4200dc01b00321d9a018c0050006083400a802987020262001c0030ffa124c400402185ce17e200fc7f505d21fba001c7fd002a000c24a87fe800b0054002876f0fb600640da8077003e1e2c01985610a660d5c1bf802100621f7c05b808905ba0ba43f1829d0aca00a400182cc806707dc01187d8806300840da8077003e07dc0198031084e093c4cd40318f161f8c44c80310ab100ce0da808305ee0752010c781036a01dc00f878b003207dc3ee841b02d215642b085330b5a14b401087e70fb20654019819d01120ab405480b7015a1f7c3ad831107e60d42019c2dd05d6059c3f140218f0200641ab835f0bd6021c17386250fbe032c06287470eb6065c03c80d50bbd007e1c082110fb21f9c00f87dd002f005c269401f80320d5c016889d05ba0ab400f80890a6214ac01087470342009607f805280430d5c16282c30fc212543ef401f816e02cc3ef82c30e8d00560028077003e008400a820b0fca1e9401287d8802b00143ed8021003e083c03b81b506ae1ea440188050fd2063c019845d0ffe1d3400a82c50ff5008600f807703ee00843cf878d0f0e00964d6818f086a147a010c01b00421564011804f02c1008603b85690ada26b43fb87b3032a0f7c1fe8178803f001403b81f7003e1dcc3b7877b0ee2082c4d680390ecd007e002802500ee07dc00f802100a2083440c87f9007a1e82028c07710061fa43c8803d935a00e645a80228043083c1058804803f001401281b506b20d5c01c801f04161ffc21e8423002a1e3c20687fb08e200b200fc0050072128400c802500ee07dc10c803d135a15c42ae85850b52008400f878c804301440da808303ee008c3cc843d0f2609cc0ea841d06ae088c0c381a10e7e0b143ca8457055a0082028c35906b608cc0fa403d80ee0d643fb879f1026008c21e85590ada06e422c845b081a107440a403989420e0444a4033891a200a012c077036a07dc3f287db135a15c42ae87d900461e2c012848d0fc1009621e8423039a1e3a00fc41902d1001600f800502be078c03b81b5010607dc3b88217004615642b4856d135a1dec0618769088200bc0ea401f800a006c03b81f701a2007c4d685710aba15ec0b483fb03d1007e01c8005004a00cc1158229007a1fa43f58783003e1d7201ec03d009f06243d3403d83ee05ec3d340338072034400281f70fee00cc2208187032e26e43a4403380ee00cc4d3403981a2001403b81f7004600ce2ac856d0aee06e420081e8805f0d644b7400583ee00cc002876701a200bc3c380c70afa07a420083ff07be229c2a4402f800a1d9c00c803303c6085c03b81f706ae00bc3cf89ad0ae215d4295853b0a6600e439f80b3034203fc029808911ee0ab416e828508561e5201cc48d0c1a1e62017c217036a020c268802f00720754236846100a100be3cc81a30ece0e0c39f810f036603fc325400583c606d40418359005e001401e8215100610b4220840d08c2075a01ec02f000a013c01e40b1834e26e2027c1f7042202c41c0804e816302b403b83570ef6206400c8499016206e42b885750bd214cc04482dd005a226c40640b188b602e201ec211006600bc002802500ee02c401e877b10320344257857d0ae622b405cc1cd102900f61088381007a26a2058c22b04521d7c0588131003e1e12058c7650eae09ec134401f84f622ea002c033005e07dc00f818f016202e4063857d10a2001406881770ef2159c45288ae818f15ac2b980c38a920ff41ef40b9816206d404181f7017208440eb40b98efa205c06888af0ae215ec15581e907fe1522058c1e303ee0d6421480b10172118420684310a92159c2bc88a507be10040f480d10ee608443be40b99006084440c40b18942073410a401f87021ecc00f84a1016202643d840b1836a0d5c24984910f5a1ebc00a87ab05822272017c03300ee07dc4d685710af60aac01780b10ed2007c06888508163063c053c43502f100be03b89ad0aea11dc0588173005e10f4053402f80ee06d43c781cd0ee600640688527005e060a058c1a9014f01ec1088037891a1ffa019c0330f1a029c01b87e8814f01dc0fb87710fd21fdc00c80d1042211043fc80a7030600bc42885270afd029e1088381007900ce3c68025045608a403b83810fd21e9c3f58211006622b44d687f50fee)))) (q (q (ReplayFast.packedGroup 6 0x1b5c003892301c2143c1c683c707da17442a285cf0b16018c4ad888701ae1b1c3618021046e08f41a08167009d03861c683c707da176c2d1848f04ee077406386a4800f22342878007005f018c08a86c1005e1b62031c67b01de1a2a003c50f111a0e341e383ed0bb6168c2e888dd0a8a173c05484c70262128426884bb096616e406b80e100c61a940ee827704a619f436c8315022a13c44358969025e1b4c19180070615018e1c683c707da17442e181310942070414184b3097622342638063021e0b2c073838d078e0fb42e884a10b72038406b85450b9e04243e880a901da045409b812f0db21b3c129831508ee25a408b86d281db12841c683c707da174446e868b0d0613c419983a31162020c123816b01d904c61c683c707da175425a85db0b46131c26989bb02321a940ee8447098e09dc129831508ee125c19983230d9e04c43694119848e05fa018c4d9023609dc2cc859b0b16151446e8030822f0b441508321000e0c3a077c0e313310076288801c8113131c20484d2803b195400e850f011203741c8827102ba1b5c47288c90ba2151434b85fb0d1e04ec12388208113022406e827102ba0994411815f103d007628880ef0caa0074044c6d7008b23942e885450fae1b2a00ec4fd0dae019c2b183c711ca17442e18203082e03742e985410bb6168c2d888dd0a8a08a409980a909fa2494490812909e6045c08c801d08de0224298852f0b52164c143848b008a182c248825f04ed0116022851c82c3028c19f40ef82c21952018c031045d006e12a8115025a257c00d85430a8a1f442cd88db04ea09dc077816783ba16ea0b0c67d1192144436b415f84e620720a0c4a110d504ee3eb867e826311444b44107909e08f2080c11b025d03fe132896a81db07440df89ee81d30cdc01c40e5848e084a03ec07d03a503660b589d680d711bc198806a81ab06d44df40cf80ca033a068c3c3131d0316062898e80ef274c10a405f8086017c03b40cb80be06ba064c339131e176c29c8910818f255c0b5897681870c8c1d440998942026205fc3871271025e0a780968073110c2cf85370b3a15040f080490186179408080bf0072112407480ed01b20a2a062c1e10275030e02482bb04f102f60ec81d11232270205cc39510ed02de195828505e102ce19c8975110102c626c83da814f02c405388250016126a058c837106a07ec41040a7904a257405340ad8476127412040a7906e20ac10288208133137c1eb84fa80bb054c02e811280ff03dc4f5407b83de127a03cc3c1132a0cb44ac40678db2143c36d4035866211bc01a406180ce0e1202dc0f5021e010c030805b00ef02f413b809304a6119a029c35f09d901462728242809f047412a89dc807b0f344664039872e16c42a08107057100de1e983e2806b0e841d1893105e500b608d839a805321fc09b4017802e08ba00ac33900290036289800c804b0cb44298994802b0f341f780150ba10036288802d0052003426a871d0b9a1c6c1e683b7002a17441f783e906720cb438a8631004a1c5a019c3930b2900c64ca88a0805f0e34467402d801a1b12014c4dd001a144c3754025811e0a42011c3c30739003600686c080430fd433d400f83c2186a006c4e509c207c426e84e504e2094400685070a12003c438886503fa21cc268886f091a218200dc933131208f2006c01b0daa135400685110b9a1b5a00dc4c709ba1394138825109c207c427183ab003623e426981ff089e148a00dc4dd09ca09c4128800d0036008425086550236260c2f940218972144425084c704a60ee41d983e51206008407a814102920ebc21c843f054a0a9c1a8848508da13bc2ff88ef0dae18741e6898e80431394247401f92fe110a00dc4e50d9500561e684d50756237449b84f0801f1424434400d89ba1b62002c9b111ad000e2448412800300140118025000600040fb800d002a006c01081610ab215a400f881503da134410b800f014e1ec200fc01f004a00140018001046a00541ac835b12aa13440fa8216804b008c0028025000a008c0fb800d002a006c01081610abe161c45587f509121fda012c80709122022011c01f00060724000401f800a007c00a84d10431008600a8021000a0092010c015000600040e48790803f00dc40140198ef2205c1af880a802b000c00081c3003e00144008489100500360068189031e1e34006818f00060054000400d801a00643d8800509121eca00cc019003f000c0e38000803300343c381950f4d00360c38005000600040fb8357003e00640108023104e10f40068029032a065c3a482c50fea226424485610eca20342998075015a0bac0444029887a0034012c79f09121e72006c3590019008e0108023032a06643f840238f32068c3c64021804202c400180010046070c3a64023800600040d080148043000c00081c3087a1ffc00180010386068c3f4401f803e10f43bb81a30ee1007e0fb80030002007c058873d03421dc200fc18706b20d5c00d87670332065c3bb873d104e10f416287550eea01d4056841b02d215842998089004a003623185c6800b00340028770801b00140018001001a01fc12387e8801b008400d800503ee00343c6875d031200d40b085590ad205da006c02100360014001800103ee0d5c3f481c9048e1e343ae87a70fea01d405684411132) (q (ReplayFast.packedGroup 6 0x1d61e985d880cf0a3c1e983bb06ee21d201ac087006a0e6a00dc01b00ea019a03bc3cd01c101d628a86d9079a0362037c3ad11f901a610e86c080cf001c00d86d506d613f4044406193be238c13a837d06e2041200dc01b0063144436d401b800e006c018836b0de9017e22684d28063006c044401f865a0fbc2e885af11ba018a00dc50f00be00c4027806104e2094423f806900361b44196806707de12b40a485d10b5e237403189d51061006e32e84ad003e006c13c859b0dda1bdc46e89950dc501a603486d711ca174436c85af11ba050402d40698e461bfc011871080c3248c23f806100d2019c491865a80d3248c32e4061897a1b5c36886d911ca174446e85af00b5017e027803108fe2234030865d00be019e19683ef0ba216bc46e865f00c721ac250803c80c31b5c47285d111ba1b4403084a110d6019a030c8e50ba223742d7805b00cd017e446865a80b70cb401ec46f05da0a0c1b64031928a248c003803100670dac36a40318062013c01e865d11fe12842f1866f0cca00cc3344057894223fa01ec04f12861b5c47285d111ba0f0c47f84a1007a036c38285f30df900f62a2853f007a1c4a027c0070da900c60188088808b250c3644031800e00c4047809d05b606f444940318daa131c1f3835712020994018812307a61194241843f071606444754031814602fc0b0401b8d6e086c381400780361454003401f8a0a12b42034007803e001c36b86c1110e19f200fc007003e00c436b400f801e216c3614031910617442a283c70d82038c29f86ca803f006c00f80070dae220c2ed85a3071a0f1c01886c10ade168435284ad138d00c644185db0a72094c49786c10062038c12580990b71001e00d86d7000e220c2e7858b096e13ac02d8066800f09c402280070036007c13682490dae13ac033804f00ae056c41d405781fa02a402b867c809f09c43a0867c808b011400f86d71106173c2c5801b096e001c491804f00b7093c365811b09b6095c03b404f9106176c29c85a30ba2151425b83c706ba1b9c315811b0202078419c804f01061bc4127821900b6227423940458036007c36b88830bb614e425b83c7124617c401880c50c3900c6138825312d6187446286d0803f195400f800700620114464867c808b03741e3806f0d1100c637c88c90d19007e018801f008a197444185d10a8a0f1c32b805f0ca50116003804500631954003801f0db61b5c44185d10a8a03741e386c1043a228c492898d1182175c1d080e704a618741b7893901461b4a00fc01f000e045c030801b096e197444185cf0b16195c08d84db04ae00c41164061800e007c022c117008a006c27580d70dc5007e00f827102ba006c12489c71061007e32a800700361b6c06e84b7078e1b5c44185d10bb615142e185a3124a04b409482030d4e0e8404182830d4a0dbc03086d30d9e007c19486d080bf038c29f4057910e220c2e885450b9e1f441c683c7022a09642408139025e1684478896500ea07740788225013614d42c4403183c624a2017c0f700ae044200fc3d711f5006e00f808d00be001c1e3801b13b200bc372811b0df6095c314889104ee04943798599010e096c377868b029a0cf2017c0070dca1bec12b8277005e197a00dc01f01a6006c365854b03c2135c1ee83c706aa046c12b889111c2049413b847908f611f425184a5010a166416a83a48037034c00f808d00be018c30f825701fa00c40ee801b1052184a031c61f0262183a001c4d70a861534001401f8db2037c046805f01a61874076810703c212fc26b83c70d1e12a44bd8063003e0dc41c78607043613fc348867908fa01a2083c8bf04a6041c36040ed83c212fc076867c80d301a434a40ed83c20534123883081bf1b6402f83c701a6135c30e81e10caa03741c880df028e03b436086a5094204620a3c221008e22f2031c0e300c504fe12b86e48277166c2aa40d782361f5c12b84db126a13d42a185470a8a162c47385c50b3608bc116845f09320e441e3850104ea130c16b401b84ae135c1e388d3090e006c18f80d70b7504c626b87d704ae150c2a680310007239c30080030a05045e37c866112f21b9a083c3c7095223544bd40ed8b7a0d9202fc6d9011a0f1c13880d301c21d0446984bf0aae12a40ee86a50caa017c36040e18cfa036609f815107c21b4c18e86d081a7001c36d40cb8a9a1804435408d800e0226138851a80c712a401e405f82aa0362010c58d0041013e1978087116100be49587d6803b237c4e540078a221b5c003801d009e143c017404f878e013c30e848f0189013e30e833903c213941c683c707da175425a84c7018a094c18a8477092e111c26984bb096619f419289690da5007636b801d0a1e1b0407786d8803b007436b8007009e0e341e383ed0ba2151446e85db0b46187419c81e10a1e03d42ea84b50a72131c2eb80c504a6017c04481010d4a018c488850d0772241a044c1e1098e1c4c35680630a1a13541dc84f1028e1284049808903b61c3a031c4770e9e125c223819309a60634108885680bf007400386d7071a0f1c1f685db0b46187419c81e101ea14e4087895700bd013e07a838d078e0fb42ed853904e2048c272826512d60fac049804f0c3a0ce4488404f81a607840ee8619048e05ac046887901960164433402191ba041a003c01d01fa) (ReplayFast.packedGroup 6 0x163c47788cb0051005e34e8021066617444a44009818608a40008267001208a40128187000203f402f81f702b605ac01885ed107220b411385830ab6269c0b281631036210417d88428013031c01240018186017c3748025098e0f9400b80190dd603d403386d512460ef41c6835501ea0004064831b01960f64033810f021a0b1415f803b074e0ec405d89cb0236173c2e880bf0a8a04bc17087168003046c1c680cb09b2094c07a805f0c7a25cc45885cf0106162c11780b1036a11b40ea810f021a05c404c813d001201b4000809b0fa500663758017004a03d426380670daa248c1f28025098e0274064831b071a032c22883bd07b20d54033810f021a0b1415f803b074e0ec405d84d10876220c00c85cf0ba202fc2a282df126602342ee40c982360e3406583bd07b20d5403389731162173c04180bf016211b4171810f021a0b1c16282bf060200ec04687d2813b046c263838d019613641de83d906aa019c31e89731162173c2e885d30106162c05f85450b6224cc058846d05c6043c4b18043058a165422384a106be085c15e80990e6602742864017804a03d426380670daa12b406486eb04a605ac1c684c70196115431e80b108da13644b985cf0b16046c00b88b081931bac01284c701ea019c06486d48197134c25085948193046c26c80f5123e12b40b5838d0fe618f44b988b10b9e020c2c58957016211b40ea89630c0a25f423340258a26009200ec3c10039009602f86e90cce1c7c06180c912860e540128716819323942e885450daa046c49040c5856e0302061c2470db902fe26c811b074902de043846f016d02ee17e81cf05fd02562378094816b11bc46e80948147047c09b4027804e257204ec3ab1281026e1a882a906a5026621185aa8077042c1c5400980da00ec0044095879212aa046c63f0d7902261e688c280f7025423e8597064e0df42e08609127900e6442803880ef037447f86d480eb020c06a407184c6251a034c3910bf5018e00186c480c31b5c02fc51900b7000c366405180061962027c96703b101160b581b0807f11f406140399326090201ac4bb08a500ce273807a8037131c204400f894201ba003c0e70205000e00d804f001e001c33e80350a220f3c48a80330006078425f86da800718e4001862c806714441e683cf122a269401980390db6000e1e6811511a6121c00189e880731c1c37f831d0e0100d628a86d88067055421740078036013c003803f0a2a144436c8115006622e425088d30e0e19c439280cb0b6d00ce45c84a111a61c1c338821d01d601c41cb85e30e41000e12c8003097d001e00d8515001e00fc027801b000e00cc138889702ae011403b869680670c6c02286970c8e1a3c1e6821d0066185401a80390d26178c348403386860d2c1a48032808b144434c403f80360de402740338d221a542df86928037006c0038032805b131402f401b801e006c016803f04e2056c33e86d7008a0f0c02889e10189014631c85b50c6d011600684c70786187406281e1131e175c19c82530ba217542868545096a11dc4ad8497088e043426980f309361b040fd882e807f00fc36b83c3008a175c0348654808b045430886370c5a03ac1ca8952807f1a241e186150c8e1a3c10e85d6806312f44a188e902260e2403a401b84e2146c007804f005a006c36b867d0db2007c01f86c10da21a942f1856f00621b3a01fc01f0da2178c367839f0b9e1f44463895711fe064407380f311b6259424d86cb04a600fa00fc3c3003d00fe4598013037a0142018c8ed073d006e027802d001e1b5c00d80310ca900f647f865a806303ac2a786c080371b5c345801b094219141e183750cf5006e00d8644805b013c36b86d9097a250c1e186d1065a0fbc2e885af11ba00f200dc8e50ba216bc46e805b1301003e01f8515007e20a4003801b007e00c4027800f005a197c09f837900c21b1a016c5110df5003e01f804f000e006c018800f005a018c007865704e20de412886c3043a02d4408402d8a2202241a3859b0cc2078401682790de2087402240898a221b9a007c5110c56187c12b83470b3609dc13a88d9043a0de4007406384ae0d1c09d403190521b6432a80310daa0de430e812307ce152c36086d1043a018c07486ce80c70d14146836709621344164806280c3087406d8060807f001c019803e810b0c5c42a80850ba20e8c14188dd078a13c2042c087062e21542e883a10b5e0bba01fc03f009e022400d86d7010a187436584c701ea019c1e185d7131e174436c86c10a8a237429f820711e502161e189c70c3a263c2e885450caa021408d8023125a1b044a186d0810b0f0c4c785db0b461c4c01a82790da208744a186fc80cf12f403388e880eb0a6426940679286268a01fc0070daa0dac003801b0daa00fc044406386ae0a3c1e98885107d00fe13880ff0126023401f83c3065a0fbc2e885db0b5e237429c8063017618da01fc08d0786131c4808477024609c407f809306ae0f9c03380f507160a7c189803f087e01d404281e10191019e263827101fe24040ae806712260d3c319866b01ce0ce42a7883d048e1bfa046c08d079618d401a8726811b131c480812304e203fc1ab83e7011a03d41c5803f087e01d4391408d81fe0574391806784ca21ec07d812309ca131c0338900810b1904191898707dd))) (q (ReplayFast.packedGroup 6 0x8400f84bd003600960df823903de12f4000817102e6071447f836d006600b401c401f897a000409088fc8013144c01286e5004a002400b8035003e1cba01ac711065a0d8405a85d0804b00d446880250df500d602480258012014446880790e4900262898008802704541e184d713da022400e85f50bfe0dcc3e888ef015e04d2004c01300121b92007c00f006d002600b85e3002e004c01280090dce045426b807b0dbe00543708393006e003c00e40138026019c012c0410cfe010434580138012005c01e88dd00ae17ca004c51300261b9c1e18041002e004c0048025009e005c2f188ff094216541c98720804b0f4c34d86a30c2e023c0a985e30d3e0e4c1f48333016217442e9846d11ba16c44e788f30d42128415080c1018a0a0c45b894a8013004c00b8025022a0024398863b0cea023c1ca80eb11ca00a448585d30e16024c2a084bd06ce030403b872d0206010c02680cd0d760bdc01d40098df6005c2f180090cee0e4c02b8594804b010434d86a300121922009c05111a2004c37288d109ae187c0a980cf002e1c3c1c980570039004e02888d10dca0144012801711a204541e980350bc6004a01ac3c307d2174446e8017115223f2009c0350e1100261ca80090026165201ac6730e5600a62f788e4804b250c00bc517000b1b5400288870daa00140778048800b1b0436c85130db6016c01480510daa001408a84d707860e341f685d1004a0d541ec8521059e173c3e88109064e239c36980170d9e1b44151888b08ee024c02f84fe804b0e341e183ed0ba22374043846f077e014c2e44017800a0ce426b83c30daa0e341f685d10bb614e42e985b111ba16bc2e788e7000202a402080b7006a1b4435280e502d607bc02284d1099e113c01280168097239c23e814506de13fc169825d0986130419d404582d6172c022805900c610140de80a4806b012c2254017802e00d423881bf09920b62027c8d10e5100a602780290d85013e02788d100520152027c029009d019e46885130df500a601486cb11a2011a031c001003617840e9402980821a2c36a838d07860fb42e888dd0a8a173c2c58041005219fa02dc0510daa0e34002888300b6195202fc37d1215016e2e985410ba215142e787d1022a0374075890f015604aa02ac5130d91001602a86d5110e001436040558a2e1b540028049008203bc33d40058c3a267402880550daa000444185cf02a60014023c5130db5001647387d1022a011c002405580a21b5444185d10a8a279432a4051808219f2013c0270225013e020867a80930104345404784a60a02014c001078600a2020c00700b500fe1e18084807b1744068402380fa0762003c14b00061b342898517000e1b62006c1bd0159001e0038023007a036c4cf8069111e12844c24007804623942e888dd0a8a003400383c3007e18bc06d899f00d2249427984a10daa23fc2378642807f008c01f80690daa00344cf84a111fe23942e888dd012a188a01fc00d000e186a01ec0070d8100de1ab80368047144c28b865f0082008c07786d501a2174446e806b0cc21694250803c8047183c006c049008e001c01f800d0786000c263804f01b6239401185cf0ba204242a288dd0e1a048c28789010e3e11dc4cf80690b6e2494250871b074213cc1ab846f0e2e0f4c1b383e30e2a0c2438c404f808e0142024c00700c6011e289803e8083001c329403f80b6053c00386550082048c130809707aa050c07380fb012623942e985410b9e0e5402380db043e040c02186db029e00fc35980a102da253a023c707007e1c02020c65511ca17442a2800707861b0448e86ca800f001c02d403b80022712019c89f009d00a62f980290942078c01040298236264426c84f300ea08c2012c46908c2074a003c513000d008600082148037000410c401983ee029a00bc033089e134a003c517002e001c00d865f0032000431481df02fe1aa200bc6db0036195400388e50ba6150400c839502660f0c00181f7002e08a430e81df005205ac01080250086040c05c837d04460f4449d85808053077c35240258002037410c84bd0da9001e36c801b0caa009400c80070c390086130816b0041001e0038043008e012435286cf08aa172a003c33904c223942ed85390ba615041ca80b31342024c368893900ee001a010c94f05ea0082012c019002f23942e888dd072a1b2c0048995002d008607d89388037098c00089468033128425e85630da900061278000802f01dc3684001849a0002009c4a100ed00261bd89ca8003000402f851a8003000c289805f0dd2091c00080130012017c0ad86a504ce17b431088328027131c00480010026134c25084bb097a084438f86a504ce005c3a7818c802f0f9428683b309aa240c020801d088a0a941c687368027000400c80250012134438f85ed086e07dc00b81710132006c4c5807f08b2039c079801300e61a0436e83c109b2047409b85510fa2163446e85cf045e08b447984f31106126420840178bda005c34086dd09b2047410b898b03c6039c051401b82e6082c265840c8033131c012800900020f9402f82670e9617b4286801b09a20eac1d983b707721c7c48a86a5002e072c0b9820b02e2070c0e6889d060a240c02a843901ee004c040809f0e6a0d34436885d031e218a00bc9d10e1a136400b811d045a) (q (ReplayFast.packedGroup 4 0x600685190dae0014000828104a6002c007c01f0cf9002e32f89270d2d0006003800112a20174089810d005e002c03280f3011600cc1b684b9004e00b2006c51304dd002e003808f12a20174089810d09d203cc0de8916800f145c36c8519000e002436b40078dae001c00b800b02d612f400d400b802e001c13880470c3a002c08a803f00f6004c00a800d0da1002e020803f01a21a142e8800b11ba22a41b3400d801e1b4a005c4d707a60a3c1ab804104520f3433d868307260cd400e85cf0942129c264806f00960f8c34340078d4a004413f85190016001c36b400b8dae00440ac8009002e004413e800106ae0084006800b004606341e984d111f9004628c80110dae010433e801f0db1004628c86d90032091400840198dae005c01885130502001c12980250f360064347402580321c1a008c00900c1003609380110019008e4db819e800b0014030402180520082005c02300160092011c0f90179002e1e9823f0242126c0de800b0122008c212802c8053148c4ae83690016126c11f402587a60db40128293005600b2012c0910046109c01640218a460db200fc115003e00a432a401f8d82005c004801f0003000425e8031122a006c010827d004a0482016c1d103b206fc23a401f803e094c08a890d0ca9007e00b84bd0012) (ReplayFast.packedGroup 0 0xc366851700c2000412280088003001c03880610db200040038153001d)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14209 : (runProg 6 (evenMask 217) (s14209,get4 s14209 0) p14209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h27 h30 h56 h64 h74 h78 h87 h88 h91 h92 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4373 u23 23) u27 27) u87 87) u91 91)
  have u81 := (R (R (R (R Z4374 u23 23) u27 27) u87 87) u91 91)
  have u33 := (R (R (R (R Z4375 u23 23) u27 27) u87 87) u91 91)
  have u97 := (R (R (R (R Z4376 u23 23) u27 27) u87 87) u91 91)
  have u14 := (R (R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87) u91 91)
  have u86 := (R (R (R (R (R Z5419 u22 22) u23 23) u27 27) u87 87) u91 91)
  have good : Claims4 f s14209 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6586 u30 30),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1316,(R u49 Z2499 49),Z3879⟩,⟨Z244,(R (R Z1672 u88 88) u92 92),Z2830,(R (R Z5225 u23 23) u87 87)⟩,⟨(R Z586 u16 16),Z1992,(R Z3234 u64 64),(R (R Z5591 u27 27) u91 91)⟩,⟨(R (R (R Z984 u81 81) u87 87) u91 91),(R u107 Z2233 107),Z3581,(R Z6250 u16 16)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z7179 u16 16) u30 30) u74 74),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1430,(R u113 Z2551 113),(R (R Z4816 u23 23) u87 87)⟩,⟨Z331,(R u43 Z1789 43),Z2946,Z5297⟩,⟨(R u109 Z659 109),(R u56 Z2055 56),Z3321,(R (R Z5679 u27 27) u91 91)⟩,⟨Z1006,(R u45 Z2310 45),Z3618,Z6342⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z7370 u16 16),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1516,(R u113 Z2614 113),Z4876⟩,⟨Z383,Z1875,(R u43 Z3011 43),(R (R (R (R Z5509 u23 23) u27 27) u87 87) u91 91)⟩,⟨Z773,Z2080,Z3434,Z5972⟩,⟨(R (R Z1094 u81 81) u87 87),(R u45 Z2332 45),Z3684,Z6426⟩⟩,⟨⟨⟨Z182,(R (R Z7652 u30 30) u88 88),Z182,Z182⟩,Z1601,(R u113 Z2708 113),(R (R Z4978 u23 23) u87 87)⟩,⟨(R u14 Z477 14),Z1947,(R u109 Z3143 109),(R (R Z5535 u23 23) u87 87)⟩,⟨(R (R Z904 u17 17) u22 22),Z2176,Z3495,Z6150⟩,⟨(R u56 Z1221 56),(R u109 (R u107 Z2409 107) 109),Z3823,Z6514⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6618,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1327,(R u113 Z2512 113),Z3884⟩,⟨(R Z270 u22 22),(R Z1755 u33 33),(R u56 Z2844 56),(R (R Z5230 u23 23) u87 87)⟩,⟨(R Z591 u16 16),Z2017,(R u128 Z3241 128),Z5599⟩,⟨Z990,(R u107 Z2240 107),Z3586,Z6298⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7263 u30 30) u74 74),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1466,(R u113 Z2555 113),(R (R Z4824 u23 23) u87 87)⟩,⟨Z353,(R u107 Z1828 107),Z2965,(R (R Z5338 u23 23) u87 87)⟩,⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z2060,Z3351,(R (R Z5707 u27 27) u91 91)⟩,⟨Z1019,(R u109 Z2315 109),Z3635,(R Z6366 u30 30)⟩⟩,⟨⟨⟨Z159,Z7406,Z159,Z159⟩,Z1552,(R u56 Z2640 56),Z4936⟩,⟨Z394,(R Z1884 u108 108),(R u124 (R u107 Z3033 107) 124),(R (R Z5520 u23 23) u87 87)⟩,⟨Z808,Z2090,Z3455,(R Z5990 u92 92)⟩,⟨(R u86 Z1130 86),(R u45 Z2337 45),Z3733,Z6442⟩⟩,⟨⟨⟨Z187,(R (R Z7733 u30 30) u92 92),Z187,Z187⟩,(R (R Z1620 u87 87) u91 91),(R u113 Z2720 113),(R (R Z4993 u27 27) u91 91)⟩,⟨(R u43 Z516 43),Z1959,(R u109 Z3151 109),(R (R Z5546 u23 23) u87 87)⟩,⟨(R (R Z908 u17 17) u22 22),(R (R Z2203 u74 74) u108 108),Z3501,(R Z6178 u74 74)⟩,⟨(R (R Z1278 u17 17) u27 27),(R Z2456 u64 64),Z3845,(R (R Z6534 u30 30) u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6674,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1351,(R u49 Z2527 49),(R (R Z4739 u27 27) u91 91)⟩,⟨(R Z295 u78 78),Z1775,(R u56 Z2853 56),(R (R Z5249 u27 27) u91 91)⟩,⟨(R (R Z616 u92 92) u108 108),Z2032,(R u128 (R u124 Z3296 124) 128),(R (R Z5655 u27 27) u91 91)⟩,⟨Z996,(R u43 Z2246 43),Z3596,(R Z6314 u30 30)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u1 Z89 1),(R u1 Z89 1)⟩,(R Z1491 u30 30),Z2575,(R (R Z4839 u27 27) u91 91)⟩,⟨Z359,Z1850,(R u124 Z2975 124),(R (R Z5355 u27 27) u91 91)⟩,⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R u56 Z2065 56),Z3375,Z5752⟩,⟨(R (R Z1037 u88 88) u92 92),(R u109 Z2322 109),Z3654,Z6386⟩⟩,⟨⟨⟨Z164,(R Z7448 u92 92),Z164,Z164⟩,(R Z1568 u78 78),(R u124 Z2668 124),Z4946⟩,⟨(R u1 Z414 1),(R u45 Z1892 45),(R u128 (R u124 Z3089 124) 128),(R (R (R (R Z5524 u23 23) u27 27) u87 87) u91 91)⟩,⟨Z812,(R Z2100 u120 120),Z3462,Z6014⟩,⟨(R (R u86 Z1142 86) u88 88),(R u109 Z2357 109),Z3759,(R Z6468 u88 88)⟩⟩,⟨⟨⟨Z193,(R Z7773 u30 30),Z193,Z193⟩,Z1625,(R u86 Z2770 86),(R (R Z5001 u27 27) u91 91)⟩,⟨(R u43 Z530 43),Z1966,(R (R Z3181 u30 30) u64 64),(R (R Z5565 u23 23) u87 87)⟩,⟨(R u86 Z926 86),(R u43 Z2213 43),Z3521,(R (R Z6194 u74 74) u92 92)⟩,⟨(R (R Z1302 u81 81) u91 91),(R (R Z2460 u16 16) u64 64),Z3866,(R Z6550 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6702,(R u1 Z40 1),(R u1 Z40 1)⟩,(R (R Z1359 u74 74) u92 92),(R u49 Z2531 49),(R (R Z4785 u23 23) u87 87)⟩,⟨(R Z321 u23 23),(R Z1780 u97 97),(R u49 Z2902 49),(R (R Z5257 u27 27) u91 91)⟩,⟨(R u45 (R u14 Z627 14) 45),Z2048,(R u128 (R u124 Z3309 124) 128),(R (R Z5665 u27 27) u91 91)⟩,⟨Z1002,(R u45 Z2299 45),Z3614,Z6330⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7354 u16 16) u92 92),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1509,(R u113 Z2603 113),(R (R Z4848 u27 27) u91 91)⟩,⟨Z372,Z1859,(R u124 Z2986 124),(R (R Z5361 u27 27) u91 91)⟩,⟨(R Z748 u16 16),(R u56 Z2069 56),Z3399,Z5762⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R u109 Z2327 109),Z3675,Z6406⟩⟩,⟨⟨⟨Z175,(R Z7507 u88 88),Z175,Z175⟩,Z1582,Z2681,(R (R Z4969 u23 23) u87 87)⟩,⟨(R u14 Z470 14),(R u109 Z1924 109),(R u45 Z3115 45),(R (R (R (R Z5530 u23 23) u27 27) u87 87) u91 91)⟩,⟨(R Z825 u78 78),(R u109 (R u107 Z2140 107) 109),Z3488,Z6118⟩,⟨(R (R u86 Z1147 86) u88 88),(R u45 (R u43 Z2383 43) 45),Z3763,(R Z6494 u92 92)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7784 u30 30),(R u1 Z206 1),(R u1 Z206 1)⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u56 Z2789 56),(R (R Z5196 u27 27) u91 91)⟩,⟨(R u107 Z551 107),Z1982,Z3202,(R (R Z5580 u23 23) u87 87)⟩,⟨(R (R (R Z958 u17 17) u23 23) u27 27),(R u43 Z2222 43),Z3555,(R Z6218 u74 74)⟩,⟨Z1309,(R u49 Z2491 49),Z3875,(R Z6562 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z6590 u30 30),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1317,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3880⟩,⟨Z247,Z1731,(R (R Z2836 u87 87) u120 120),(R (R Z5226 u23 23) u87 87)⟩,⟨(R Z587 u16 16),Z1993,(R Z3235 u64 64),(R (R Z5593 u27 27) u91 91)⟩,⟨(R (R Z985 u81 81) u87 87),(R u107 Z2234 107),Z3582,(R (R Z6254 u16 16) u92 92)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z7180 u16 16) u74 74),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1435 u27 27) u60 60),(R u113 Z2552 113),(R (R Z4818 u23 23) u87 87)⟩,⟨Z335,(R u107 Z1815 107),Z2952,Z5312⟩,⟨(R u109 Z660 109),(R u56 Z2057 56),Z3322,(R (R Z5682 u27 27) u91 91)⟩,⟨Z1007,(R u45 Z2311 45),Z3619,Z6350⟩⟩,⟨⟨⟨Z141,(R Z7373 u16 16),Z141,Z141⟩,Z1518,(R u113 Z2617 113),Z4882⟩,⟨Z384,Z1876,(R u43 Z3016 43),(R (R Z5510 u23 23) u87 87)⟩,⟨Z774,Z2084,Z3451,Z5978⟩,⟨(R u86 Z1126 86),(R u45 (R u14 Z2333 14) 45),Z3708,Z6430⟩⟩,⟨⟨⟨Z184,(R Z7661 u88 88),Z184,Z184⟩,Z1608,(R u113 Z2714 113),Z4985⟩,⟨(R u14 Z478 14),Z1953,(R u109 Z3145 109),(R (R Z5537 u23 23) u87 87)⟩,⟨(R (R Z905 u17 17) u22 22),Z2177,Z3496,Z6154⟩,⟨Z1254,(R u109 (R u107 Z2419 107) 109),Z3829,Z6518⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6638,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1338,(R u113 Z2515 113),Z3885⟩,⟨(R u86 Z276 86),(R Z1756 u33 33),(R u56 Z2846 56),(R (R Z5233 u23 23) u87 87)⟩,⟨Z596,Z2018,(R u128 Z3246 128),Z5607⟩,⟨Z991,(R (R u107 Z2241 107) u108 108),Z3589,Z6306⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7298 u16 16) u30 30),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1477,(R u113 Z2556 113),(R (R Z4825 u23 23) u87 87)⟩,⟨Z354,(R Z1833 u97 97),(R Z2968 u60 60),Z5346⟩,⟨(R (R u14 Z693 14) u16 16),(R u56 Z2061 56),Z3353,Z5723⟩,⟨Z1025,(R u109 Z2316 109),Z3637,Z6374⟩⟩,⟨⟨⟨Z160,(R (R Z7424 u88 88) u92 92),Z160,Z160⟩,(R u86 Z1554 86),(R u56 Z2647 56),(R (R Z4938 u23 23) u87 87)⟩,⟨Z397,(R Z1887 u108 108),(R u107 Z3037 107),(R (R (R (R Z5521 u23 23) u27 27) u87 87) u91 91)⟩,⟨Z809,Z2093,Z3456,(R Z5992 u92 92)⟩,⟨(R u86 Z1138 86),(R u45 (R u14 Z2338 14) 45),Z3735,(R Z6450 u88 88)⟩⟩,⟨⟨⟨Z189,(R (R Z7735 u30 30) u92 92),Z189,Z189⟩,(R Z1621 u91 91),Z2731,(R (R Z4994 u27 27) u91 91)⟩,⟨(R u43 Z519 43),Z1962,Z3158,(R (R Z5549 u23 23) u87 87)⟩,⟨(R u86 Z920 86),(R (R Z2204 u74 74) u108 108),Z3503,(R Z6182 u74 74)⟩,⟨(R Z1279 u17 17),(R Z2457 u16 16),Z3847,(R Z6538 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6678,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,(R (R Z1354 u74 74) u92 92),(R u49 Z2528 49),(R (R Z4770 u23 23) u87 87)⟩,⟨Z300,Z1777,(R u56 Z2856 56),(R (R Z5250 u27 27) u91 91)⟩,⟨(R (R (R Z617 u74 74) u92 92) u108 108),Z2041,(R u128 (R u124 Z3297 124) 128),(R (R Z5661 u27 27) u91 91)⟩,⟨Z998,(R u43 Z2247 43),Z3606,Z6318⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z7335 u16 16) u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1493,(R u49 Z2579 49),(R (R Z4841 u27 27) u91 91)⟩,⟨Z365,Z1853,(R u124 Z2976 124),(R (R Z5356 u27 27) u91 91)⟩,⟨Z724,(R u56 Z2066 56),Z3378,Z5753⟩,⟨(R (R Z1041 u88 88) u92 92),(R u109 Z2323 109),Z3665,Z6390⟩⟩,⟨⟨⟨Z166,(R Z7459 u30 30),Z166,Z166⟩,Z1572,(R u124 Z2669 124),(R (R Z4966 u23 23) u87 87)⟩,⟨(R Z455 u74 74),(R u45 Z1904 45),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R (R (R Z5525 u23 23) u27 27) u87 87) u91 91)⟩,⟨Z820,(R Z2101 u120 120),Z3464,Z6050⟩,⟨(R (R u86 Z1143 86) u88 88),(R u109 Z2360 109),Z3760,(R Z6470 u88 88)⟩⟩,⟨⟨⟨Z194,(R Z7774 u30 30),Z194,Z194⟩,Z1630,(R u86 Z2780 86),Z5003⟩,⟨(R u107 Z542 107),Z1967,(R (R Z3182 u30 30) u64 64),(R (R Z5570 u23 23) u87 87)⟩,⟨(R u86 Z927 86),(R u43 Z2214 43),Z3522,(R (R Z6198 u30 30) u74 74)⟩,⟨(R (R Z1304 u81 81) u91 91),(R u128 Z2481 128),Z3868,(R Z6552 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z6924 u16 16),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1424,(R u49 Z2532 49),(R (R Z4813 u23 23) u87 87)⟩,⟨(R Z323 u23 23),(R Z1781 u97 97),(R u113 Z2928 113),Z5267⟩,⟨(R u45 (R u14 Z628 14) 45),Z2049,(R u128 (R Z3314 u120 120) 128),(R (R Z5666 u27 27) u91 91)⟩,⟨Z1003,(R u45 Z2300 45),Z3615,Z6332⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7362 u16 16) u30 30),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1513,(R u113 Z2604 113),Z4858⟩,⟨(R Z377 u16 16),Z1862,(R u124 Z2987 124),Z5372⟩,⟨(R Z749 u16 16),Z2076,Z3415,Z5830⟩,⟨(R (R Z1068 u17 17) u23 23),(R u109 Z2328 109),Z3677,(R Z6410 u92 92)⟩⟩,⟨⟨⟨Z176,(R Z7526 u92 92),Z176,Z176⟩,Z1588,(R u49 Z2688 49),(R (R Z4971 u23 23) u87 87)⟩,⟨(R u14 Z471 14),(R u109 Z1925 109),(R u45 Z3121 45),(R (R (R (R Z5531 u23 23) u27 27) u87 87) u91 91)⟩,⟨(R Z827 u78 78),(R u109 (R u107 Z2141 107) 109),Z3489,Z6126⟩,⟨Z1218,(R u45 (R u43 Z2393 43) 45),Z3764,(R Z6498 u30 30)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z7787 u30 30),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1654,(R u56 Z2792 56),(R (R Z5222 u23 23) u87 87)⟩,⟨(R u107 Z556 107),Z1988,Z3209,(R (R Z5586 u23 23) u87 87)⟩,⟨(R (R Z959 u17 17) u23 23),(R u43 Z2223 43),Z3557,(R Z6222 u74 74)⟩,⟨Z1310,(R u49 Z2492 49),Z3876,(R Z6574 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z6594 u30 30),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1321,(R u113 Z2506 113),Z3881⟩,⟨(R u14 Z249 14),Z1742,(R u56 Z2841 56),(R (R Z5227 u23 23) u87 87)⟩,⟨(R Z588 u16 16),Z1994,(R Z3236 u64 64),(R (R Z5596 u27 27) u91 91)⟩,⟨(R (R (R Z988 u81 81) u87 87) u91 91),(R u107 Z2238 107),Z3583,(R Z6282 u16 16)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7193 u30 30) u74 74),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1437 u27 27) u60 60),(R u113 Z2553 113),(R (R Z4820 u23 23) u87 87)⟩,⟨(R Z347 u87 87),(R u107 Z1818 107),Z2963,(R (R (R (R Z5328 u23 23) u27 27) u87 87) u91 91)⟩,⟨(R u109 Z663 109),Z2058,Z3324,(R (R Z5686 u27 27) u91 91)⟩,⟨Z1009,(R u45 Z2312 45),Z3620,Z6358⟩⟩,⟨⟨⟨Z150,(R Z7399 u88 88),Z150,Z150⟩,(R u86 Z1547 86),Z2626,(R (R Z4923 u23 23) u87 87)⟩,⟨Z388,Z1879,(R u124 (R u107 Z3028 107) 124),(R (R Z5511 u23 23) u87 87)⟩,⟨Z775,Z2086,Z3452,(R Z5982 u88 88)⟩,⟨(R u86 Z1127 86),(R u45 Z2335 45),Z3710,Z6434⟩⟩,⟨⟨⟨Z185,(R Z7697 u30 30),Z185,Z185⟩,Z1614,(R u113 Z2718 113),(R (R Z4991 u27 27) u91 91)⟩,⟨Z483,Z1955,(R u109 Z3147 109),(R (R Z5540 u23 23) u87 87)⟩,⟨(R (R Z906 u17 17) u22 22),Z2178,Z3498,Z6158⟩,⟨(R (R Z1275 u17 17) u27 27),(R u109 (R u107 Z2420 107) 109),Z3830,Z6522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6642,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1340,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3886⟩,⟨(R u86 Z285 86),Z1768,(R u56 Z2847 56),(R (R Z5234 u23 23) u87 87)⟩,⟨(R (R (R Z614 u74 74) u92 92) u108 108),Z2020,Z3263,(R (R Z5653 u27 27) u91 91)⟩,⟨Z993,(R u43 Z2243 43),Z3591,(R Z6310 u92 92)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7299 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1489 u30 30),(R u113 Z2557 113),(R (R Z4826 u27 27) u91 91)⟩,⟨Z356,Z1837,(R Z2970 u60 60),(R (R Z5352 u27 27) u91 91)⟩,⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R u56 Z2063 56),Z3357,Z5724⟩,⟨Z1031,(R u109 Z2317 109),Z3639,Z6378⟩⟩,⟨⟨⟨Z161,(R Z7429 u88 88),Z161,Z161⟩,(R u86 Z1556 86),(R u124 Z2662 124),Z4939⟩,⟨(R Z402 u88 88),(R Z1888 u108 108),(R u107 Z3042 107),(R (R (R (R Z5522 u23 23) u27 27) u87 87) u91 91)⟩,⟨Z810,(R Z2096 u120 120),Z3458,(R Z5994 u30 30)⟩,⟨(R u86 Z1139 86),(R u45 (R u14 Z2339 14) 45),Z3756,(R (R Z6454 u88 88) u92 92)⟩⟩,⟨⟨⟨Z190,(R Z7742 u92 92),Z190,Z190⟩,(R (R Z1623 u87 87) u91 91),Z2734,(R (R Z4996 u27 27) u91 91)⟩,⟨(R u43 Z521 43),Z1964,(R Z3179 u64 64),(R (R Z5561 u23 23) u87 87)⟩,⟨(R u86 Z921 86),(R (R Z2205 u74 74) u108 108),Z3517,(R (R Z6186 u74 74) u88 88)⟩,⟨Z1286,(R (R Z2458 u16 16) u64 64),Z3854,(R Z6542 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6690,(R u1 Z36 1),(R u1 Z36 1)⟩,(R (R Z1356 u74 74) u92 92),(R u49 Z2529 49),(R (R Z4772 u27 27) u91 91)⟩,⟨Z309,(R Z1778 u97 97),(R u56 Z2859 56),(R (R Z5251 u27 27) u91 91)⟩,⟨(R u45 (R u14 Z622 14) 45),Z2043,(R u128 (R u124 Z3302 124) 128),(R (R Z5663 u27 27) u91 91)⟩,⟨Z1000,(R u43 Z2249 43),Z3609,Z6322⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z7344 u16 16) u30 30),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1494,(R u49 Z2588 49),(R (R Z4844 u27 27) u91 91)⟩,⟨Z366,Z1856,(R u124 Z2984 124),(R (R Z5357 u27 27) u91 91)⟩,⟨(R Z746 u16 16),Z2067,Z3388,Z5754⟩,⟨Z1042,(R u109 Z2324 109),Z3671,Z6394⟩⟩,⟨⟨⟨Z167,(R (R Z7502 u88 88) u92 92),Z167,Z167⟩,Z1575,(R u124 Z2674 124),(R (R (R (R Z4967 u23 23) u27 27) u87 87) u91 91)⟩,⟨(R u14 Z460 14),(R Z1913 u33 33),Z3105,(R (R (R (R Z5526 u23 23) u27 27) u87 87) u91 91)⟩,⟨Z821,(R u45 (R u43 Z2103 43) 45),Z3465,(R Z6102 u74 74)⟩,⟨(R (R u86 Z1144 86) u88 88),(R u109 Z2361 109),Z3761,(R Z6478 u88 88)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7782 u30 30),(R u1 Z195 1),(R u1 Z195 1)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z2781 u120 120),Z5011⟩,⟨(R u107 Z545 107),Z1969,(R (R Z3184 u30 30) u64 64),(R (R Z5576 u23 23) u87 87)⟩,⟨(R Z933 u81 81),(R u43 Z2217 43),Z3524,(R Z6206 u74 74)⟩,⟨(R (R Z1306 u81 81) u91 91),(R Z2483 u108 108),Z3873,(R Z6554 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z7176 u16 16) u74 74) u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1425,(R u113 Z2549 113),(R (R (R (R Z4814 u23 23) u27 27) u87 87) u91 91)⟩,⟨Z328,(R Z1782 u97 97),(R u113 Z2937 113),Z5268⟩,⟨(R u45 Z634 45),(R u56 Z2052 56),Z3317,(R (R Z5667 u27 27) u91 91)⟩,⟨Z1004,(R u45 Z2301 45),Z3616,Z6334⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7364 u16 16) u30 30),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1514,(R u113 Z2605 113),Z4859⟩,⟨(R Z378 u16 16),Z1863,(R u124 Z2988 124),Z5374⟩,⟨Z758,Z2077,Z3417,(R Z5962 u74 74)⟩,⟨(R u86 Z1076 86),(R u45 Z2330 45),Z3680,(R Z6414 u30 30)⟩⟩,⟨⟨⟨Z178,Z7540,Z178,Z178⟩,(R (R Z1593 u23 23) u27 27),(R u49 Z2694 49),(R (R Z4974 u23 23) u87 87)⟩,⟨(R u14 Z472 14),Z1943,(R u109 Z3134 109),(R (R Z5532 u23 23) u87 87)⟩,⟨(R Z829 u78 78),Z2155,Z3491,(R Z6130 u92 92)⟩,⟨(R u56 Z1219 56),(R u45 (R u43 Z2394 43) 45),Z3765,Z6506⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z7788 u30 30),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u128 Z1661 128),(R u56 Z2795 56),(R (R (R (R Z5223 u23 23) u27 27) u87 87) u91 91)⟩,⟨Z565,Z1990,Z3211,(R (R Z5587 u27 27) u91 91)⟩,⟨(R (R Z960 u17 17) u27 27),(R u43 Z2224 43),Z3559,(R Z6226 u74 74)⟩,⟨Z1311,(R u49 Z2495 49),Z3877,(R Z6578 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6614,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,Z1323,(R u113 Z2511 113),Z3882⟩,⟨(R u14 Z262 14),(R Z1754 u33 33),(R u56 Z2843 56),(R (R Z5228 u23 23) u87 87)⟩,⟨(R Z590 u16 16),Z1995,(R u128 Z3239 128),(R (R Z5597 u27 27) u91 91)⟩,⟨Z989,(R u107 Z2239 107),Z3585,Z6294⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7239 u30 30) u74 74),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1439 u60 60),(R u113 Z2554 113),(R (R Z4821 u23 23) u87 87)⟩,⟨(R Z349 u87 87),(R u107 Z1827 107),Z2964,(R (R Z5335 u23 23) u87 87)⟩,⟨(R u109 Z664 109),(R u56 Z2059 56),Z3325,(R (R Z5700 u27 27) u91 91)⟩,⟨Z1018,(R u109 Z2314 109),Z3632,(R Z6362 u92 92)⟩⟩,⟨⟨⟨Z158,(R Z7401 u92 92),Z158,Z158⟩,(R u86 Z1550 86),Z2628,(R (R Z4925 u27 27) u91 91)⟩,⟨Z390,Z1882,(R u124 (R u107 Z3031 107) 124),(R (R Z5519 u23 23) u87 87)⟩,⟨Z776,Z2088,Z3454,Z5986⟩,⟨(R u86 Z1128 86),(R u45 (R u14 Z2336 14) 45),Z3713,Z6438⟩⟩,⟨⟨⟨Z186,(R Z7703 u30 30),Z186,Z186⟩,(R (R Z1619 u87 87) u91 91),(R u113 Z2719 113),(R (R Z4992 u27 27) u91 91)⟩,⟨Z512,Z1956,(R u109 Z3150 109),(R (R Z5541 u23 23) u87 87)⟩,⟨(R Z907 u17 17),(R Z2202 u108 108),Z3500,(R Z6174 u74 74)⟩,⟨(R (R Z1276 u17 17) u27 27),(R u109 (R u107 Z2421 107) 109),Z3842,Z6526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6658,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1342,(R u49 Z2526 49),(R (R Z4737 u23 23) u87 87)⟩,⟨(R u86 Z289 86),Z1774,(R u56 Z2852 56),(R (R Z5235 u27 27) u91 91)⟩,⟨(R (R (R Z615 u74 74) u92 92) u108 108),Z2021,(R u128 (R u124 Z3291 124) 128),(R (R Z5654 u27 27) u91 91)⟩,⟨Z994,(R u43 Z2244 43),Z3595,(R Z6312 u92 92)⟩⟩,⟨⟨⟨Z88,(R (R Z7332 u16 16) u88 88),Z88,Z88⟩,(R Z1490 u30 30),(R u113 Z2558 113),Z4837⟩,⟨Z357,Z1849,(R Z2972 u60 60),(R (R Z5353 u27 27) u91 91)⟩,⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z2064,Z3372,Z5731⟩,⟨(R (R Z1036 u88 88) u92 92),(R u109 Z2320 109),Z3641,Z6382⟩⟩,⟨⟨⟨Z162,(R Z7435 u30 30),Z162,Z162⟩,(R u86 Z1563 86),(R u124 Z2663 124),Z4944⟩,⟨(R Z405 u88 88),Z1890,(R u128 (R u124 Z3083 124) 128),(R (R (R (R Z5523 u23 23) u27 27) u87 87) u91 91)⟩,⟨Z811,(R Z2099 u120 120),Z3460,Z6012⟩,⟨(R u86 Z1141 86),(R u109 Z2356 109),Z3758,(R Z6466 u88 88)⟩⟩,⟨⟨⟨Z192,(R Z7771 u30 30),Z192,Z192⟩,(R (R Z1624 u87 87) u91 91),(R u56 Z2748 56),(R (R Z5000 u27 27) u91 91)⟩,⟨(R u43 Z525 43),Z1965,(R (R Z3180 u30 30) u64 64),(R (R Z5564 u23 23) u87 87)⟩,⟨Z924,(R u43 Z2212 43),Z3519,(R Z6190 u74 74)⟩,⟨Z1287,(R (R Z2459 u16 16) u64 64),Z3861,(R Z6546 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6694,(R u1 Z38 1),(R u1 Z38 1)⟩,(R (R Z1357 u74 74) u92 92),(R u49 Z2530 49),Z4783⟩,⟨Z318,(R Z1779 u97 97),(R (R u56 Z2865 56) u64 64),(R (R Z5256 u27 27) u91 91)⟩,⟨(R u45 (R u14 Z625 14) 45),Z2044,(R u128 (R u124 Z3303 124) 128),(R (R Z5664 u27 27) u91 91)⟩,⟨Z1001,(R u43 Z2251 43),Z3613,Z6326⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1503,(R u113 Z2602 113),(R (R Z4847 u27 27) u91 91)⟩,⟨Z369,Z1858,(R u124 Z2985 124),(R (R Z5358 u27 27) u91 91)⟩,⟨(R Z747 u16 16),(R u56 Z2068 56),Z3395,Z5755⟩,⟨(R (R (R Z1063 u17 17) u22 22) u23 23),(R u109 Z2325 109),Z3672,(R Z6402 u88 88)⟩⟩,⟨⟨⟨Z172,(R (R Z7503 u30 30) u88 88),Z172,Z172⟩,Z1576,(R Z2677 u120 120),(R (R Z4968 u23 23) u87 87)⟩,⟨(R u14 Z466 14),(R u109 Z1918 109),(R u45 Z3108 45),(R (R (R (R Z5527 u23 23) u27 27) u87 87) u91 91)⟩,⟨(R Z824 u78 78),(R u109 (R u107 Z2129 107) 109),Z3467,(R Z6106 u16 16)⟩,⟨(R (R u86 Z1145 86) u88 88),(R u109 Z2363 109),Z3762,(R Z6486 u88 88)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7783 u30 30),(R u1 Z200 1),(R u1 Z200 1)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),Z2787,Z5028⟩,⟨(R u107 Z547 107),Z1981,(R u128 Z3197 128),(R (R Z5579 u23 23) u87 87)⟩,⟨(R (R (R Z957 u17 17) u23 23) u27 27),(R u43 Z2221 43),Z3553,(R Z6214 u74 74)⟩,⟨Z1307,(R u49 Z2490 49),Z3874,(R Z6558 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z7178 u16 16) u74 74) u92 92),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1427,(R u113 Z2550 113),(R (R Z4815 u23 23) u87 87)⟩,⟨Z330,Z1784,Z2942,Z5284⟩,⟨(R u109 Z657 109),Z2054,Z3320,(R (R Z5670 u27 27) u91 91)⟩,⟨Z1005,(R u45 Z2309 45),Z3617,Z6338⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z7368 u16 16) u30 30),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1515,(R u113 Z2613 113),Z4860⟩,⟨(R Z379 u16 16),Z1873,Z2997,Z5391⟩,⟨Z772,Z2079,Z3433,Z5970⟩,⟨(R u86 Z1077 86),(R u45 Z2331 45),Z3682,Z6422⟩⟩,⟨⟨⟨Z181,(R (R Z7647 u88 88) u92 92),Z181,Z181⟩,(R (R Z1598 u23 23) u27 27),(R u49 Z2700 49),(R (R Z4977 u23 23) u87 87)⟩,⟨Z475,Z1946,(R u109 Z3141 109),(R (R Z5533 u23 23) u87 87)⟩,⟨Z883,Z2175,Z3493,Z6138⟩,⟨(R u56 Z1220 56),(R u45 (R u43 Z2395 43) 45),Z3769,Z6510⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z7791 u30 30),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u128 Z1667 128),Z2827,(R (R Z5224 u23 23) u87 87)⟩,⟨Z579,Z1991,(R Z3232 u64 64),(R (R Z5590 u27 27) u91 91)⟩,⟨(R (R (R Z983 u81 81) u87 87) u91 91),(R u107 Z2232 107),Z3560,(R Z6242 u16 16)⟩,⟨Z1315,(R u49 Z2496 49),Z3878,(R Z6582 u30 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14209 ok14209)

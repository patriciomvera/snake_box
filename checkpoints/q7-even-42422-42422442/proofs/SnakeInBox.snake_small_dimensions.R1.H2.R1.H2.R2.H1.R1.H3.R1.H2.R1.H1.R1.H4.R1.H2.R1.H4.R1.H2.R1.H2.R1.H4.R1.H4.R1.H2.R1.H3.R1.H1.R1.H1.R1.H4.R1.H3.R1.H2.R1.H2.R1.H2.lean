import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1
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
private def s23797 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900812289282998300) (lf 57349) (lf 57349)) (node (lf 123156108132504) (lf 116011094556710) (lf 123156108132504) (lf 123156108132504)) (node (lf 5302231115) (lf 129753110380648) (lf 5302231115) (lf 5302231115)) (lf 16175194321)) (node (node (lf 79791760605869320014209028) (lf 17047617694) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 10994736873683535806474) (lf 738678308946083848) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858317001) (lf 8781451916583824146480) (lf 114912858317001) (lf 114912858317001)) (lf 3195149)) (node (node (lf 113810124972175) (lf 139652205330516) (lf 113810124972175) (lf 113810124972175)) (node (lf 909327) (lf 6493992581253686394892) (lf 909327) (lf 909327)) (lf 9224371956932425629850) (lf 3539297)) (node (node (lf 83418980840616371656237060) (lf 950349690858405902) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 103916399648939) (lf 87970863284244) (lf 103916399648939) (lf 103916399648939)) (lf 7449944167) (lf 7527028265980833103888))) (node (node (node (lf 7158066364012550996100) (lf 16107618332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274414894044227608610) (lf 1071972721200316458) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 130305886871749) (lf 846773497975144484) (lf 130305886871749) (lf 130305886871749)) (lf 68727329169461)) (node (node (lf 7379454313395251101828) (lf 1135039058768003112) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926672416805) (lf 8781388844198808289288) (lf 59926672416805) (lf 59926672416805)) (node (lf 8855446076609906966728) (lf 107764756840516) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3522841)) (node (node (lf 26939175837705) (lf 1080987069562224716) (lf 26939175837705) (lf 26939175837705)) (node (lf 131953275011240) (lf 882808890453426188) (lf 131953275011240) (lf 131953275011240)) (lf 1135030266232471756) (lf 3277173)) (node (node (lf 10671562903) (lf 950350790772703252) (lf 10671562903) (lf 10671562903)) (node (lf 138551150149804) (lf 792723705108496420) (lf 138551150149804) (lf 138551150149804)) (lf 16040960235) (lf 1135039057157390352))) (node (node (node (lf 10000375941) (lf 139651801792540) (lf 10000375941) (lf 10000375941)) (node (lf 10847144904496058220550) (lf 122608701374532) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8707854109071898132620) (lf 936838890231824420) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1711436586065690716)) (node (node (lf 7453250302387237781643) (lf 7822320306140008218676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 7674647250169005228040) (lf 103915728511117) (lf 103915728511117)) (lf 120960574963860) (lf 3391797)) (node (node (lf 114910844559503) (lf 139654890127484) (lf 114910844559503) (lf 114910844559503)) (node (lf 1482805) (lf 1071944681774759950) (lf 1482805) (lf 1482805)) (lf 876647) (lf 17046986780)) (node (node (lf 10805780631) (lf 122607358967856) (lf 10805780631) (lf 10805780631)) (node (lf 117111747289221) (lf 1071947981517602854) (lf 117111747289221) (lf 117111747289221)) (lf 132507057873101) (lf 954849992622374936))) (node (node (node (lf 13355835527) (lf 139650057617460) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 5239505895649074839560) (lf 57727112241161) (lf 57727112241161)) (node (lf 8191291231262545068174) (lf 1071960076548161574) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2072801)) (node (node (lf 112711552835723) (lf 131955087032396) (lf 112711552835723) (lf 112711552835723)) (node (lf 7449485355) (lf 7674485122781442850828) (lf 7449485355) (lf 7449485355)) (lf 614427) (lf 3359055)) (node (node (lf 7674638256168252833928) (lf 116007604486152) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 846776247694688404) (lf 1062952875682791438) (lf 846776247694688404) (lf 846776247694688404)) (lf 1876069) (lf 17047617603)) (node (node (lf 1279038238836817932) (lf 950356289404665892) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1646665) (lf 1062946279820984368) (lf 1646665) (lf 1646665)) (lf 1957999) (lf 1080977170467766296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131952669949980) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 303139) (lf 122606687420454) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 6494001601647080685604) (lf 13758980235) (lf 13758980235)) (lf 16175177905)) (node (node (lf 110511187370119) (lf 7527082322370501181480) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053944578930204834) (lf 801728703729385480) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 123709085573321) (lf 103365905023024) (lf 123709085573321) (lf 123709085573321)) (lf 3375377)) (node (node (lf 7600770206283894702214) (lf 17047617722) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3288702993) (lf 8781388846397831544844) (lf 3288702993) (lf 3288702993)) (lf 8389402717) (lf 3211625)) (node (node (lf 117110136316053) (lf 950357387439915022) (lf 117110136316053) (lf 117110136316053)) (node (lf 846779546229620890) (lf 846770198366470164) (lf 846779546229620890) (lf 846779546229620890)) (lf 15503777959) (lf 1080956279209656336))) (node (node (node (lf 2483101701) (lf 17047175196) (lf 2483101701) (lf 2483101701)) (node (lf 99517413531813) (lf 116011094638640) (lf 99517413531813) (lf 99517413531813)) (node (lf 130306155323589) (lf 792723702155706404) (lf 130306155323589) (lf 130306155323589)) (lf 17114833147)) (node (node (lf 1006739467) (lf 139650460385324) (lf 1006739467) (lf 1006739467)) (node (lf 103915728511147) (lf 7674593206973476683784) (lf 103915728511147) (lf 103915728511147)) (node (lf 696403) (lf 1062963873886077008) (lf 696403) (lf 696403)) (lf 3522845)) (node (node (lf 10035389073414974177288) (lf 1144030867409764430) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1466419) (lf 1071960074803331084) (lf 1466419) (lf 1466419)) (lf 1827023) (lf 3449251)) (node (node (lf 12282159251) (lf 950373880517230612) (lf 12282159251) (lf 12282159251)) (node (lf 1630403) (lf 936838893184614436) (lf 1630403) (lf 1630403)) (lf 16846282987) (lf 100065758904344))) (node (node (node (lf 13221666949) (lf 131956428505116) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 129756533588076) (lf 127005875298439) (lf 127005875298439)) (node (lf 100949364644900102929465414) (lf 765703203903062054) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16980484285)) (node (node (lf 24740957921293) (lf 1080980470881746996) (lf 24740957921293) (lf 24740957921293)) (node (lf 130304812884133) (lf 1062952875280138248) (lf 130304812884133) (lf 130304812884133)) (lf 1728711) (lf 3440961)) (node (node (lf 97317584773261) (lf 1004392885984198664) (lf 97317584773261) (lf 97317584773261)) (node (lf 64324987297813) (lf 8707610878401625505806) (lf 64324987297813) (lf 64324987297813)) (lf 1892581) (lf 918828892922937388)) (node (node (lf 10268876937) (lf 14966816928) (lf 10268876937) (lf 10268876937)) (node (lf 8412634141899923931268) (lf 103365502828586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132507057823917) (lf 7822176175558769311768))) (node (node (node (lf 13745036271623) (lf 17047142558) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727649128457) (lf 6567671468958578475016) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 1071947978564812838) (lf 1712209) (lf 1712209)) (lf 3162371)) (node (node (lf 112711552835717) (lf 131955623903316) (lf 112711552835717) (lf 112711552835717)) (node (lf 401423) (lf 747685508469276684) (lf 401423) (lf 401423)) (lf 1810635) (lf 3244369)) (node (node (lf 12013707411) (lf 950350790235832332) (lf 12013707411) (lf 12013707411)) (node (lf 100617260679318) (lf 8781713106670514438158) (lf 100617260679318) (lf 100617260679318)) (lf 7047258149) (lf 7822104113566684741648)) (node (node (lf 1279072873654419468) (lf 122608164306980) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 57729796874249) (lf 936846589766008882) (lf 57729796874249) (lf 57729796874249)) (lf 132507192058063) (lf 1144037460855750680)))) (node (node (node (node (lf 1335429) (lf 102266124468252) (lf 1335429) (lf 1335429)) (node (lf 1351843) (lf 950356289807319082) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 8781397866791225835556) (lf 59928820162629) (lf 59928820162629)) (lf 1990771)) (node (node (lf 110510650499205) (lf 139650191917096) (lf 110510650499205) (lf 110510650499205)) (node (lf 1417261) (lf 1071944681372106760) (lf 1417261) (lf 1417261)) (node (lf 123709085556937) (lf 936845487301591088) (lf 123709085556937) (lf 123709085556937)) (lf 3522833)) (node (node (lf 927828394254614662) (lf 9298077857433082495048) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 26941055115281) (lf 6567806579146423091212) (lf 26941055115281) (lf 26941055115281)) (lf 6241755165) (lf 3178861)) (node (node (lf 954862087250813074) (lf 1062965520066510862) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 9224218816401005428890) (lf 792714906062684180) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 13282128667113555558440) (lf 139650460155920))) (node (node (node (lf 4630618117) (lf 139651399090204) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499013) (lf 1062965522348212272) (lf 99517413499013) (lf 99517413499013)) (node (lf 130306155323533) (lf 936852087592583204) (lf 130306155323533) (lf 130306155323533)) (lf 17114816755)) (node (node (lf 10403029131) (lf 1135039059036438572) (lf 10403029131) (lf 10403029131)) (node (lf 95119232770189) (lf 846770197561163784) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728659) (lf 1071986466303623276) (lf 1728659) (lf 1728659)) (lf 3260709)) (node (node (lf 88520417992845) (lf 1080987070099095636) (lf 88520417992845) (lf 88520417992845)) (node (lf 102816619585683) (lf 747685508603494414) (lf 102816619585683) (lf 102816619585683)) (lf 12986944728738600517712) (lf 3416479)) (node (node (lf 6715326495144419672198) (lf 116008409792532) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 97926681079912863791333380) (lf 90170691846180) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15772246187) (lf 1008889885857382424))) (node (node (node (lf 1006706695) (lf 139654889177116) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 14966816884) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 131405666967755) (lf 792724800862027814) (lf 131405666967755) (lf 131405666967755)) (lf 17114816751)) (node (node (lf 80999653353768227677749252) (lf 1144037462734798900) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709976289488486564) (lf 936823496263729160) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 122059885166742) (lf 3178821)) (node (node (lf 114909770817673) (lf 950356287525617672) (lf 114909770817673) (lf 114909770817673)) (node (lf 12148170917) (lf 8781415869095107444750) (lf 12148170917) (lf 12148170917)) (lf 1925351) (lf 16107724982)) (node (node (lf 1946378259) (lf 129756533358700) (lf 1946378259) (lf 1946378259)) (node (lf 5302198343) (lf 1062942981286101034) (lf 5302198343) (lf 5302198343)) (lf 130307497500845) (lf 131953610391576))) (node (node (node (lf 22541666230281) (lf 139651399794760) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879653543) (lf 8781280757807751200776) (lf 11879653543) (lf 11879653543)) (node (lf 53331750412361) (lf 801734199140040746) (lf 53331750412361) (lf 53331750412361)) (lf 3318163)) (node (node (lf 918828891648401546) (lf 138554572718204) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 2886000655) (lf 103364831576076) (lf 2886000655) (lf 2886000655)) (lf 2056415) (lf 3539285)) (node (node (lf 1220629) (lf 122608164110348) (lf 1220629) (lf 1220629)) (node (lf 12282306713) (lf 765699907515662356) (lf 12282306713) (lf 12282306713)) (lf 7852564549) (lf 900799095143366672)) (node (node (lf 8191075032088930599054) (lf 122606553202724) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 110514274869385) (lf 114361827065936) (lf 110514274869385) (lf 110514274869385)) (lf 9372026984762366017742) (lf 92369580261404)))) (node (node (node (node (lf 1204363) (lf 139650056749084) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 950367284923760682) (lf 1351717) (lf 1351717)) (node (lf 100344237589254090412032012) (lf 7674611236765148987428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 68727329415253)) (node (node (lf 110512261177481) (lf 1144026466813050920) (lf 110512261177481) (lf 110512261177481)) (node (lf 24741897609229) (lf 846766899026231304) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 936846586007912498) (lf 132505178579089) (lf 132505178579089)) (lf 3375385)) (node (node (lf 44531361898509) (lf 139654084493384) (lf 44531361898509) (lf 44531361898509)) (node (lf 132503030833321) (lf 846773496364531724) (lf 132503030833321) (lf 132503030833321)) (lf 16980386013) (lf 3342701)) (node (node (lf 1237015) (lf 116008007139342) (lf 1237015) (lf 1237015)) (node (lf 139100906021037) (lf 103364026073108) (lf 139100906021037) (lf 139100906021037)) (lf 1925227) (lf 1080977169930895376))) (node (node (node (lf 9463472261) (lf 131955086163996) (lf 9463472261) (lf 9463472261)) (node (lf 8412526040113757855906) (lf 122608164421682) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 130306960629901) (lf 103365099814948) (lf 130306960629901) (lf 130306960629901)) (lf 16846250171)) (node (node (lf 11476787339) (lf 139650192015412) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 7674638242969750470664) (lf 130303739125901) (lf 130303739125901)) (lf 102762974726248130400632852) (lf 3162411)) (node (node (lf 97316511015049) (lf 1144052858045300820) (lf 97316511015049) (lf 97316511015049)) (node (lf 8929061901273753084066) (lf 882793497424855054) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 1585320401457315920) (lf 94568939094044)) (node (node (lf 1261056275853262868) (lf 122606687879206) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 125907840344261) (lf 103365234393126) (lf 125907840344261) (lf 125907840344261)) (lf 13429788191944845590572) (lf 810734804546256920))) (node (node (node (lf 11208302727) (lf 139649252311080) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 129756532932712) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 882808892198256678) (lf 113813078204559) (lf 113813078204559)) (lf 17114833121)) (node (node (lf 81000834017453136196747268) (lf 16107651254) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8707709976289488437388) (lf 1071931485487693832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 6510288921) (lf 3293509)) (node (node (lf 7674566190327676371080) (lf 950367282642059272) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058213) (lf 8781451897892126474254) (lf 12685058213) (lf 12685058213)) (lf 1925315) (lf 17047249082)) (node (node (lf 12550660251) (lf 14966587508) (lf 12550660251) (lf 12550660251)) (node (lf 15503843527) (lf 103365905481776) (lf 15503843527) (lf 15503843527)) (lf 8855504637150434525356) (lf 7822320290746845429784))) (node (node (node (lf 79790579942186610048679940) (lf 139652205101140) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 97318121808009) (lf 846754804398145544) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388905489) (lf 1062952877561839658) (lf 44535388905489) (lf 44535388905489)) (lf 3178761)) (node (node (lf 5301739535) (lf 139651668459596) (lf 5301739535) (lf 5301739535)) (node (lf 7449436175) (lf 1062937482385784844) (lf 7449436175) (lf 7449436175)) (lf 1728667) (lf 3440993)) (node (node (lf 46732801187861) (lf 116007872921612) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482921) (lf 882793497827508244) (lf 1482921) (lf 1482921)) (lf 15906676901) (lf 756691608480841744)) (node (node (lf 999886538786652302) (lf 950352991003951142) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 110514207752328) (lf 12617777268) (lf 110514207752328) (lf 110514207752328)) (lf 1144046262788341966) (lf 123155906297884))))) (node (node (node (node (node (lf 90117) (lf 918826688060915740) (lf 90117) (lf 90117)) (node (lf 123156108132496) (lf 950367284655325222) (lf 123156108132496) (lf 123156108132496)) (node (lf 5302214667) (lf 10738368616) (lf 5302214667) (lf 5302214667)) (lf 16175194289)) (node (node (lf 84122371432583) (lf 139654889455740) (lf 84122371432583) (lf 84122371432583)) (node (lf 102815948431499) (lf 747685508200841224) (lf 102815948431499) (lf 102815948431499)) (node (lf 123709085573325) (lf 801737498480230448) (lf 123709085573325) (lf 123709085573325)) (lf 3244301)) (node (node (lf 113810124955787) (lf 131956429242464) (lf 113810124955787) (lf 113810124955787)) (node (lf 1450033) (lf 6567779557548658819084) (lf 1450033) (lf 1450033)) (lf 1810525) (lf 3195235)) (node (node (lf 117108257235091) (lf 950350790370050062) (lf 117108257235091) (lf 117108257235091)) (node (lf 103916399648923) (lf 6493992585651732906004) (lf 103916399648923) (lf 103916399648923)) (lf 7047274535) (lf 7600815242275805528080))) (node (node (node (lf 1089541) (lf 17047142428) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 116009886187562) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 112713566560397) (lf 7674638258362913259556) (lf 112713566560397) (lf 112713566560397)) (lf 13724904574675183108148)) (node (node (lf 7379454317793297612932) (lf 7527082324569524437036) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 6272640657369000624136) (lf 59926672416781) (lf 59926672416781)) (node (lf 8855446076609906966672) (lf 1062957276816310340) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3375389)) (node (node (lf 44531361882121) (lf 9298167931624653324364) (lf 44531361882121) (lf 44531361882121)) (node (lf 131953275011216) (lf 936852085981970444) (lf 131953275011216) (lf 131953275011216)) (lf 794719) (lf 3309941)) (node (node (lf 10268893319) (lf 950352989795991572) (lf 10268893319) (lf 10268893319)) (node (lf 2621488) (lf 801730904363253796) (lf 2621488) (lf 2621488)) (lf 16846266603) (lf 139654084034576))) (node (node (node (lf 11074117765) (lf 131955623100444) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 116012436914256) (lf 100616656707719) (lf 100616656707719)) (node (lf 8707854107422429315212) (lf 1071946878650482724) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 14020088513050675347548)) (node (node (lf 1155085) (lf 7822338320538517733428) (lf 1155085) (lf 1155085)) (node (lf 130304812916909) (lf 882808890184990728) (lf 130304812916909) (lf 130304812916909)) (lf 117112082825364) (lf 3522869)) (node (node (lf 88520417976457) (lf 950340894362599432) (lf 88520417976457) (lf 88520417976457)) (node (lf 29140480991253) (lf 846766899428884494) (lf 29140480991253) (lf 29140480991253)) (lf 942183) (lf 17047248924)) (node (node (lf 10268893321) (lf 116010423418930) (lf 10268893321) (lf 10268893321)) (node (lf 125907840311429) (lf 91270203473958) (lf 125907840311429) (lf 125907840311429)) (lf 132507057873069) (lf 1008893188150919192))) (node (node (node (lf 11208417415) (lf 12483739806) (lf 11208417415) (lf 11208417415)) (node (lf 26940786647049) (lf 720652915320127496) (lf 26940786647049) (lf 26940786647049)) (node (lf 8781650092566125297806) (lf 936839988938145830) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16980517089)) (node (node (lf 95117487743109) (lf 139651668426828) (lf 95117487743109) (lf 95117487743109)) (node (lf 401447) (lf 8781289767206029213708) (lf 401447) (lf 401447)) (lf 1007643) (lf 3457359)) (node (node (lf 3422724115) (lf 950340894631034892) (lf 3422724115) (lf 3422724115)) (node (lf 12282388647) (lf 1071960074937548814) (lf 12282388647) (lf 12282388647)) (lf 7315726437) (lf 17047617731)) (node (node (lf 10478164980977407000588) (lf 1004399484933111844) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729796874309) (lf 1071953479075741744) (lf 57729796874309) (lf 57729796874309)) (lf 7449927759) (lf 1144027565250953240)))) (node (node (node (node (lf 1106053) (lf 1134999473395925020) (lf 1106053) (lf 1106053)) (node (lf 319523) (lf 1062965521677123622) (lf 319523) (lf 319523)) (node (lf 13893197963) (lf 846768000416923684) (lf 13893197963) (lf 13893197963)) (lf 132507057660081)) (node (node (lf 110512261111943) (lf 7822230227550390878248) (lf 110512261111943) (lf 110512261111943)) (node (lf 1053936882281627786) (lf 103364831543304) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132505178595529) (lf 1062952877964492848) (lf 132505178595529) (lf 132505178595529)) (lf 3408145)) (node (node (lf 927820697673220230) (lf 139654889685116) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 401449) (lf 738667312487628812) (lf 401449) (lf 401449)) (lf 6510321693) (lf 3228009)) (node (node (lf 117110136283269) (lf 116011094360078) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126003273486450858) (lf 6567833605142233874452) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 130857387475110) (lf 1080962876279521296))) (node (node (node (lf 4630585349) (lf 918844280247222300) (lf 4630585349) (lf 4630585349)) (node (lf 95119098552453) (lf 122608164405296) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724033677) (lf 846774597486788644) (lf 114912724033677) (lf 114912724033677)) (lf 16980599027)) (node (node (lf 2885787659) (lf 7527172396562072010796) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292621) (lf 747672311913824264) (lf 97318390292621) (lf 97318390292621)) (node (lf 1745107) (lf 1071971073140834384) (lf 1745107) (lf 1745107)) (lf 3178789)) (node (node (lf 10035389090457605750796) (lf 1080987069696442446) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11289920812058490978322) (lf 8781587004781436207116) (lf 11289920812058490978322) (lf 11289920812058490978322)) (lf 2089183) (lf 3187075)) (node (node (lf 10671546503) (lf 116008409694228) (lf 10671546503) (lf 10671546503)) (node (lf 1663171) (lf 90170691747876) (lf 1663171) (lf 1663171)) (lf 16040943819) (lf 900803493189877784))) (node (node (node (lf 13221798021) (lf 139653009899548) (lf 13221798021) (lf 13221798021)) (node (lf 819747502366670982) (lf 129757338894444) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 100948774286038799349235726) (lf 6567833615037838524454) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16980353213)) (node (node (lf 42333143965709) (lf 9298113875234985246772) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739076749) (lf 1071960074534895624) (lf 130303739076749) (lf 130303739076749)) (lf 1728663) (lf 3506497)) (node (node (lf 114909770817677) (lf 950350789967396872) (lf 114909770817677) (lf 114909770817677)) (node (lf 1387137825643986964) (lf 8781397854696597929998) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1925349) (lf 16107618339)) (node (node (lf 10805780617) (lf 116011631378500) (lf 10805780617) (lf 10805780617)) (node (lf 8412670170696942895236) (lf 882798996190953514) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 139104396091597) (lf 837764098891808792))) (node (node (node (lf 40133852209159) (lf 16107651230) (lf 40133852209159) (lf 40133852209159)) (node (lf 97318121824421) (lf 846753704886501384) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535523156041) (lf 6567833617236861780010) (lf 44535523156041) (lf 44535523156041)) (lf 3187075)) (node (node (lf 774698310208405636) (lf 139652205297748) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 909361) (lf 765699906978791436) (lf 909361) (lf 909361)) (lf 2056413) (lf 3293521)) (node (node (lf 12013723795) (lf 950352989259120652) (lf 12013723795) (lf 12013723795)) (node (lf 12282405033) (lf 1071934784425279502) (lf 12282405033) (lf 12282405033)) (lf 7852630117) (lf 1080947483116503056)) (node (node (lf 88521357615255) (lf 950367284521107492) (lf 88521357615255) (lf 88521357615255)) (node (lf 99135754527527676485877828) (lf 97867273142322) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 140203907735759) (lf 1135039057694261272)))) (node (node (node (node (lf 1138823) (lf 131952938418204) (lf 1138823) (lf 1138823)) (node (lf 1368227) (lf 950357389318963242) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 6494019616045590200356) (lf 44535388872717) (lf 44535388872717)) (lf 7852679219)) (node (node (lf 110511187370117) (lf 139650460352552) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131685) (lf 87970057977864) (lf 26941055131685) (lf 26941055131685)) (node (lf 132505178579145) (lf 96764808724528) (lf 132505178579145) (lf 132505178579145)) (lf 3178773)) (node (node (lf 1187857) (lf 1144026468960534600) (lf 1187857) (lf 1187857)) (node (lf 3288702993) (lf 846770197829599244) (lf 3288702993) (lf 3288702993)) (lf 8389369885) (lf 3195245)) (node (node (lf 7822230218758660702340) (lf 1062972117136277518) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1126002723126591642) (lf 846774596413046804) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 13282128667113555558440) (lf 7822320286348798918672))) (node (node (node (lf 2483200005) (lf 927853678659469340) (lf 2483200005) (lf 2483200005)) (node (lf 125906229502117) (lf 116010288840752) (lf 125906229502117) (lf 125906229502117)) (node (lf 130306960629957) (lf 103365099716644) (lf 130306960629957) (lf 130306960629957)) (lf 17114816747)) (node (node (lf 11476770955) (lf 1144052855360946220) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125925) (lf 7674611221371986198536) (lf 130303739125925) (lf 130303739125925)) (node (lf 1744981) (lf 129754989494380) (lf 1744981) (lf 1744981)) (lf 3309861)) (node (node (lf 97316511015053) (lf 1144037464882282580) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213631667) (lf 765699907113009166) (lf 133603213631667) (lf 133603213631667)) (lf 12986944728738600517712) (lf 3441021)) (node (node (lf 1253401) (lf 116009483894820) (lf 1253401) (lf 1253401)) (node (lf 97926681115941660810297348) (lf 765703206855852070) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1941613) (lf 131951596109848))) (node (node (node (lf 2617319431) (lf 810740302507049000) (lf 2617319431) (lf 2617319431)) (node (lf 1035927981061849222) (lf 950373883738456132) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405666967751) (lf 792724801667334182) (lf 131405666967751) (lf 131405666967751)) (lf 140204511707358)) (node (node (lf 81000833945388945089052676) (lf 1135039059573309492) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707655931444491223180) (lf 8707800026287440527368) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 6510288981) (lf 3195205)) (node (node (lf 114910844559497) (lf 1004399483054063624) (lf 114910844559497) (lf 114910844559497)) (node (lf 12148170901) (lf 846773496498749454) (lf 12148170901) (lf 12148170901)) (lf 1990887) (lf 17047142563)) (node (node (lf 1946378251) (lf 129757338665068) (lf 1946378251) (lf 1946378251)) (node (lf 13893181639) (lf 1071950180540858410) (lf 13893181639) (lf 13893181639)) (lf 139104127393965) (lf 139650191786008))) (node (node (node (lf 40133852274697) (lf 131955086835788) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318121824393) (lf 630578722407284744) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535523123217) (lf 882808892466692138) (lf 44535523123217) (lf 44535523123217)) (lf 3326211)) (node (node (lf 918828891447050372) (lf 17047617718) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449436199) (lf 882793497290637324) (lf 7449436199) (lf 7449436199)) (lf 1826971) (lf 3318163)) (node (node (lf 29139004497941) (lf 950367282910494732) (lf 29139004497941) (lf 29139004497941)) (node (lf 1499305) (lf 792721505279934484) (lf 1499305) (lf 1499305)) (lf 7852564517) (lf 927820693310242832)) (node (node (lf 999887088878043286) (lf 1062965521542905892) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 114912455598217) (lf 12617777256) (lf 114912455598217) (lf 114912455598217)) (lf 1144046262788374758) (lf 94568603549724)))) (node (node (node (node (lf 1335435) (lf 113261912113180) (lf 1335435) (lf 1335435)) (node (lf 29140078370853) (lf 950373881993625642) (lf 29140078370853) (lf 29140078370853)) (node (lf 114912724082885) (lf 765702103586127908) (lf 114912724082885) (lf 114912724082885)) (lf 68727329415221)) (node (node (lf 110512261243017) (lf 1144027566324695080) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926403964965) (lf 7231862342004387381256) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353737) (lf 936846586813218866) (lf 132506252353737) (lf 132506252353737)) (lf 3408153)) (node (node (lf 26939175854089) (lf 1080977173957427276) (lf 26939175854089) (lf 26939175854089)) (node (lf 132503030833297) (lf 7231916387398939181068) (lf 132503030833297) (lf 132503030833297)) (lf 14832804045) (lf 3285391)) (node (node (lf 1677910035) (lf 116009215361044) (lf 1677910035) (lf 1677910035)) (node (lf 103916332548268) (lf 936830094138802196) (lf 103916332548268) (lf 103916332548268)) (lf 7449976939) (lf 1080980468465827856))) (node (node (node (lf 10000343173) (lf 139651667558428) (lf 10000343173) (lf 10000343173)) (node (lf 8412490009117514285188) (lf 116010422960178) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8707854109071898132676) (lf 8781532974780047196196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 9372081034555501134010)) (node (node (lf 13624270987) (lf 131953879056436) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511141) (lf 792708308187611144) (lf 103915728511141) (lf 103915728511141)) (lf 121510330671253) (lf 3162419)) (node (node (lf 114908697059465) (lf 1135039062526099552) (lf 114908697059465) (lf 114908697059465)) (node (lf 8929043885775664726162) (lf 936836692953399310) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15101206689) (lf 12483584028)) (node (node (lf 1261056275853262856) (lf 116009886548010) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 112713432342661) (lf 936839992696242214) (lf 112713432342661) (lf 112713432342661)) (lf 13429720636300764741676) (lf 102265185828888))) (node (node (node (lf 13355786375) (lf 131952939352108) (lf 13355786375) (lf 13355786375)) (node (lf 57727112241189) (lf 130856849883240) (lf 57727112241189) (lf 57727112241189)) (node (lf 131405532717199) (lf 936852087726800934) (lf 131405532717199) (lf 131405532717199)) (lf 2089201)) (node (node (lf 81000834017453136398098436) (lf 17047175350) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 3288686631) (lf 720654015100207116) (lf 3288686631) (lf 3288686631)) (lf 5973286937) (lf 3342661)) (node (node (lf 7674638247921714299016) (lf 116007604387848) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12685058197) (lf 882808890587643918) (lf 12685058197) (lf 12685058197)) (lf 1925283) (lf 139652205404244)) (node (node (lf 12550627475) (lf 950350791846445092) (lf 12550627475) (lf 12550627475)) (node (lf 13893165191) (lf 882802294725836848) (lf 13893165191) (lf 13893165191)) (lf 9298240007368015970476) (lf 1144024266716020760))) (node (node (node (lf 79791760605864921497911300) (lf 131956429013088) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342749833) (lf 7674485120582419595272) (lf 11342749833) (lf 11342749833)) (node (lf 53331750395921) (lf 1071960076816597034) (lf 53331750395921) (lf 53331750395921)) (lf 3211529)) (node (node (lf 87420906365067) (lf 131955221282894) (lf 87420906365067) (lf 87420906365067)) (node (lf 319503) (lf 1071944681640542220) (lf 319503) (lf 319503)) (lf 2056395) (lf 3473761)) (node (node (lf 83418980732527781374738436) (lf 950340894765252622) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1482905) (lf 936836693356052500) (lf 1482905) (lf 1482905)) (lf 15369543845) (lf 131951999713296)) (node (node (lf 88521357598865) (lf 950356289538883622) (lf 88521357598865) (lf 88521357598865)) (node (lf 114362699792520) (lf 1062957274937262148) (lf 114362699792520) (lf 114362699792520)) (lf 1144045712696983758) (lf 16107421724))))) (node (node (node (node (node (lf 155655) (lf 927833887449874460) (lf 155655) (lf 155655)) (node (lf 1008894837821472912) (lf 950373881725190182) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13893214411) (lf 129753110446188) (lf 13893214411) (lf 13893214411)) (lf 132507191877809)) (node (node (lf 92918464454791) (lf 1080958479843557416) (lf 92918464454791) (lf 92918464454791)) (node (lf 129205167038635) (lf 765699906710355976) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178595533) (lf 882808892869345328) (lf 132505178595533) (lf 132505178595533)) (lf 3293453)) (node (node (lf 113810124955783) (lf 139653010636896) (lf 113810124955783) (lf 113810124955783)) (node (lf 3288703017) (lf 846766899294666764) (lf 3288703017) (lf 3288703017)) (lf 6510321749) (lf 3309923)) (node (node (lf 117110136283283) (lf 950352989393338382) (lf 117110136283283) (lf 117110136283283)) (node (lf 102816351084699) (lf 846766899831537684) (lf 102816351084699) (lf 102816351084699)) (lf 16040911047) (lf 7822176171160722800656))) (node (node (node (lf 872488965) (lf 116560715481116) (lf 872488965) (lf 872488965)) (node (lf 88255274414891845003001860) (lf 950357389721616432) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130305886871693) (lf 792723701350400036) (lf 130305886871693) (lf 130305886871693)) (lf 112434676543674628493180980)) (node (node (lf 7379454317793767399558) (lf 1080962878158569516) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59926403915789) (lf 6494001586253917896712) (lf 59926403915789) (lf 59926403915789)) (node (lf 8855446076609906933904) (lf 1071964476071067716) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3391773)) (node (node (lf 44533509398541) (lf 139654084526156) (lf 44533509398541) (lf 44533509398541)) (node (lf 131953274978448) (lf 103363489103884) (lf 131953274978448) (lf 131953274978448)) (lf 778319) (lf 3342709)) (node (node (lf 12282175639) (lf 950356288330924052) (lf 12282175639) (lf 12282175639)) (node (lf 565315) (lf 103365100175396) (lf 565315) (lf 565315)) (lf 15906726091) (lf 86871619371032))) (node (node (node (lf 13221601413) (lf 1135023662652096540) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 14161510504) (lf 127005875314855) (lf 127005875314855)) (node (lf 8707854109071898083468) (lf 6567806593440074252326) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16980599021)) (node (node (lf 15944059559947) (lf 1144026467618357300) (lf 15944059559947) (lf 15944059559947)) (node (lf 130304007577741) (lf 936852085713534984) (lf 130304007577741) (lf 130304007577741)) (lf 729111) (lf 3350935)) (node (node (lf 97316510998665) (lf 122606285029384) (lf 97316510998665) (lf 97316510998665)) (node (lf 64324987412517) (lf 8781388847497343172622) (lf 64324987412517) (lf 64324987412517)) (lf 942187) (lf 16107724958)) (node (node (lf 88520954912905) (lf 122607493185586) (lf 88520954912905) (lf 88520954912905)) (node (lf 8412670172896167502018) (lf 792727003643379754) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 130307900154029) (lf 131951999778840))) (node (node (node (lf 13356032135) (lf 116560447651924) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 6272523563778688778248) (lf 57727649128485) (lf 57727649128485)) (node (lf 8781650092566125265038) (lf 936839989743452198) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1974497)) (node (node (lf 112709673787525) (lf 131955221250126) (lf 112709673787525) (lf 112709673787525)) (node (lf 3288653839) (lf 720657313635139596) (lf 3288653839) (lf 3288653839)) (lf 1827037) (lf 3539279)) (node (node (lf 10134659219) (lf 116009215295500) (lf 10134659219) (lf 10134659219)) (node (lf 12282388631) (lf 8781587005880947834894) (lf 12282388631) (lf 12282388631)) (lf 7852597349) (lf 139654889758844)) (node (node (lf 1279072873654468628) (lf 950357388916310052) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 44535120437257) (lf 96767761612848) (lf 44535120437257) (lf 44535120437257)) (lf 140203907735787) (lf 1080980469002698776)))) (node (node (node (node (lf 1138821) (lf 139649251344412) (lf 1138821) (lf 1138821)) (node (lf 352291) (lf 1071972720931880998) (lf 352291) (lf 352291)) (node (lf 8634004080183119200394) (lf 7674593222366639472676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16174948529)) (node (node (lf 84122371432581) (lf 1080962877890134056) (lf 84122371432581) (lf 84122371432581)) (node (lf 8633913990596238000266) (lf 936836692550746120) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 114912858284177) (lf 1071960077219250224) (lf 114912858284177) (lf 114912858284177)) (lf 3440913)) (node (node (lf 927828394321764490) (lf 7822338331533634011208) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288670225) (lf 846767998806310924) (lf 3288670225) (lf 3288670225)) (lf 8389369941) (lf 3309929)) (node (node (lf 810731505810817156) (lf 1004417075643023374) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126003273486450842) (lf 846773496901402644) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 1621353597059760200) (lf 131953610326032))) (node (node (node (lf 1409392645) (lf 954873077803057180) (lf 1409392645) (lf 1409392645)) (node (lf 125905692598437) (lf 116010288742448) (lf 125905692598437) (lf 125905692598437)) (node (lf 130306960662733) (lf 7674647265562168016932) (lf 130306960662733) (lf 130306960662733)) (lf 16980599019)) (node (node (lf 2885804043) (lf 7822320301741961707564) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 8781397851398063046664) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728707) (lf 129754989428840) (lf 1728707) (lf 1728707)) (lf 3195173)) (node (node (lf 10035389090457605750792) (lf 139654084542542) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 102816619602099) (lf 936825696092291084) (lf 102816619602099) (lf 102816619602099)) (lf 1826975) (lf 3219847)) (node (node (lf 12282224791) (lf 1062965520469164052) (lf 12282224791) (lf 12282224791)) (node (lf 1613893) (lf 1062939682751217700) (lf 1613893) (lf 1613893)) (lf 16040943787) (lf 918817891967795224))) (node (node (node (lf 7231862348606289805445) (lf 138554572242972) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981128999074) (lf 130856045215854) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100949364644900102929465358) (lf 846773498109362214) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 139104127525053)) (node (node (lf 42334217707533) (lf 1144030865664933940) (lf 42334217707533) (lf 42334217707533)) (node (lf 130304812884109) (lf 103363220766728) (lf 130304812884109) (lf 130304812884109)) (lf 1827015) (lf 3522881)) (node (node (lf 114910844559501) (lf 1004393985495842824) (lf 114910844559501) (lf 114910844559501)) (node (lf 1387172460461588500) (lf 846770197963816974) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 1990885) (lf 16107618467)) (node (node (lf 720660063086346376) (lf 122609506451536) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 8412670172895966150788) (lf 936842191719497770) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104396091565) (lf 1080962876816392216))) (node (node (node (lf 40134925950983) (lf 17047175326) (lf 40134925950983) (lf 40134925950983)) (node (lf 11342766245) (lf 7231754255613330292744) (lf 11342766245) (lf 11342766245)) (node (lf 53331750412365) (lf 846773498377797674) (lf 53331750412365) (lf 53331750412365)) (lf 3285391)) (node (node (lf 918813498284261508) (lf 131956429209696) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449485327) (lf 792721504743063564) (lf 7449485327) (lf 7449485327)) (lf 1810587) (lf 3391829)) (node (node (lf 12013756563) (lf 950357387305697292) (lf 12013756563) (lf 12013756563)) (node (lf 12282405017) (lf 738678309751390228) (lf 12282405017) (lf 12282405017)) (lf 7315693637) (lf 86871082500112)) (node (node (lf 88521357615247) (lf 950373881590972452) (lf 88521357615247) (lf 88521357615247)) (node (lf 99135164195684672269221896) (lf 97867273240626) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 140203773485263) (lf 139654084100120)))) (node (node (node (node (lf 1204359) (lf 139649519812636) (lf 1204359) (lf 1204359)) (node (lf 1400995) (lf 116011094589482) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 846770199440212004) (lf 59928820162573) (lf 59928820162573)) (lf 16846315699)) (node (node (lf 92919001391241) (lf 7822320299542938452008) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131661) (lf 6125057697579801018376) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724066449) (lf 1071953476122951728) (lf 114912724066449) (lf 114912724066449)) (lf 3277077)) (node (node (lf 9346855575561) (lf 1080987069293789256) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288670225) (lf 7231889365801174908940) (lf 3288670225) (lf 3288670225)) (lf 15101305045) (lf 3244397)) (node (node (lf 954862087049461892) (lf 1071972719321268238) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 103916399665325) (lf 7674647256766074994708) (lf 103916399665325) (lf 103916399665325)) (lf 1621353597059530792) (lf 1080973871395962896))) (node (node (node (lf 4630683653) (lf 954875276826345500) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565637) (lf 122607358607408) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793800333) (lf 1062952877159186468) (lf 121509793800333) (lf 121509793800333)) (lf 17114816699)) (node (node (lf 13624254603) (lf 102266796671028) (lf 13624254603) (lf 13624254603)) (node (lf 103915460059277) (lf 8781415865796572561416) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327135043605) (lf 114356994768976) (lf 64327135043605) (lf 64327135043605)) (lf 3326245)) (node (node (lf 114908697059469) (lf 1135039061720793172) (lf 114908697059469) (lf 114908697059469)) (node (lf 133603213598867) (lf 792721504877281294) (lf 133603213598867) (lf 133603213598867)) (lf 1585320401457348696) (lf 3383707)) (node (node (lf 1261021641035644936) (lf 122606553661476) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 97926681115943859833552900) (lf 792724804620124198) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68726792478765) (lf 139648177504280))) (node (node (node (lf 9597689991) (lf 900812295054622760) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 1062965523690389572) (lf 1384489) (lf 1384489)) (node (lf 131405666967695) (lf 7674647266661679644710) (lf 131405666967695) (lf 131405666967695)) (lf 2089213)) (node (node (lf 81000834017446539126980612) (lf 139654084329524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 8781587002582412951560) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 5973385241) (lf 3227973)) (node (node (lf 114910844690577) (lf 116011094310920) (lf 114910844690577) (lf 114910844690577)) (node (lf 103915996995749) (lf 7674638246268285353998) (lf 103915996995749) (lf 103915996995749)) (lf 1892547) (lf 17047249078)) (node (node (lf 10671579283) (lf 130856850292846) (lf 10671579283) (lf 10671579283)) (node (lf 15503794375) (lf 93469226729514) (lf 15503794375) (lf 15503794375)) (lf 9298240007368016167116) (lf 131953878827032))) (node (node (node (lf 40134926016521) (lf 131955221053518) (lf 40134926016521) (lf 40134926016521)) (node (lf 11342766217) (lf 720654014831771656) (lf 11342766217) (lf 11342766217)) (node (lf 53331750412305) (lf 936852087995236394) (lf 53331750412305) (lf 53331750412305)) (lf 3350935)) (node (node (lf 918828891648401540) (lf 139654889652348) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 352271) (lf 936836692819181580) (lf 352271) (lf 352271)) (lf 1728715) (lf 3375457)) (node (node (lf 46731190542357) (lf 950373879980359692) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499289) (lf 801728704534691860) (lf 1499289) (lf 1499289)) (lf 6778560549) (lf 131951059238928)) (node (node (lf 999887088878043278) (lf 1071972720797663268) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 114362699792580) (lf 129754989854828) (lf 114362699792580) (lf 114362699792580)) (lf 1080995317913796814) (lf 12215107612)))) (node (node (node (node (lf 1597579) (lf 116560447045660) (lf 1597579) (lf 1597579)) (node (lf 55528894308389) (lf 116009886089258) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323595) (lf 8781415881189735350308) (lf 130306155323595) (lf 130306155323595)) (lf 68727329300565)) (node (node (lf 6198790635083801870468) (lf 1080987067146305576) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926403964941) (lf 7674584199774221926408) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085524113) (lf 1071954575231877170) (lf 123709085524113) (lf 123709085524113)) (lf 3424537)) (node (node (lf 44531361898505) (lf 1080980472492359756) (lf 44531361898505) (lf 44531361898505)) (node (lf 132503030800529) (lf 7674638245168773726220) (lf 132503030800529) (lf 132503030800529)) (lf 16980353237) (lf 3482023)) (node (node (lf 1677910023) (lf 122606285127700) (lf 1677910023) (lf 1677910023)) (node (lf 138551150198964) (lf 747687708834709540) (lf 138551150198964) (lf 138551150198964)) (lf 7315742763) (lf 1144030863249014800))) (node (node (node (lf 11074084997) (lf 1008919572671741980) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 1062965522482430002) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8117504253868195217548) (lf 936838889426518052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2072701)) (node (node (lf 11476885643) (lf 139650460450868) (lf 11476885643) (lf 11476885643)) (node (lf 97318390243469) (lf 8781442887394336833544) (lf 97318390243469) (lf 97318390243469)) (lf 120960574963908) (lf 3309875)) (node (node (lf 97317584773263) (lf 139654084690016) (lf 97317584773263) (lf 97317584773263)) (node (lf 8929061900174174208146) (lf 87970460532750) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1013431976714698912) (lf 16107462684)) (node (node (lf 1261056275853246472) (lf 122606956314666) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 117111478853765) (lf 91270203375654) (lf 117111478853765) (lf 117111478853765)) (lf 110016824868412175078228012) (lf 900806797093830680))) (node (node (node (lf 10134610055) (lf 954862087652933684) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 14160920680) (lf 26940786663433) (lf 26940786663433)) (node (lf 131405532684431) (lf 103365233934374) (lf 131405532684431) (lf 131405532684431)) (lf 2089185)) (node (node (lf 95117487743115) (lf 131954818596936) (lf 95117487743115) (lf 95117487743115)) (node (lf 401451) (lf 6493893502061884063756) (lf 401451) (lf 401451)) (lf 1007709) (lf 3424585)) (node (node (lf 7674638256168252850316) (lf 122604674154504) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12148056213) (lf 936852086116188174) (lf 12148056213) (lf 12148056213)) (lf 1990851) (lf 17047617571)) (node (node (lf 12550627467) (lf 1004393987374891044) (lf 12550627467) (lf 12550627467)) (node (lf 15503777927) (lf 936845490254381104) (lf 15503777927) (lf 15503777927)) (lf 9298226494919463764140) (lf 1080976070956122136))) (node (node (node (lf 79791760605869319544422404) (lf 139653010407520) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11879653513) (lf 8781289765007005958152) (lf 11879653513) (lf 11879653513)) (node (lf 53331750363153) (lf 93466273841194) (lf 53331750363153) (lf 53331750363153)) (lf 3293449)) (node (node (lf 113809185431691) (lf 1008922877246570580) (lf 113809185431691) (lf 113809185431691)) (node (lf 909351) (lf 87970326413324) (lf 909351) (lf 909351)) (lf 1663131) (lf 3490145)) (node (node (lf 83418980840614172431630340) (lf 116009215311886) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1384601) (lf 87970863185940) (lf 1384601) (lf 1384601)) (lf 129757741613220) (lf 139648581107728)) (node (node (lf 123705863954585) (lf 1004399485067329574) (lf 123705863954585) (lf 123705863954585)) (node (lf 114362699776136) (lf 114359947558992) (lf 114362699776136) (lf 114362699776136)) (lf 16175194349) (lf 138549069316124))))) (node (node (node (node (node (lf 548871) (lf 954855485616750620) (lf 548871) (lf 548871)) (node (lf 123156108083344) (lf 116009617653798) (lf 123156108083344) (lf 123156108083344)) (node (lf 15772262603) (lf 6272640672762163413028) (lf 15772262603) (lf 15772262603)) (lf 16175177937)) (node (node (lf 110510650499207) (lf 1144008874626744360) (lf 110510650499207) (lf 110510650499207)) (node (lf 837764100167843978) (lf 792721504474628104) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 114912858316945) (lf 936852088397889584) (lf 114912858316945) (lf 114912858316945)) (lf 3326221)) (node (node (lf 711647915559436422) (lf 138554572750972) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 401453) (lf 7231862344203410636812) (lf 401453) (lf 401453)) (lf 6510321741) (lf 3178857)) (node (node (lf 117108257235077) (lf 950356287928270862) (lf 117108257235077) (lf 117108257235077)) (node (lf 138001260109995) (lf 7674584206371291693076) (lf 138001260109995) (lf 138001260109995)) (lf 16040911015) (lf 8264898028930557345808))) (node (node (node (lf 1409359877) (lf 16107651100) (lf 1409359877) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 1004400585250062384) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 121510062301381) (lf 8781442902787499622436) (lf 121510062301381) (lf 121510062301381)) (lf 2056315)) (node (node (lf 7379454317793767399556) (lf 131953610555436) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 97318390292645) (lf 846767998537875464) (lf 97318390292645) (lf 97318390292645)) (node (lf 8855446076609772716176) (lf 114361826607184) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3440925)) (node (node (lf 44533509398537) (lf 1080980472626577486) (lf 44533509398537) (lf 44533509398537)) (node (lf 1080961228892078224) (lf 1062952875548573708) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1843423) (lf 3252619)) (node (node (lf 10671546515) (lf 116011094409236) (lf 10671546515) (lf 10671546515)) (node (lf 1614019) (lf 882795697656070180) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 756688302966538264))) (node (node (node (lf 11074183301) (lf 139652204494876) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774343) (lf 14966816872) (lf 127004935774343) (lf 127004935774343)) (node (lf 61028331806735) (lf 846770199574429734) (lf 61028331806735) (lf 61028331806735)) (lf 16980484317)) (node (node (lf 15944059559941) (lf 7822347327737772490804) (lf 15944059559941) (lf 15944059559941)) (node (lf 103915460010125) (lf 103363220668424) (lf 103915460010125) (lf 103915460010125)) (lf 581655) (lf 3408193)) (node (node (lf 114908697043081) (lf 950349690455752712) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412501) (lf 846767998940528654) (lf 64324987412501) (lf 64324987412501)) (lf 106994141370981130044981282) (lf 17047249054)) (node (node (lf 10805780629) (lf 14161510560) (lf 10805780629) (lf 10805780629)) (node (lf 7822338331541218279556) (lf 801734202898137130) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 132507057823949) (lf 139648581173272))) (node (node (node (lf 1122313) (lf 16107618462) (lf 1122313) (lf 1122313)) (node (lf 57727112224777) (lf 6493884492663606050824) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092016033906830) (lf 1071947978162110502) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 139654890127584)) (node (node (lf 112711552868493) (lf 139651802644558) (lf 112711552868493) (lf 112711552868493)) (node (lf 7449485351) (lf 738678309214519308) (lf 7449485351) (lf 7449485351)) (lf 1810643) (lf 3211601)) (node (node (lf 10403094675) (lf 122606285062156) (lf 10403094675) (lf 10403094675)) (node (lf 12282290327) (lf 1071934784022577166) (lf 12282290327) (lf 12282290327)) (lf 7047258181) (lf 684626310076760080)) (node (node (lf 1279072873654468620) (lf 116011094540324) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 57729259970569) (lf 103366039699506) (lf 57729259970569) (lf 57729259970569)) (lf 140203907735783) (lf 1144030863785885720)))) (node (node (node (node (lf 1204357) (lf 100067101212700) (lf 1204357) (lf 1204357)) (node (lf 417827) (lf 116009617752102) (lf 417827) (lf 417827)) (node (lf 1679437) (lf 747687705076613156) (lf 1679437) (lf 1679437)) (lf 1085498367919390896)) (node (node (lf 92918464454789) (lf 131953610522664) (lf 92918464454789) (lf 92918464454789)) (node (lf 1053944578863022218) (lf 87970057879560) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132505178595473) (lf 936845486496284720) (lf 132505178595473) (lf 132505178595473)) (lf 3457297)) (node (node (lf 927828394321764486) (lf 1080976074177347656) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 401425) (lf 7231871351402665394188) (lf 401425) (lf 401425)) (lf 6241820701) (lf 3342697)) (node (node (lf 954846693886673028) (lf 122605076807694) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1126003273486385306) (lf 7674638249566820237332) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 1621353597059760168) (lf 139650191720464))) (node (node (node (lf 2483134469) (lf 131954817695772) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 122607358509104) (lf 99517145063557) (lf 99517145063557)) (node (lf 121510062301325) (lf 882808892064038948) (lf 121510062301325) (lf 121510062301325)) (lf 16980598971)) (node (node (lf 9597722763) (lf 7822338316140471222316) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059301) (lf 6494019600652427411464) (lf 103915460059301) (lf 103915460059301)) (node (lf 1990867) (lf 130854501073000) (lf 1990867) (lf 1990867)) (lf 3227941)) (node (node (lf 79724190736521) (lf 1144052857642647630) (lf 79724190736521) (lf 79724190736521)) (node (lf 102816485367955) (lf 738678309348737038) (lf 102816485367955) (lf 102816485367955)) (lf 1843297) (lf 3391869)) (node (node (lf 12282159239) (lf 1071972719723921428) (lf 12282159239) (lf 12282159239)) (node (lf 46734412161093) (lf 1071946882005975076) (lf 46734412161093) (lf 46734412161093)) (lf 16846250155) (lf 954846689523630104))) (node (node (node (lf 1105927) (lf 17047617564) (lf 1105927) (lf 1105927)) (node (lf 1035920284480454790) (lf 14161510516) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 100949364644899552838074382) (lf 7674638259462424887334) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 1139548160517701820)) (node (node (lf 42334217805837) (lf 1080987067951611956) (lf 42334217805837) (lf 42334217805837)) (node (lf 6936768500368374268044) (lf 7674728314962298044424) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1630359) (lf 3547567)) (node (node (lf 97317584773257) (lf 950352988990685192) (lf 97317584773257) (lf 97317584773257)) (node (lf 12685058227) (lf 8707628892800135020558) (lf 12685058227) (lf 12685058227)) (lf 1876131) (lf 16107618371)) (node (node (lf 1269787) (lf 14966587496) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 93469226631210) (lf 1630279) (lf 1630279)) (lf 132507057627309) (lf 1144013271599579160))) (node (node (node (lf 13745036271621) (lf 131954818400328) (lf 13745036271621) (lf 13745036271621)) (node (lf 92919941079177) (lf 7674476113383164837896) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523155985) (lf 792727000690589738) (lf 44535523155985) (lf 44535523155985)) (lf 3293443)) (node (node (lf 7527046280383705464964) (lf 139653010604128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 352295) (lf 801728703997820940) (lf 352295) (lf 352295)) (lf 1827019) (lf 3424597)) (node (node (lf 7748434236364146507923) (lf 116011094343692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499317) (lf 747685509006147604) (lf 1499317) (lf 1499317)) (lf 7315693605) (lf 756683904920027152)) (node (node (lf 88521357582479) (lf 116009483436068) (lf 88521357582479) (lf 88521357582479)) (node (lf 114912455614661) (lf 107764757299268) (lf 114912455614661) (lf 114912455614661)) (lf 140203773452495) (lf 1144052854018768920)))) (node (node (node (node (lf 1335431) (lf 131953475354652) (lf 1335431) (lf 1335431)) (node (lf 1466531) (lf 122608164356138) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 7231889378995314442276) (lf 59928551661581) (lf 59928551661581)) (lf 137455262646450)) (node (node (lf 110511187435657) (lf 7822338313941447966760) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926672416811) (lf 6493992579054663139336) (lf 59926672416811) (lf 59926672416811)) (node (lf 123709085556881) (lf 103366039339058) (lf 123709085556881) (lf 123709085556881)) (lf 3293461)) (node (node (lf 26939175854093) (lf 1144037464076976200) (lf 26939175854093) (lf 26939175854093)) (node (lf 97318390276241) (lf 765688910251900940) (lf 97318390276241) (lf 97318390276241)) (lf 15101305037) (lf 3309933)) (node (node (lf 954862087250813060) (lf 1071979316391034894) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 139100906021045) (lf 1062952876085444628) (lf 139100906021045) (lf 139100906021045)) (lf 1621353596925313064) (lf 1080976070419251216))) (node (node (node (lf 4630814725) (lf 1008918473160097820) (lf 4630814725) (lf 4630814725)) (node (lf 6641602578041397330052) (lf 116011094655026) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130305886822541) (lf 1071960076413943844) (lf 130305886822541) (lf 130305886822541)) (lf 16846315707)) (node (node (lf 10403045515) (lf 131953610620980) (lf 10403045515) (lf 10403045515)) (node (lf 130304812884139) (lf 846773496096096264) (lf 130304812884139) (lf 130304812884139)) (node (lf 102762089264516544363790356) (lf 130849669234792) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3162407)) (node (node (lf 88520417992841) (lf 139654084591700) (lf 88520417992841) (lf 88520417992841)) (node (lf 6863008549520194945170) (lf 103364831592462) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1585320401457348688) (lf 10940039196)) (node (node (lf 10330573011789929414664) (lf 116009618112550) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 117111747322053) (lf 801732003874881574) (lf 117111747322053) (lf 117111747322053)) (lf 68726792233005) (lf 756691609017712664))) (node (node (node (lf 10134560903) (lf 954855490583167016) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 1062965524495695952) (lf 26940786663461) (lf 26940786663461)) (node (lf 131405532717255) (lf 8781451911086266007590) (lf 131405532717255) (lf 131405532717255)) (lf 17114833137)) (node (node (lf 81000834017453136398098442) (lf 1144052855897817140) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8707709974640019669132) (lf 936823497069035528) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 6510288969) (lf 3260741)) (node (node (lf 6493974569610265067656) (lf 122608164077576) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 103915996995733) (lf 8781442890692871716878) (lf 103915996995733) (lf 103915996995733)) (lf 1990891) (lf 16107724986)) (node (node (lf 10671579275) (lf 14161281140) (lf 10671579275) (lf 10671579275)) (node (lf 13490512007) (lf 801737501433020464) (lf 13490512007) (lf 13490512007)) (lf 9298240007368016167084) (lf 139650460221464))) (node (node (node (lf 40134926082057) (lf 131955623706708) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879653541) (lf 6493893499862860808200) (lf 11879653541) (lf 11879653541)) (node (lf 53331750395977) (lf 103365502369834) (lf 53331750395977) (lf 53331750395977)) (lf 3547567)) (node (node (lf 1171471) (lf 131955087065164) (lf 1171471) (lf 1171471)) (node (lf 909355) (lf 87970326315020) (lf 909355) (lf 909355)) (lf 2056403) (lf 3408225)) (node (node (lf 46732801155093) (lf 1062965519932293132) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148088985) (lf 103364831641620) (lf 12148088985) (lf 12148088985)) (lf 15906676933) (lf 139647640633360)) (node (node (lf 999887088878010510) (lf 116009483534372) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 936859236700815496) (lf 130854501482606) (lf 936859236700815496) (lf 936859236700815496)) (lf 1144046262788374734) (lf 113260301500444)))) (node (node (node (node (lf 1335443) (lf 123157516910620) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1062965521945559082) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 114912724082829) (lf 6567833613938326896676) (lf 114912724082829) (lf 114912724082829)) (lf 68727329300533)) (node (node (lf 7379382255801213173892) (lf 1144037461929492520) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055082509) (lf 738665112659066888) (lf 26941055082509) (lf 26941055082509)) (node (lf 132505178546321) (lf 936856487249707076) (lf 132505178546321) (lf 132505178546321)) (lf 3473689)) (node (node (lf 44533509398543) (lf 1144030867275546700) (lf 44533509398543) (lf 44533509398543)) (node (lf 97318323159184) (lf 7674647252368028483596) (lf 97318323159184) (lf 97318323159184)) (lf 16980353229) (lf 3195253)) (node (node (lf 10268893331) (lf 950349691261059092) (lf 10268893331) (lf 10268893331)) (node (lf 138551150198956) (lf 765702107344224292) (lf 138551150198956) (lf 138551150198956)) (lf 7449960491) (lf 1080987065535692816))) (node (node (node (lf 13221568645) (lf 131955220398108) (lf 13221568645) (lf 13221568645)) (node (lf 8412526040113556504708) (lf 116011631607876) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707800064226900869260) (lf 8781587017975575740452) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1711436586065756252)) (node (node (lf 13624500363) (lf 7527172400960118521908) (lf 13624500363) (lf 13624500363)) (node (lf 130304007577765) (lf 846774595607740424) (lf 130304007577765) (lf 130304007577765)) (lf 990909030104334484) (lf 3326259)) (node (node (lf 114909770817679) (lf 1144052858850607200) (lf 114909770817679) (lf 114909770817679)) (node (lf 8929061901273685835922) (lf 1062937482520002574) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 843877) (lf 16107724828)) (node (node (lf 10268893333) (lf 116010289201200) (lf 10268893333) (lf 10268893333)) (node (lf 125908377247941) (lf 1062940782262845478) (lf 125908377247941) (lf 125908377247941)) (lf 13429788191944442740780) (lf 918821195603345432))) (node (node (node (lf 11208351879) (lf 131953476223028) (lf 11208351879) (lf 11208351879)) (node (lf 57727649128487) (lf 129756532998252) (lf 57727649128487) (lf 57727649128487)) (node (lf 8781650092566125297862) (lf 1062952877293404198) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 2072817)) (node (node (lf 112709673787531) (lf 139651399991368) (lf 112709673787531) (lf 112709673787531)) (node (lf 3288686607) (lf 846754804666581004) (lf 3288686607) (lf 3288686607)) (lf 761883) (lf 3391821)) (node (node (lf 7674638256168252850312) (lf 1062965519663857672) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 103915996881045) (lf 103363623321614) (lf 103915996881045) (lf 103915996881045)) (lf 8929278100447367282850) (lf 17047617699)) (node (node (lf 837756402512576650) (lf 950352990869733412) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8486430125394151096454) (lf 96767761514544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 9298240007367613317292) (lf 1144026465739309080))) (node (node (node (lf 79791760605869320014209030) (lf 138554572521596) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 792726454291169416) (lf 7674512142180183867400) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12396576851988690042896) (lf 801737497674924080) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3326217)) (node (node (lf 87420906365063) (lf 131955623936084) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449403407) (lf 6272631652368769122316) (lf 7449403407) (lf 7449403407)) (lf 2056347) (lf 3514795)) (node (node (lf 83418980840616371454885892) (lf 122606285078542) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 100067639099544) (lf 1062937482922655764) (lf 100067639099544) (lf 100067639099544)) (lf 1892455) (lf 7379454313390888255504)) (node (node (lf 123705863954577) (lf 950357389050527782) (lf 123705863954577) (lf 123705863954577)) (node (lf 1663051) (lf 114359947657296) (lf 1663051) (lf 1663051)) (lf 132507192107217) (lf 17046945820))))))
set_option maxRecDepth 524288 in
private def p23797 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35162548d449aaf0cb41c64d5583ae03ec0f84d538a0a05dc66a4d5183b214b465e838d034e06b419d4d4f835a32f26a6c4d90a69352e1e983fa8e5f1cc43974d498e661bbc25c4d478c7e333465d46ef8e521bba66ac4a909a612e466a8cba8ddb1bb4398869a9a8b12e437787290d4e0792666cccd0e5d350e19683a08d4b1cc435248858cb622126a0c1a11979176e29385da9a7f075c0f94223806e088a69ec51b076e12fa35bc0b3156919e603d86b70e5619e269dc5ad0be533fe109858919fd1c9e10984d10b121c9a69cc5570ab605b419e4d318ab6154402c824e9a5b010407940f5826603aa05ec0bd0a0103c6078800d01e934ae3018322888b161c2d6844504a52b4e2d38288959f168416b4ab9820e2ace02e84d09553180c1924a7b8a2a1302393c065049d1c8605c828a86730ce456243cd8092065219cc3cd06c62aa419c83811a610f3619c8ab9042e2b141c083cc8db3140465c842301e50f3655982f505de0f3453d805f15511abe37986d88c2333bc35545bd87aa0fea2aec25b15510f361778aa904e2092a19ccab9042e166454e82091a5634b469c8339066e15342ae8611001e05a456b8a7f0ae600cc1a482270d5e1ac4393871b0e2a1c84562839b073a0aa4161863d15662b4c312859d096612d42de83cd159d34e66958ab906c62aa4562839b055234c269bc1691a6b01040c64d3388461402698c2ef156534be2c185929a5b34ac148839b158934ae1a78ac4879b103c1e64d2987ae008256ac3a5096a0eca55ccab91a520d8c10b8d2b04a6161c1758ad49a57017c1748a7a9a532ae41718aa89a4f166c2dc4cff80ca0942392c58909a1166667f85988ceb19d4392470b8e4e1c2a692c5a10bad348e0ee81db00411a0639686808cd319a40044d2183b60e3268fc5790bad34762d7850094df010c1088359047d228e1d3843707991d261d28571096a0ed234bc211008e0d7c11f466b8a3a1302210c433084214022ccc5990cd62ae41088749052233e456783a51a3a08ec11c800d0046010c0238a6f14fe0a541518ab315a62b1434b85a7051a2b041cb8ad70bba15c425a88a29a3b1d241488cf9159e0e942cc866b157215842bc8ad315ae0a8c14b8a6f15662b140218d1701660d7c1aa8a7f158203cc25a80351147103c45183b48e931d2456246bb8e561aea350c1bb0cef19dc350472389f61102338c6710e45346e1d383cc9a3301942684d0f8e361c823a4c3590e91228e309866d8dae19b439086228e9316646618acf1a1e15e45698d1714de10fc20b87491145345e1088043058e08da687c21104721d26157874899d3017c1274749956619ac55c8ce905be1d2402f8a7a8e932acc3358ab9042233a4170824f0b0e2b522ccc7490b311c6633a871899df1cac35b4749841a2acc687820f158208346778ab28b330d043358ab9042233fc2cc8291047208dc2bc804315a60a8c5374599868233fc10885990af208e41648ac48b3333fc56b87491a1e2acc2cc8ad30ad60d046618acf1a2629bc1638ac49a2702ac20b87110501330e108804b0af608f23a4cad715a60d043358ab9042233e411c8237159e15240058043008e29bc21f8a7f082e0d1c3a48ac106c6094a2cccad3068208442cc859d1566343c661823699ff19ac6898cfe9a2b0ea4030845d0b0a0f7a689c66b1572084417582e915aa29ec2d680b91a1e0a2a688c5a30b4a1402687c2af158933be1a0821119de152c2a68ac507020cf400c828c99df0d04108823f001a003c677833d0aae0a3234bc04314de00343358ab904220a8c5628ad307021a5a686c6490bb933fe1368ce88cd733fc3354d0184d60844685823b0a92152c6804d0b801600341278551051534262d3828a9a0f0e9c025857b079134161d3804b0af60f2a34bc5a7051919c633886969a0712d43114d01849e1116009828a887f1114274843e99ff0aec5624cfd8812110267dc7170d0b1bcc34246d58d061ae639386d48cd709dc1088cf9159e33f43358cfb047119ae0238a7f008629bc011800d074a08442a585610af22b4c56b8417096a0ed4368866b0d720a2c559820d0b3a02ac14e828099fb09dc108823719f70d645624cf98422012c2bd823a99ef1c5467ac7270d5d33ce2b78033044d33c62d880bf051933be1c08ac48e932aa43a4830319d20b941738a7b15aa2af605c8ab58b5a0a2a388c5bb0d721cac38845df8b02163a2edc5150a79043e2ed854b0bbd04360868013021d2abe55782dd05ee2af2557caaf05d62ad2551ccef15460b8c5574cef85de0b745524ced817e1402675c0b90b4e0a3a674caa915720b6c5594ce78c1a0c92672c4ab09a12a7e12f8257153d331e2948cc699c702cc15580ea99c316b42fa4cdf8b5e0a2a66ec3910c7318e431b855e99b733040fc8cd983ae008266bc5ab0b52140266ac6f70b2f1cc437645958b2e14fc2ca4cd383ae0302668c50b03c614cc667c6a5199b1cc437b4ccb974e09dc5ed4cc995ce09dc5764cc787a61192662c62f0c9d1b9e31a8615067917e62d6828e8bef17e42a885f687171b4c39686e687130e2c27f8388998700341454cc1834e07540fc4cbf8bda042a65ec1d903e532ee29184d30a0a14d220cc50708f61062298c4d90a6132e605880b50a012a6e104822294db2a6c017802914d92a6e58380251535) (q (ReplayFast.packedGroup 6 0x14c600585309c37012468d4a5194a22fe270cc579059608fa70bc38d19be0e225f3c00d051529465f38345174928e652889e9068a28e270ac2b9037937e60598df8850b0a142af4e1395b629d40908b34832f0f4c24583fa8323065c00781909c2312640ad4e0f82e6148a062c0cb018a00261d886db0011383602180ea9c1702e40104e0988aa129268fc5a71a3d381e059828a9c0b12142314d9380b2364a701c3ab0a01380628285329bff16c405f828a898b07642624dfd8af237ee021823e9bf3152c1454df7865a37d631a838c8dab1b541d84df38db61ad22f6c5ef0bda157a6f8c577079137be1ef84d09bdb02bc0754deb87a6117a6f4c045078d379e27e84409bcb0f446bb4db39b6612a26f1c05f04a5378631783970c9d377e0e781f897fb0ccc30b4bbb8af6346a37dcbfd1776096c5d446e38dc61bea6eec46d1aed376e1e984a29bb316842ec4dd7875a130a6eac0450791374e05780ee87db1b741f6450d8a1a05dc31084a89ba314ec1034dcf807e027a6e6c055013d372e00a818c814f01740534dc9807e00e421f4dc7808203aa376c6ed036937162dd86f30e11370e1c385009b8307640fc4dbf803206326dec0b9156936ee37f81b7075a131c1f6445b99ae116c2064db9881210f26dbc3d1089519ce2c786730e1136d601f83c6835f101c28041a9835e06a26d9c5970dee14d26d8c4b70b2e1bdc2994daf834e00826d6c0c1004136ae35a86c50b1d36a6202845e9b4f10042254da589c2112a6d1c569153536860d3816e9b3f161c1294d9d8cde151a6cdc0b301e51a4e33486929af3012c2bd823e9aef10042244d738a16366a6acc0490791351e20284609a4f0edc1fe441d883a1402689c3d307e933ce0b88d6499ab33546794d0b8a361bfa679c0a3007600fc2614cdb807600fc25f4cd5835e334602d84d095a70efc37f41a98352008254fc56d1a251cc62848d468a47148c6b9472d8a5a336a395c52319a11c7e2828cd48e3b144c6bc471b8a4635da111c57504451c4e2968d588e1f158c6934705842a2b4a222c21508891b3e12e8a9e8a730854685428984260a22292c20919e512e629185388657083c1954281841a0a021d8c3a507610ece1d283b2876b0e941da422184120882113c209044d112e292844a895312a425c45378a4614da227c525089d11262928448889b149422642258412089210fc209043d1b0e36786c28ce71cb433947038e5a1c7a369c72d0da51ab639686ac8de71cb4389468f8e3a1a3a36fc7310dbd1b0639886c08d8b1b1438746db8d8a1b6a375c6f30dd519f6379867c8d2b1c6c34a46698e5619a22a3c7050a8d19ce3818546801319cc00442418b06082e10582409b371364299c5230a6512f628d84bc9aeb149c6ba4d3f8a5a34fa6aec2171ab91d2601a87488e4308543904ce9842633a235bc2150d6d33ae10a8cea9b33161c6704cdf842a337a373c2170dcd17e610a85f8847f084411f423d842208f21e2c3a707890f2e1d383ca8c2f12bc30b416f896205ba11cc211047108ee108823a846f084411b425184260942129c21304a50a1e10a82868a7b149c29e424f8426093a126c2130499092e109824a897f12ac25f440d875610321e3c3a7078d0f261d383c888c314a423043df87520f7a147c215051d2b0610a8288851b0854146428b842a0a2a231c52908c5117e294845e88cb14a423244678a52119a329c52b0ca52a762cc8a9c86730ce4560433d842e0cf219fc217067d0cee10b833a866f085c19b41f78a5a07da0f8c52d03e107ce29681f283eb14b40fa4cf1842a33c2680c2a71a0133062968cc083f314b40fc4d9787aa1342443c3d3091a0fea298c015032506ee26c85230376221c2984d95880a1102350c6a10e01364e01c809c9b2314a41e984d09ab709846054d558a5a35526a4c6211a9135063108d409a9312a4289863f02f235226a6c5231a99351607d80ff004135062898d448e53068465e45358a4614d2316cd5b036907f629381fd1a8118ae316862b0abd1b7639486dc9b13221c0da44db89b606ea354c6cf0d51355e353869d036903960728020896f12a425b41e78196079a6a2c1791a8919be00486f30cdd2ad610a8ab49a1305c40f24aa18a223622348c6cf0d211cd656c8aa104b62ab2370c7350dc1131631783971aad06f610a8d08836b06f426281b49b1f01dc55144dd89c613740f24d8d8d3a1b2225ec4ab097934f62558d3c9b171c0436683a29b13032c0f44abd957a359a0dcc4d50371361e18583a29b0b05d40f244c18956130255ec63503b22af46c04d83831606140104d818a5a06b40ec81f89aff10142804d4f8a5a353a6bec30f0745020e046808300411b3636786cc8dc71c7437141b982ea06e255ecabd071d32f62968cbc898306242604d7b895e14026bcc17303c935de26b847d0a6519ae255866a9a9b142c6a64a7b895629ea6bac517092e14f26b9c50b09b235340dc88878df21a76394869c910b22144434d7188aa17d26b7c6330c62157a6b6c041031a00640794d6b895e18c430b44c38956130a6b4c2f91919359e29586350ca53596255851b0981358e25584c0897b0edc25e4d6197c62f141798bb49abf019c0dd46ff895612f237ec6ff0df935760b483369ab70794352869a9ab306ac053c3d709a10296052800b014d) (ReplayFast.packedGroup 6 0x14b4317851f0a012aee0ec81f0955712b41d484d09413145437f473594121cd4130826718212a5613c823a94132b64633825918851b3e54a8a090d9e303c1318aaa94b73a0463a4a09952a2aec612825918a127f615685d893e32dd41a28b6c81fb03f4205846093bb122c68949cd94563ba450b48a3808a15dc451498f8852341a4aecf0512e1253610b8215072125160598e148d07285c14d8a4a8a4f0de434185271d8625140a4831e928b1a0c2938ec3128a25260a2831e928b364c34185271d860c8418f814d026627f44a48603099a0fec4e68945129a0fa4504898f05fe296a4a6c52d10a925264a689dd13e209844a4494d9d5e253412d895c9d5f09641338a089b273b0476184f309e20dbc126824b0aa2004c145838f069e0e4a4cec1451b251dfe02c809c8d07149c76184cd133a0dec1b78ed9111e197c341803900b2028c04e8251028e15242a8858707ea183c21b85dc8d073b641bd836f111e26744fe8ec3110a133477289c10d063ad44e789450626181c75789cd07f6057c1f4877e9db326744fe836f1dc2254e51789529d7f15441454df989e613c41c649fd9d82149c76184f309e20d640218351047637e41c8499d933a3b0427984f113fa0d6476c499d86f60d0477a835906b63b9475f899d1372273c2b480330b063c0a77aca2b1d860c1c4424ee9852627a276dc01101e53ae65258a2b054227a273bc0431ced3ad64da89c1052626f24eac0430475274e0a1820292cf362c65d4683936a274c15089c08a4f2754293852d0d063ae44bf46839e1a3ad41a7868309e613c44b389b51dea3b04152829f0726274c75389c09d6b1a0c27984f11d820e3c75789c91d863c4475a8edb027a28ac77489711e122212341c4f309e20d641a886828657184c1954f118a4e14b40e5813704093c3e4b88f099e1227a24eac9d51e1b149c2968eb89e17004c1454f09853e28aa783c03d04753c164f482a514953c0e2c78e3d04493c0604a82009dff01ec77dc67d0d653be62a885d893ab3be477d89d49dfb18241904efb9d820e5c4e449d58a56149c33386030602275277ac34106b20d6c1a789b5133a27144ec802f1de93be64e0896713920d041ac835b069e26d44ce89c513b200bc77bc29f1deb15cc1138ef382c6184c35586bb06553bc629585270c1a199a777c417115528be517895d04c627c2517c2651ddd254e4f1895304ce28ba76ac61302c60caa761ced51d853bbe13489489ddb161c1264eeb80be092a774cee904ae09744a44ee9929a098c4ee4ee78b3616ea772c5270a5a0802771c059049d3b8602c824a93fb27f477089dd04ca2822770c25f04ae27c24fec9e3145e096c4fe4edf80a201ea76ec11500a201e276dc5270a5a0ddc1004683871a3b02068c68301a13b661a8838c9daf152c1474ed5872a3b02769c2731da30164767c587049d3b36029820a9d970fa42c84ec982260432763c5290a5617da762c5810b2103b608980ec9d8713cc2788ec1071a0cb4295852d10d13b06295852d10d917162e2855e9d7f149c296820113693af6294852b1d6716b47594ebb817217e275cc37b04013ade08982029d6b149c29682029c03134c7004eb38b0e17ea758c58719d13abe294852d1d5b02e402f81109d5700a454d4ea980ca017c2304ea78b4e0ab43904cf78ade3a8c67b85ba9d4b16042b48e3f1d4535c62d085870bfe35c2751c02f153514fe29f85410b753a8603d8e9f8db619fa74ec3d108e2112a72fc039025e397a74dc5a10ba93a6628e86fe8bd317a41ec845e9d2f146c20284850b8e0efc21d4e958206334a299c4d708e214ca749c167016e0082748c4d709713a3e02f8e5a9d1b0e546fb408d811a061c0e64e8b963230841528c8a9cd3169c2bc82b30bb12a96158804301e52a56552826504be09a454a4aa59cd2099c12d8aa49cd339a454b4e8998662c9414f8c889d0f2a3c5de825917553a1601d80a29d072e8c5db825b17d53a066188299164539fe73f8e7116260a6c5824e71853a39c273fcb27186a0a6463c4e7d801a00640c74e7b84b6097c6104e79807a39de2bc823a9ceb1a443804e7398622c8c14f8c869ce30a9460a4e6f808608da736c5ad158139ae14d8b7e9cd309846044e6784f208da6f1c1010be9137e2bc823883d3161c6f141e183c2137c0f44e658a0e14ca731c10502060082730c0451cbf02bc0764559808e012c25f45558aaa15642fa4e5d8a9617d272dc2530b0e194a72cc3b71c49395e37f8e531ac539566b186ff02d2394e024818c9ca3127c1fd4e4f893e341a726c72504a5392e6608e4b03f21cb427e83db08c1392e26781ab08c2392620580208b4b16942064e4785ca2f02722c041008a12fa6a2ce371a8a336671b81f703ea06ac66c4e43811e02140104e1980863862720c0af021538fe2c88e3d8d8a1ad271dc4fb087538e60ec81f49c4b02647124e3783aa069c0f9471f8c421c7a6d9c5051b6537ce6f983b09b4307546d040c5818e031271ac59100f638ce33e870c9c631bdc6a64e2f83aa1402716c03901d938ae2368401089936be0d58dae893b12741fd4e298c66194a341ccf50d05389e1678ceb05b1389624f83fc9c3f387c7138e2518d9389e149829f1625389614c8b189c3f308470f8c149c470a4c1508c789c430a6c6454e1f852a2c1270ec1650361))) (q (ReplayFast.packedGroup 6 0x23827f6c30b111d3fae09083a29fd33e141d14fe78b561032730c42b1cc117de22a85f69f2b159c7ca4fe583b218d41c74fe398ee31741788b5e9fc33f84606826109513f8610c8267095129b60158a6c9fbf146c1db843a9b13362429a4fdd894612f42524017802e006c0854fdb842e08541c94fd9895e0cf27ebc1a103e13f5605d810a9fa72bb408a8a869eab15247aa4f4d8ae63d327c0c4d119ae3e02711c60d064536c60a4813303e1305660a8e231b6231b260acc21186a0a5c60a4fd183ae07c2757c0211a463aba74ac49f1d2a1b3a7e7c1fb0e513f36013856507ce12d41d98fcb9d2e164a7e4c1c109a13f160e48fc48c2300a476686111535325e13b8c969f8f0aec6a44fc5807609f409c8ef49f87391c7894fc187020cf23ecc56f054a3a8a3cec03b03291e6e3ce865b0f3506be0d7855e8f0b0dac3c243ed89ae0f441f6479381c203a401047858ca63ac41b447698ed21e1403b80710f251da63b487d89f7f10441f283b08bb30a442ec466d896a19b456a4fbd965e0bd45cf4fbb888e11fa5d8c343068e2ec2723c3670e4d33fe0d28d96992f0aec1ac82389873173c21f4c2b99fe094403184d08a4b0d242924b9997322f8c7238b4097332e6417682ff17692e6659a82e716612e4e009800d01412e165c98b8518720d1c6154b93992e2e4c1a28b98992f0d241a18c969f7315cc1a4803304493ede0d6865309fe07e27bdcd29004202241fb4e4580aa39026dcc1d503e11bb60bb86ed0a19068e0d181fb01fe07c2338c0970a360edc69e84951c8a0fdc0c18d2901be36e20bec163096a184c0be86710c490ed60be8f7b0769376e6ed84a69247005400c810a83bf059c0ef45118a22144c4914fb58d4a1bdc29b4e759cea04aa7d9c56707ce00047d8ce9f07613ebe78182d5046d3eb625884ab03293eae0288025022a01ea7d4c5630b063b2a7d3c27d1f4b072c04e4f998aea1ab43698f9904493a2e05c828e96ab3a2c5aa4e8f83b218d46b38dbd071d396e72d8e8f035607e27d1c5af0519118e22f846307b6041a7d0cab50026093a7cfc2651d453e7602c826f01453a2e7ce8e8b053e2c9a7cec2a505422c625aacc3516aa3a2a6f7c7251bdd1a4e2d78ac082f71a4c0bd45078a0e11ec29b4f9b82ce06327ccc17707653e5e0128563082e3e561f383b09f270acc7614f918b4e1c82788c5090a6d01fe097807e8b6316c47884d519ec2354254fc20d153d33362848ccc9f1f161c69d4e9188fa3a427c6c5cf092611027c5c2d51e060b3a5aac2a316091e163c2807311290efe1df823e95c32b840908b549f1312c4257833a9d03101474045478c3218742a34f8789b23cca7c2c30f0f193cae0218f2a9f07173c220843f080e3c4416b82d50632330a701c4ad1c053e062c285f49eff10142314d5f9abe056a7bec5d30c9d333666686409ef71a5436b4f7988ea23927bbc4930c1d38162028e0495a312ac2948405090a17a45684d7f8a5235fa25fc3c1097d3c962c883b11d2f1b4c3844481880a12046f54d7b8a5217a42994ad19d2e3c92299c55f0c7235ea1f6c47107da14ca254cad1187a096463143d987b2134200fc17509510046008801f03193cd604c83171e693dd62bb8d1a9ee70a6c5e44f71808e06527b7c57b07953db602382369c8b061c7224d099a12358a7b5c21704260da27b4c51d095618bc1c18d330dfd3d9e0ab816101ee11a42254f6586d607a27b1c81902ee211a7b0c217042a0e2279ac4951e693d7e2e7831b05b13d766b383691b320e4a7adc5770dfd3d6618181609eaf121c6a34f558aa2175a559c06115650f5e1eb81109ea718240874f5180aa00827a7c49507f53d3601482249e970c3c3d04f49885637a2405c30b10153d1e24c843e9e8b0c3c09643bf877e12fa7a1c49902b93d062b482269e7f02640b04f3d80be041a79dc36b049d39161de8cdb1c8a15640264f39861620226f2c46b1bc93cde18a83a29e6b039c0b044838a2e120c29e43ed87da1be2799c5090a69114e22984d09e6334542684da788da369a797c5fd1acd3c8e2008f229e5b026c0cb4f2b85623ad2794c57707893c9e2d8840c9e4b18e42804f2388de112a790c36509a112261e9848907ed34a61d48d289e3f1a0433d489d8616227278ec09907f53c6e0b0845502ad119e12983d90b0e119a3e4c0af00aa041a3b4c7c900ea1da278cc04b17753c5e0238ec29abb35745284f1582d20cf2789c24b049a018c3924f11817e0a3a786c3d719c93c261088215059d3c160b4835306753c0e2bc823c8bab169c2ea4ef580aa0272774c2ab1d693b962a685570ba93b661eb83fa9ccb11b47324ec38af208fa75ac0b301dd3abe141838e9d2b330c1fe4e8187b6119a733c52907a63392724c5c30abd376e1fc8ddb07f9386e2bb8e1a9c533a6c71485d499db14ac31a8ced071d1e5623b87949c4312246a54e1581ba038c010416f87b61282040c19f02dd01fe02a80390141000603f8001010133de1528cf683cf14440f347318c421cc24fec5a713f936c61498e20933b09cc4ce4d9388163a52552c0b31549352601e8e669a2702e41434c67835a07ca286c4d50a19088e104822298a3155c2a985f50c2a194a282c4d30a0a36c2607c46508c60f6c7244b7588e20f44224445b8a0202ec22d4b6d9a82138c6a44ad983b2) (q (ReplayFast.packedGroup 6 0x2bac1498ae68c3b0a7c14a8b9e8c332bc42f7c295179114165758579052234342d082e115f512de243835585221412066c489090e0a445e28aed05322f645d08579096e19342ee85a117c62f940668d0719f2012c5dd83e104aa3b0c2598bdf06820d542b2858117ae164430987090e06188a066c29117b20a645d085790d2e2dcc016864d0bba2f942ab8bdb096a17bc3cd80c9019a1d2436b86950c3208fc26f88c3001e0d1c5eb861b86e60cea30cc34106aa05fc0b18bd68bdf0a645d08bd9052215e434b84c28bc73a5c2ca44b795da0a645d08bd9052215e434b8b73096e14161ac8ec2896f2f942ac804b17b612d43cd80c9019a20d2244c29101e1027e1f0809e890f0a4420180f107d5100e20182a3053a2f12201cbd1052a2f821f5caed15f20a5c575435783fe353a0c5c05f0215040e63384ff0ca50316103820303423702035cdaf09a1007e0ba84b6801323cc32a800902061f44410874f0e9623c4289801f11d205d426a8f1111da01ac30e86191e661bd437b86f90dc21a942cb872f0d3a13740f281e1096e190427081d103a6030c01883ad0b66105c470843f090e125447288dd16ea3a742cd80c50bc63672062c051033a06da035c01f11d2208408187d102ea13547888db311d9007e78888f111da007c08187d109b23ccc38086cd0a362384276806b06f23fb41d1406b82061f4441084d91e661bdc39786a50dea1b8428988b702e6078426e864111b2219c20a88f30012040c3e888211ace17847078199098e07e46bb810111c9007e46c886700d612ac29681d9003e0764004874d0ea213ec0628d630316004c05f8e7506ae0e4a062c4fb03b2040c0048e551ac61bfc024818d003205941c98f27020207e2035c1030fa223b426c882111e2144c3a7874b018a0ffc20288e5080622dc0b984890dea1bdc37c86e10d4a1cbc36e871d03c213740e881d30c7e190430f861b097a1bfc46e83ad08e20f445ba83ed07d6166c03580250b023672244c1030fa235344104403818a102427e886700121d343a88d650317062c6c18daf01fe07e21fbc3851b850316679882111e2144c08187d111da136479986f70d4a12ac0f288d9039e219c296801f8a0218d4333400980123c444764009818a002441081030fa21e3428584d91a9a1bdc2cb801f0ce223a20f1c3b707e906e60b981b903c21a9c352869d0d8e06d409383a283730494091819b874636340da40c59e220312096ce3d0b2904ae6ab81e082531be434e8f78818b002408187d1104223b428584d91ae61bdc2cb801f11d203144708cf30012040c3e8882111da142c26c8d730dee165c00f88e9018a238428d86f90d3a1b743c684bd11ba01cc6dd40c591da002408187d11042142c26c8d730dee165c00f88e90f1a032c36f86a5018a138420c83ad098605c40f040c583ce2082004c8670f1a040c3e88a7b11d20314094806f00e601c40348123111e0024478862106f222da004c5ef02061f4426a882102ea1d3c3a5847b1c62143c352859703c612dc0e881d30ae20022094c1030fa229ec47484d5104205d42878f111b1223b2062ca7b11d204a447680c5116e18841fb40c5914e29ec062882101ee23a408187d102ea1e3408187d1036a1a7c1bc868f025903163c681030fa201cc46e806900ce04a44768a7b11d2135441081750a1e229c07b874f0e96100c09586890d161a3437085970d3a12dc0dc83ad0ae2131c0cd8489018a23946d281e28807040c3e8807311ba01a4037806709aa20840ba850f0e9e1d2c35186a70dc21a7437781b9096e131c0cd840282571e3408187d100d201cc53d88e909aa20840ba850f114e03dc3a7874b0a0a06e434d86a50b2e04ac25b85710e5514163c681030fa201cc46e806900de019c09488ed14f623a426a882102ea143c45380f70e9e1d2c263819b0a0a1b9437884b708070eb42b8848911ca112c2008403001114163c686cd1fd604ae3c68f85025506e608187d103722082094c1030fa229ec47484d5104205d428788a701ee1e343a7874b1c02141437b87010ae21a943488aa102523d1403980690e5703140e881e4825304a4395806f00e601a40e881d300112a8641081030fa21e3453d88e91c021bdc3528175154129ee45380f71042040c3e8878d14f623b43388d730df21c0434e86911f0a3fa409580cb11c119c623e847b0ce13fa608187d1097a359446e81711ef301cc0da4a7b94f605c44108f7903c21a943638fe89ef31e3453d88210196238425e88dd02e21e3408187d100e606d434e86c91fd1229e4538f118cba23ca73ac4e909f6358c1c780bf1b0532fe28e8500914f040c1038e3911b119c646e84bd11c1040e08188f28bdf198447645d3834207ec55d412d825a0c5444743f78cc223c2081c86702061e347e788d88207044c7c288210cba23b4285810308d2362c29b410390421974476850b11b2040c43381a11b8203dc7e7878d0ba63e14338410390ce3f3c3c681a11b8207643a6875108fa3de446e8103020a0fdc23d88e087ef0f4c2958405090232fc2f78d9109ce12c429980210772024c1fb46719cea14da2e9c867034223647e7865d11da174c47886710e021b347f445d38f1a208406588e10192229c1cc85d30a3e3312338c74d1e663c4465d84d711d223742558d9111ca3de4236878d0ce2) (ReplayFast.packedGroup 6 0x8e633f86c50b2903360a683b480f3033411c829d052e01e41488251174a2fbc5ec827719f10946128840315e6332467c440386b237ec68b857b199509465d0825115cd0ed621580f084a30ed41288b2f08062e741798d2b175d100e13880ee84a303dc12843b582662cbc128c251165e0bc45ce839b84e2180c190425185f22eba066c239053a0a5c03c8251019a2eac5ef835904ee345c57b40ad841a02b4028866882fb12d42b6816302fa16dc1da40cd84a208e414e829700f20a4406683e707c60e6c1ac84031a2e08dc01e8a62880709dc13d8a8687372e845738a810c7e05140a68a8c819b094411c829d052e01e4066839b17422bb468b834106be2f942018b7287370334128823907360a741f582ef05ee0bd45748afb1d622b6a1f5c3591a2d0e6e0668239053a01e41488ae71f7a03be099831e819b08e414e807905220334011802b01de192c1cd8ae7150205146f682f1165d0e6e077864b053a0a5c13c82f10a8503be14e829717422a1c137855905e22ed2066c239052e01e4066858301de09dc03c80cd0b060faa077cba104da2ed2066c25504a215b411c829d052e01e414880cd01de2e8457685590086150c5f28fcd0b262dcc384835f0ce103be066848704aa15b411c829d052219b41358ae91662164c02180af02661c2407786d3073519b603c848707d709c45ce40cd84aa15b411c829d00f20a4417883eb0e121c34369867d0762103c066864b00a201ec089866d04d603c4573466d81e22ba2066c25504720a5c03c8ba1176a033413781131dbe2a1a1f5c25507d5192e3258a8304d62a02325c27304f22e722acc29117422bb459a803d0d19121e12a856d04720a7414b807905220bc424385430b221c2436983b1081e10442ac80cd15da051c5ee455984f22b9c5978039028a374a2a1c29115022a1c5318a75008603d2243c3eb0e0e33bc76643eb8ada164a128c56d04720a5c03c85b305222e9425b8bd90086094412a827904d62a2c5f98bb900560f9c2c182f1166e02bc09980ef081e3f2c7ca42518b6601e45d284b7008608e414b8bd9052208dc5f983eb16ee2fe41a0829104a2100e01a856d0ad619b435785430e1a16321f5c29100860efe1ae823684a30f841f38487151508e65e48559179615b41df8079173e16cc1488359047209ec13b8a8508062f3c34583eb0d121a4211ccbd506b215b41f082371a2e08e4005800f008e00f457585490a9a2dc45428417179e12d42b586d119de1aec34f8bd50d2e09845d9825106c6192a34bc889097a222a344c70916e2010c338456b806a2b522acc079173e012c148857b0ad608fa1dfc079173e0efc13b85588ce31b4c34d4559979e01e45cf82910ab2011c11b835f179115663388a8500f22e7c1488cf917960f9c2d98b710d2e12dc57584171f2e1b446778689001e0d6411c8bd50a9a12d42ac869f868e2f1c19d83631766082e029858304c2082a2acc8c1117e146c2ac4697808608dc2b5c35917910efe03c8b9f0b660a4420183eb00862f24344829100f22e7c2d9840307d6010c5e48bd50ad619c45428255077e1a5c1af857b179e2f2c1f385e30d3700ac1f383b31f2a12cc2078195003234b21dfc29100f22e7c2d9840307d6010c5e48671150a2dc43458bcb1a0e3dbc21a8359077d1a2e03c8b9f17aa15ac34586af0e1a1a4612a826d17662f3c2c183e70b211a2e0138bd50ad62b541f38bce8ce301e45cf85b3052200f43388403178a0fac5e4868b04de2ecc1728b330d1b04bc6f6468b852200f4344c359046d19c603c8b9f052200f42d98d4904f2121c1ac84b6890f0514243407985220a8414d82a5178a2bac03c8a85028a18fe13e831e8387015c0e1809c890f2e4c075439b881e0ec203cc5b3043201e4344802905360a9457582a1178a15bc31f826707ce0e6c338840f090d19c61f38267005215bc2f183b08737044c099814d16662f340288ea11f7d01e62d9861d05361a9c03c86710d1a0d247dc86ab0d760e6c1a7864b9daa2f1a1cdcfb90d561aec1a4829b054a2bac02289bd0b661a2c30e829107420e6c3178ed5178e0e0c32586d880f30a442d9861d0d160a6c1528aeb0d4e01e40d989bd008a0d6c1d0839b03223e6c6b6862f097634ca03cc29b054a2bac022802905422f142b785b305221a7c5b8869b0d8e0894359867d0d2201e2363c61d008a26f4345829106821a341a28bc702d20e841cd81950a3a18bc65c8f6901e51a7e14d82a515d60a845e2856f0d3e0d245ea469f808a00a4148869f04491a9e1338bce8d3f1acc33e869100f21a6e089804501e237b42158b33023a2f32348c051166603d605780f48d131a245d3468f8cfe1b142c844b7896e2bc2346cbd505363012345c9bb05362742344cbfb05362f2a338ce6b16e118fe5e7829b180118767b98bf4890f186424382910c3a18fa326c7090e1a3e6433e807c8c3b0a6c148861d01e22bc230ec0f10c3a2be231fc0f115d5188e01e8a948c33121c14886190c3e188c14e82990c3a2eb2311c6190c3e121c1488b9f054a18745e8461f97920a645d2461d8c923d4a30cc487052209dc18f45058b063f2a25bcbf5053a2f22243c291090e122406686190c3a15e425b8697009600f4282829516e22f2c542812117aa12d4261879a8a0b1224066861d0c321414243461d8c3a)))) (q (q (ReplayFast.packedGroup 6 0x253c26484e7143614f40ff8209143a12741f4885481df0dc40778209929e099c50e40ef88fe0dc412a80ef144615cc110820909ce151419386090cc6183450e853d0736096c0e5854713f200fc2c9454589ce053c0a9853c8a830d6c50a437184420dc4191866501dd0dc607782210a8225ac2a282a506e2182450f4545844228741cd8a230ae6221413e8271129e18444fc4371844203bc2a0896b06e228741528a1f142a043c6ba8497029e04f41d08a1b129e26141a083e917763eaa1b8c0ef044218f434d862512d60dc42a0c4e7029a052429e437181de198c1918220844b12ac5ba40ef944615cc11085b50d12253c01480ef143a0e6c1b882250d6a1b145e5822101de09c44fc8a1d0d12253c5118573005216d41b882250d6619f40298323022601ec1f48bd281df15142da88850c4a25ac344894f0052288c2b982210a82089435986b50cfa1b1450e80ef07362614028870f17960c9a387c113029a2f0403d46898b6a1514110827d110a18944a4896a8c4b0a9450f8649142916d62a2822109ee139c12a85b51dfa193a2dac5450c92287c51184f50956139c50e825b04ce27e44a7835b134616d401c803f12d6286422182a50b7f12d420b88ae8b6b01642df82208b2712b4258821300b2008427c84f5133a027409c80c086b712ac258835b0f3915165118221143a0e6c2c98a1f0a8a28542da825b04ce27e44a78059007e16fe50489ba8b6b15cc2da45458b26287c1108a1d0736288c2b98209143200dc2a3860d0a8a28542dacdab0b7d151e50c83a5143e287427a84ab0992139c50d83f508760f8c208891111560ec448685b50d5e151a2c9c221143a0e6c511857317fa1824333810f0a8a103c3128a190b26286c1f18f248b2708841cd8a230ae61c3c35786b30e1a3ee42c989a307c20f9c344894e8e1f1d2432583b11346253c1f0868984fa054c0e480a48c4b088430484f70aee175c2d086528737160c2c089f9073628822dfcfb90fb2268c4b585b986b601022a2c22104aa0c821d7c1cb137508865118a1104420a7c150896b143e30341d7854186820d2402089a2875f2ff42b98a15044a1aac35886bb1a1e0ebc31e83a1069e0d6c50988f113450ebe25588a314320ebc1a7835b1426268c30984b50c490ebe25588a3143201044d184b50c92232a110ca11181a22141b8822114390dc62558341068a0d2450989a31f120dc40c842218ae6284460682210d6a1b1438c86b11a1e221450a8c050d12192450f821909561c3c2dc85bf144215042a2840f0b2218941f083af14320f1c6f483c51b6a002c4b5854904fe105450d8601114a0dae1b58252981b099450e4c058c7a285450e8265110a0de41d04bfd895600dc0178a19114625aa5fdc5a10be92f860a08ce697a7286c5e7c15513752f2e2c8860d17830fa450d4bbb8cf61ab47a68a2296eb0f841f383e914323d2450d4b3380a2046c03d4af78b0236aa020c0411f5911fe01180290066253c4d1847f13752bce01c84ad096202bc7a8447f895612c40e2818e87170ec41c5847e8dd304743744aeb8a361102374c4110dd12b566458b19053a31b24f9c29f054627ca569c5810052099c1f48e3f15352b4630684a694a7105c5294acf882a295255ec0af1e792aae23e890e88b314a426484590a0117ce2f98d3b159d01f677d807c95430094091807a8dd329b41f286b90dd23eea41acbdd17b62f7c5d08aed08260f8c41a44b9999a12e254fc1d91be90ece1f383b2831702bc09a845503152a560158fb2906b00dc41a4a7b804a3b7200fc4d5003d29b62b68fbe9413053c7d349bd853e3e7a45bc29d116d23ce1598d1e91e30d1c76a48ed80ce29b23e4c1351cc115c609787c88ad715c42b548e9807a3e72288c50b0a2123961658e7691c302fc79348dd8a362b4a46ccce90aa21c82460c6351eb922fe0ee8cec916f167454f48b381ce3d7a458c0991ca10d7e1af80470319229e0e5827e911f018c68c488b807237b2444c7cf02ea206231bc63717f9219e01c80b3028e03aa41ac5751be6088a1dfc047077d20862b78a9a8fa300bc20a811901a912fe28d84be8f331e643e88c2304be30f23e8c25b04ae323a3cccc63189e0994606478d88da1e6200ec215001a007405c8cd88ecb15bc7554763898614823acccc30dfd1d5e3ab8bc105c22eca3abc2e705b62f4a3a6c8eb0e8b196c00447038b9e126430746e58a3a1c0a062c0c51c7115563a285550dca196c3aa45558eae15543b1474789ae3794370874c8e8b1d1432d87468eaf1d5c32d8758874f0e9c685475b8a1636123a8c49901ce30e23a7c20703ed1d3637a8e648e9707fc6ba472b874e1d6c74c87648e0f0e9c50447038c5e1c0a2aacd670cb61552381c52d03b2380a30ec61d17491b9629681ad15551b7627b84f109a11b662e48e488daf15941f3856a8da7045c53146c798a20cea353c03d0145066e0b9819a8d3f336c04e469b8cc21a22338cd8103b2359c31a86708d2f13f421d4691877a130a346c37911091a2e0658507199e0782344c8b30cb622c20c4c1891ac919c655e8dbd1a860e4a336cd191bdd19a62588e2e8c9700ac7ca463f892a110226dc07709b515666268b5305e231b22a1c51b15a1121e0df84d088c7122c6f54403882a33da11cc05107ce08e403d43b588c60432128c0450db1) (q (ReplayFast.packedGroup 6 0xe5416c86d91b3217cc4cd84611bee3bb40fc83770a76080206ac02f04420b8c4d0402f85ba001401782211b7a3aec1ca82e3140100be119802f0a0a035410f82e51301087e148834104ae087c35586bb05ca262c1a789891daa266206ac505052208cc01782dd000a0c0c061853d056e0e542d6853f13b6283c4c18a0b0152045c29286b30d0a19f406a87d1081e105c5028a030a820034147454189560f1c50383e107e60994599894a8a7f161c2fc801306d70dac127453d852216b410a8341095e12b44f38a0105b2161c2af8a45044e15dc1b08a4f0d6628fc1b186af0dae093413a89548a0b08cc01782dd000a141429e8445140114f61a0834f088a283c4ff8ef713b511162c38ab5088a004c79d4505846600bc282837184ae0dc2282c3410a7a0d3c17289811312266414f821f0d561aec478423386b20d4416e800509f213dc1c68ebb0a0a16b410a84af095a161c2af82331cd914f6172898a8a0b262c1728a00844f3d04113857314b900be017802d133d0ebe25584c9075d12762b4856513ed11fe2098ace875f3dd4794803f07f50e6e1378ee286e3097c4f7432785b62802112c2e113e908862c38f6519d101061ac8954804f030c27383ad09ea110c255895f0b7e250a002c00513be010401e8a15004e284427a84af095612c42738a1d04422864112896b14460d6c1ac827b13463c0c25a8a1f0886105c44b88c304be0d1c4fc8a1306c60cea120c03d04f63e92112c00513be28541ac800513be010450a827b1a2d088600289df142a15ec11082c714dd0886255800513be341402083f31e32285427a84e708820b241ac8d78808328540138a11000a277c4a78359044a06cc50e822104d20104164896b143e04841208a1906fa330a120c4171529089600289df142a0d644a7802714222874134804112d6048411082910592287c2b1822514320f9c7cb84170d5e1c5c386853f0b21089600289df09ea12ac25884e71e32341402584410326124c24a89a30ed61e2c0bb879a84432874020800513be28541ac894f099235e450c83f907ce089478b8a230442268a112ca1912d6009c50884f509ce287c22182a31ddd08864a7800513be28541ac8d7914320f9c0138a11095612d418388ac8083009c508894f04d200144ef8a1506b2010c16382251a2e010411f8d7904da268c2b08a23143227e428286d68433103c78c41ff895613241fc83fb08563c620c0c4ab09623dc2013c00513be060400289df1446009c13b8005077e277a013ca1d134600144ef827719f2286425a81ff129e009c25584c909960f9c1fc88ad043206cc0e6822112d6010c4728237143e0d041a8817d1425088625588ad09ea139c0618221121a10f422181550c160c9a110c0cf1059086626481ff07f2253c50c83e709ea12ac2738769137605240aa896b143610f4209890c83ff00144ef81ff1a920d6450a41ff800a277c0c0c2bb14290016002839b134503be13a877e800b288c0ff800501de04dc4dd40ef800a03bc1488033143a15a41a482270d661abc0ff8181043228642b583e3143605444dd421983fe03bc27c84f5095a12c401f821913f2084c02c8e151b590606002822103fd00160778291006628742b48349044e07fc0028a19030227e410c827d0481086650e81ff007e1ad436280ef043212ac50882e5130a0dc41e583e102fd0dc62a7857715e60b4a120c241130a0bfc1728a2115522842120c1ff007e0dc20c0c1ff007e09d402c83af013905fe2b4825b1a5d00160778291006628742b48349044e1acc35786b10d2a1aac67781ff095612d43a4856b0f360f840c0825504fa09d450889f905ca261423f8dcd007225ac065817f000a090223fc1ff04ea09f410c88a71375060620784ab0f3602945c981b30302032c716896a873715040ff4371875e3bd2110c14f137508261f080a483ff0824508894f005228742b4826704421acc35a867d0d8a07fc1b8822500e625ac53d89850b1e15fc2c1847f13f10dc650e894f0052099c11086b50d8a15a41b88a1b07363b14510437183fe253c014826704421ad43628569041228440778123023a25ac4c282c5143e3ea41b8447f84e233a21cdc2091422181450e81ff0226253c014826704421ad43628569064a09c423f41ff929e00a413382210d6a1b14359867d0d0a15a41048a1103fe03bc148839b14361274510853d00f60144029898513f209c4758453d8c0a253c1f0822512d614f420780d5015226140a08e088a7b0f845e784a6893b253c014856904ce2bdc110439b87d201ec0288053130a0dc64fc827119d215fc2c84209929e0dc44a783030736082450e439b929e00a413182210d6619f41818b33130a12744b5812100f6014c4fc839b143912764a78a1d04c600a411086b30cfa2ccc4c286b50d8a15a47628a21031611fe69789f8873703bc148821912d60b4c6b88ea5144108260778219044a0e6c16941ff83fe253c508820906e300a413182210d6a1b1450d8a1d04c60fa42ca41ff929e00a4077837103fe09541388221143a27e435986b500a619f4362820914360fa47d48aa1143e0b144b5439b89560f841f38a1908523ca21b8c0290c12287c2b78a1d04ce088435a86c50c0618345108a1b0b023b2a0ffc1ff064908860778291153615cc51141ff83fe082629d89ba83ff) (ReplayFast.packedGroup 6 0x165c00f83ad0e5e1a940ba81ad09ba1d6c0f08641039e030c2d98c6703f204fc21f42358caa06b47b581130a560dbc0ec86351b8232f46b38671032204c4080813d01fe04dc07d813f0aaa23041988021004608d41d7845b0bea33842d082d3009610fa22dc58509a10ebe290845a846b26944a189a906c626c44d589a10aca09a41f48718809b05d426a86550a1e12cc2078521009a240c6a686f70d4a165c00f89070972104c0f0404d881e19540d68f6b0a560dbc0ec86351b8232f46b3867103221da409880ff026e03ec09f845b0962258c29f80211c520ebc11a804c915719543e2800909aa0dbc43f8b6d10bd12e626e81e1082e12e2443cd4d0dea1b847158887118d116622c84d0914f05cc34548a589f613f41c647d180aa3a022adc55b00411e160fd8d4e8e9b1e141ba874c8f971d4466188b28f0b1f443e589010cb623fa196c32d0c6a1e12443cd4d0dee1a9437a86e10a1605cc70788a703c91f2e3e5874d0a5e221c43c8d4f1b02081c08088a51b0203dc1b789371ace178449a88c91a9a1bdc35286f50dc205cc38e8523114f1384263844f124d22966c080f706de196c6a686f50dee1c0437086a50d9a233449c89291c1e1c741d184c7112f1384175844e90f321e432d8876910f1954442c65f126d039606f80e4904b133c6e047d988560b623e8c8470cb6210a3e5c7e70cb61f923ddc7bb123d1ef604b88868f77196c48e47b180e2066a3ceccad18660a94592479b8a2e35fa22cc0610992140422c8fd48f17356c54c476b89b236223b4c5550a52380a3acc34919051cc6005801301e51c6602985831c691c3e63d82ed16991bce31783908dcf05ac0d846d789d213b406046bf852a31da22fc3a90756117c2aa432f865e348235ec62f0d251aee059828c8d632f9c11d401b80363b6a357ca2b142e0a544b846ab95aa1aac3578295164d1abe63c86ab85460a5c589469b85ca311a34ac4ab197d1a3625e87bc8bd310142f4468982f205cc3f346758032003c075466380760632319c03d046d18c6181812702362b82314cb7105de2dba313ca8505de2a0a312c7251dc5184628f8f7c8be70f2426145bf8c6a0e4a0eec28b1bfe2b040ee85008b6b2b0445f828a8b2715b401883b08ae702e4085456b8ad6047c0938a748ad72a1c08e8b348a8f2f74546812115e915162bc82bf0c4610a41fd8d048a8315a41338a9a8a7f26b420a89a88a7b002c68d45258a923be2282c1331c8112b628d8d94893b142c7da81e088ff395c0c844459bda002c72043df8016372a1b8c5cf01ce11021a0c375001107360e68aa6862300346df412b80e604aa11cc0f91d39089e00780a082ef196c31a8177117507361138c5c8107020c0e641778c5218d41ce863109d61d14188817704723c541b9875914a108e60bb84eb1ac505de27f87450622319c1b582390c5218d41ce862703220d0432e8b770e6205e40bb87b0868320943e0817316ed0c463a2837306210cae2c283de86230dac3148635073a18cc19583110dce0064007834119821974103828f027a04c47d78f8b1c3e2042188c36b0e8a0d0427b81ad06210cae195837106d60d021b8c65d09fe1d140d681f906d618a431a839d0c6218cc27b82071d1604f41888f1517120b745c643118a560c42195c36b0e8a18a431a839d0c6218cc27f84f70a5605cc1b881ad03f219741038e8b027a04c41958faf1f16387c3e543718c6a1eea1b5c3750e890d661ac801504a50d660c6800b04a50d3e28984eb0d4a34221a0c65d04010cae007833d06233f0c1b442398c6a18a432d890684670984644422784ce302a017c4b11fb100b623f8a5314ad009e013802f05ba001411980b905d60b8c1478a0d0aa2017c1b54027844e009c01683950d1908ce17482eb1329089e01782eb1499086620b8a3e81ab072c052402d853e00b416e800513e60a4401789f51f220352016c02f05ba00141ac802d04520864119822714990866016822906b2009c01782dd000a293410c82279f220bb44c5402d86b2009c01782dd000a00b444282b3043312ac5248a4d148a166c2c085630b1e1c2437982270b76086451f402d89920a441198cf9134e29142bc8445147e00b411d858b007a23644aa898b024208e2119c2a3149108864d68a5f096a2952013c02706e2009c12f8220808339e40204027804e08cc1ac8a008467009c4ed8265140d089e2cd84170b7503561768980804f08cc01380d504aa00bc16e80050682087c1138291053e27cc18888d913ea27bc4c0834f13ca27dc24e81630c260cac35e86bf0dd619d468189eb0aee12ac01f83cb1eea0f841f9840f1f7627b2113c02704660354016802f068212b4132834f1476089c7798a5c895b0bac4fa4233804e279c1328a44843f087c132826312b5087e4a3826913dd009e10f839b05ba001410f844504aa08cc4aa895f12c20abc1518cf9004e2562222c215095e12b42d385790abd087e10f823384d208861ac8a44843f010412a82dd000a152401e823b095a12c410a8059004202e4157898b04aa0b740028549007a08ec157802f05da293206ac02f05ba001410a84ad096226bc06a89ab04d2250c01e8059004202e4176897a81ab267c13289aa805f0b740028233005e03544bd82150606030c27c84f5095e12b426484cb05ca26842c384450a7e))) (q (q (ReplayFast.packedGroup 6 0x199432e89090cca0d5c004408d8cba199449b406f811a007c0bc806f0c7a1cac0cd8885095614743358e990092073c0c181d1034207ec6aa852d03b218bc06381a30a02156c20641cf839e236c3eb8d4d0e021b341d1830b06e6224a0e7c66b0a3a12ac29680bf1cae39540b28185048502fe31781d9072e253405f419b8cbe24f20c2c36906e63f0a05fc52d0a3a0764255862f0a0219ac74c8049072e37840c28df10e26008405f83530de501be0bc808d003e073c0cd806f03a2066c48088db120a23e41b987d7095606b4296872709a20f3c1b48e5509da07e407b810107a101be0bc801f011a073c037819b83ca07cc7e7819b09561444296834d035a353c6c084d101ee040409e8137079e0dcc39383ad07a21f8c2368da70dc614da1e8cd4d0dea1c0437086cd1b4e361c44d43ad918a1f7c44c817309b23a546c4807712250d360cd824391c61f4c6a686f50e021b8436688b91c1e0e8c0cc84c705d637046ee810111cd066e7e7819a8103060c040419b91a212ac29687e911de06b46a78d81027a04dc1b9889f0e4e0c2c74a819b00ee245a11cc04b07f907ce49c8933119a07cc3c288ea83e71f9c3448d4d0a461bd437b870111d6131c37086a50d9a360438e83a301ee040427082eb089e24a20f2c36f06f607943e98d4d0e021b341bc8d87112107961b788ee839f199c0bcc6550cb602340bc81cf03a605dc00483750ca6178448188f70faa14b425581ad09a20f3c6a686f50dc237744838d4d0dee1a940d688bb11f61c740808dde83af13b472b41d386de00220e7c179001218d40ec8fdb1ace3f3c255852d035a353c6c0867108b6134407d8101027a04c42fa8ce11a2a23042d08fe505a60cc4694835f0d2106de230855482f3023400f88ff0f763f3c6b385e102f224c40048d8101ee040444387e482f30cb4004408d8e96007c046865f0cb601340bc81cf03a2013424c89050a16074c25e81b683a71bdc6b2817106220e7428d88dd0d4a1cbc0f084dd0186242c6858f830c820f0411f82871ce222a20e7c06f02f33f3c0ec851b095612642968189039e06b46a78d8102f204dc693866d1caa0da20e7c3a7039e34f447787530a8606760ce87d302e622e20e7c3a702e200442a188ef097a067628587d311be239c6a683d108e21bd437b87010dc21a9436681e507461384175844883130e9c0ec836f1a1612f41d688ef0a161d4c2a183790fa6237c473889100ee0fb2046c01f033a06840fd81890c7a1954026872b0cd602340c181cf03a30dd446d41cf834207ec6aa81d903461d7c010418983f60df40d08fcf06ea073c0c488dd0a3602341ce823d116a35746b141cf9f9e1d3447e419d803e06740e786551211073e28f852d0caa0764317804d09563a6456c8421198a37841cc8e551bfe0e4a0dbc50b1a9a14d426b87da833b199c0ce83a7036e146c0e781d51cad073e0ce83a7036e05dc28d84ab0a5a35fc2808407001206b4329845b0be906de2558d65097a06dc0eb8009095614b40d68f6b111a360c1218726836f002429681ad111a07e4080866c833b007c03441798202209411a40698e9a24c2026c74d1265007e034865f003e01a402688830cca21f40e7886906de218200fc0690cbe007a0bac2a515e1007e0348665003d03c627384f50885007e00f8375009a03c447788f5039e22e2078c37b003f01a433280690cbe013400f80f1120a242c0e788bc81e3013400f806f86de236a00fc04d00de05e400f87ef127e23d446b8d811a9e03dc1038101125e143c7078cbb098e1bd437b87010dc21a9436681e5112e0e8a00fc01f0f9e073c3f4401f82f2143c26a8b6d11a222e47998d811a9e1bdc10386a50b2e1cbc098813f09ba078400f8641075a16cc20b843f118901be034804d06de143c47a88ef0fa6134c79981750dea1bdc37086a50b2e1cbc26e81e503c2007c32084e10186105c1d685b311c63d1c21f878f090a124c473823911bd01a6034866100dd032620f80f0818f04042e9406f809a01a4440834100de23543f6893d121232ec70781d90dea1bdc3808199098e07cc0fc86e10d4a1b3410380f702021d6c1d18897125901be4408009098a2422034c8af00d222ac02681fd110101a6456804d001201a43f5836f06e6234c26a87a1114212cc3d840698a1e1fb43d187610eba05d426a836f11aa18842868d410de21bbc37684e30d861aa4034873300e201bc1a681e10d66190c064882080d319dc35481e503c2074c0e880c70cde067403481b682f305e444448ad915a22be0268908915b22ac0048357009a2202455c04d0ccd17162e885c4911b06b41a98368865b06b41968d8090b7053c09c8e388f9b330419d476996a635a4636453f83b20e4a026c65b009914865da8bdf04c22a1a259c31511422db4446404d868201320e7c1790e3d013632e81cf0f8a073c02682070012353c3ea41cf809a12cc0ba84d50a1e1954004887b1a9a1bdc43f877b0d4a2db40f281e110be21ac0e780c91d1a216a259c175040e143c259800918ce073c0f286a50dee353448144b9821617d402f855706d20dbc19e44b3840e0ebe6a78008809b1974455804d001108d60808f56809b01343ea804d09660dbc11a81790f99013632a84b302ea013411a88f709720ebc48344b989aa24ec5b6836f119d0ebe2878d4d0dee) (ReplayFast.packedGroup 6 0x1a163428ca88d17160c2b4858f1c7a3a8a0e6c68b03991a665b08adf054a2d0a348c24b049a004c75f468b8d16096c1308a988d1f2d0c14d8b4c8d1b15a41338dab03cd1a2e6198ac704b23172344cca918620a94591468598ea0a6c618437186e22c6233bc11d16a519be009800d0145179e68384ad1a090c2e187830b0edd16c62d885e68cdb0c2c18787888c9b0a44560406b8a5a01aa321c54906f237ea320cdaf03f118ee31d8b4d05b62d1a31dc2df0d3516c60938121164514d629a8ac5023e29e206dc5b1166d035e01e877e8007035c00180da8c5b009403d45f3804e25ba2f3ca6b024a16622e9c5d314d6045c53c45d38236048456f45b384be2a9a25aca4f147e12d44d345b182362a2a2c9c70f05c20b7c5b1455b854232b22aac555153209a4619455584ca098c56340378aea00dc1d88e9702fd150e0e58bf48a83344c3908f3d03b2347229fc3e1079112fe1f384be8a6b049c08d8b5c8a47044c0834515861e1dd2289c14b17e9144601c81450385143e15385ad0d61138e2d684e080ff0154282848100fd13861558e0689bb051401c8ce2889f158c1a6844f0e2e000c34280d689af0ac435b40d3804a02a47d58f1f01a513560e5820681a300a406881e6898f017c2b944c58bfe376225fc02b0ace2ccc25cce331d89116622c84b388f62aaa24ec78d0f2d11ae3478faa88c315e415f862288bf00c409284130daa036a22cc7950f2d113e06d8cfb1dcd112e2bb8dd480e71dbc3d380731001112622a8ce0883f00e477a4419907620c42358840881b34e428043ff8b6234721f6c5af0c750f661488cc50c9e3e8c60a43d180f22fd21d9c29f174905d65fa817517490c8e1488322830f35e437f40bf830e02fa1d6c31b01ce3d0a1d3ca9d15ae0d1419c42858c720a120f1c4ab03c50dc655b811516a505f601a817c85270a441498295174a37f4578416f89563c340b784d086af0c3c1858786850b0a141c7434f88be303a061c0df01850d362b18ee6862b00ac37442438ace0eca0fec2611f5107ce31a853e83cf00a42a041e5882e164a0f0c12f111507460158a6c839f15a44de41a38bce17942f585550abd0676019864c83370c6c381418580ce3f820c1ce131fa6046c369412b9a520fea05fc493017e3f7a034cda100d1030e24c8cfc817f102469e83b70926060c7bd408388020792034c1a103f63554041401f9aca17ca008c01f0cca007c008865d1101007e00f865f00d101be5eb8be5068a2e82034c011003e1954440401f8022007c05f80c300de0dbc095819b00d20dd42858373039e06740c287bf0f6e0c541d186cb0dfa1c6c34641858a1606120cec8530f720c546c58d4c8257196c3be406983360dbc1ba806880df030c00880bf003e0674037866710ee1dec1ba852b10be1f14453812b10e506761b780c38022067400440bf8022030c0e881a306ea02fa0e9c49906e102fe32d820103a6066c28587c710c2220c42c84d902e63ccc6c486f70e02019c03b86a50d9a21c40f083a3093e02fa0f2c46b1b6d074e32d837310d107461b781a2837312ac66a41a38022030c0cec65b10d1066e32d887c81870d040614187830e12fa061c66703a6004443d887f10d6142c100885f0f8a05cc70784d91a9a362426386f50dee1c0403386e10d4a1b346b3871d03c20e8c27080c306063d9c78d88748257146c6b280cb9cae39540b280c6817f030c7ac406f802221ea034c20110ca0644285885d0f8213646a681730e02362436683730746215c1348b7c802300443308011003e01bc332865d00d22422046c923198101a60fe865d00d219943f64069811a01a402686650cba250432e852d017e23540b9812b124a002406581ad1b0207846728e6701ee1a8c1e7892d0dc23c8a095c9251232032c09540bf8cba145438384bd017e12ac46e851303b214b4004875f123223540d68d8100e606e40cd80f7036a18b4496869909c21b846db40bf82e62352034c66503a5013632e86650f450046008804d00d207440378011009a01a405f879111b60dbc28587d7117a061626c8d4d037205cc380849d1b121b347f540bf80220134482806980de196c1a0865b001212ac29681ad09a2196c103810303ee38dc69f845b08ba12e2026c01f009a007c3a6801f0cb624c2008c06f003e01a40c28011034218bc28e865f034612ac0ec852d08b1004674c866b009214b4255862f03b2147405f86e5040e00441888daf08b22aea0c4c06108ba15ca0c2c01f00de01a40c28189039e06740f281e6833b06240f282071a9e073c3c7418983ca062406280f703ce06840ec852d06ea12ac3aa88f50ea6238c46e851b0336239c26884750339079e1ba878e83c71c940d741a39b0200220c4c1e503b214b41038d4f0eaa23d43c787d30ea6238c6a6851b0dea1bdc37081a30cce150c0c488e701ee11d42258db7079e078c46f418583ca061447741af8956237428d8639035d079632d8185001106761e781e483130e9c32d81d91576133c3a981890a8606740f1c49303c5079628585370dea1bdc37081a30895073e06585070d161bdc0b886a50dbe079c2708dd70831068e25584e107fe0d3c280419b9afe0f6431c406980d2196c47581859a9e05e61ba8206818f12ac0c240bf8dca0e5c0ec84ab0a5a18bc05f851d1d321084662406f80de)) (q (ReplayFast.packedGroup 6 0x14e2144c2910511205e1488cde85930b2432b42cb8596195a15fc2bf0cad08ae1158656846308c432b423f852208fa161c2c30cad0aee15d8656859b0b3432b42c7858e195a1ccc3990cad0ac61588656856b0ad432b42bd857a195a160c2c10cad0b16162865681d303a432b42b7856e195a159c2b30cad0abe1578656854f0a9c32b42ad855a195a155c2ab0cad0aa6154865681c3038432b42298452195a11dc291047508de1488236863f0a4418f432185220c82143c291050d170e2e1865686370c6c32b43198632195a2e7c5cf0cad043e148810e8bbb0a442ee40f3852203ca146c29105190b6616c865685a70b4c32b45d18ba2195a116c22d0cad17262e48656859f0b3c32b45d78522175a1d0c29107410c5e18b865681bb037432b40e381c6195a141c2830cad18463088656902b06b46cb48138022210a073c0e70cad20466488b8f0692308a407cfd100410f661ec80b305a11dbe008876e901332a461882a1190d19c61ef8e84850b19c414240698ce201a23c9c6710f251ffe3388e628f9b19c43e647c58ce21f123d0c6710f411ace33886b280d719c403546418ce219020f1c67103c502fe33880be8b8b19c42e241af8ce206ba072c67101c91b6633886d88ffb19c472147f78ce236ba299c6710a651fce3388d7a8fdf19c470a41a98ce206a23f6c6711d251fae3388d228fd319c46a245ed8ce217b2315c6710c551e163388d828eeb19c46b746398ce218e2396c6710e591d2e3388cdc8abf19c42af40218ce200823a0c6710ee9156e619855b19111cf633887848e773b3c30747378eca192433344518ca611446284717956a0b5a24ec67109a201ac0f78cd2881b00bc206447b857a33e212cc02904b21c5a237c47b0e9611bc23a892088f724ac24e847b123517362e68656842f00443a080110e6e1cec39e8215042e07cc1ce473b9ec2004439d473d8cbe1cf23f3c37306491f9630582d68fc708541088f091c3e195a168c2d1182a195a3f0c5491cb91f7e00888168e8713ac71d46ab8ce20854705412982523a42338c67100221d0a338c65b0ce10b5635582d50cad1cfe60f8c29068e2e0a39cc1a109a119c6008873e85730ae46cd429380f22fd45e4829317b10b5e16b8e7f0caf00443f9880f0e72204440a86710cae204a3eec011106d1e7e00888328e7b004439e455d80ca1d32254cd4f067906160c284a90aba2a72259c0b91bfe337c280435f82d20d7a22cc4b308b21e7a07cc0f90fed1f6e00888188f5300443d444b38966245423c892087ff0ffc147438d81163b62142c6391a4600841c6833505091f6616d8b308faf3ccc26c87b28eeb18d4691838e84c71dd41318a8104d22eaa3b5c16b0675142e285876a8fab10a43ec47d3808608f23e7c24d0496154c00a833a8f9b024404381a900420cc41b442638eea09941318a8e8f8f18047598ea91d9d1f167b08eae8eaf10ec4a2843c8e230a8c6434227802a089a197c32d065d1b1e3ab8d60850316743888280811b02343634397872e1f723e0c137040d1a2e12d868a81a70454069417d868e05f20dbc1b71c9512fe13484be883f158c762412f825e107a288c27d0a211efe1968fc08f5f0cb46fb4361865a0d821d0c32d07410e76196839c889710dc2254719865a3f1a2a2c2610e31010602084de89a7151478c439788da1f821cac4d309b21eba196c395065a00441cb8828872b1954196c395065a1eaa1cac765065a0e543dc47a780221ffa1cac37b065a1efc0088395102a1ed418387a68f7f004419688288f73004442547b180221fe23d5c01110a11e9e26c8d8b1e650cb632d832d073f00443fd432d8f4e0e7c19687448f4f0e54008865b104d1e8e32d87948f430854705872c80e301c403980750f551e5e6c087cc80e306cc03880728f2b0044426479180221ff23c6c9a5144a0d1c519478980221974427476d80221db23b8c0110ee11e16072843e8eff2ec45f6834917451df627c8ab28eeb2a1c5ef826717411da6008884e8ecb19740088665109d0ce654e8a7f06860ce23b0c01110511d7e19a83928ebb2a1c5ed83e717bd1d6e08f812514c11d560918adc8e571cac571812316c91d4e1f48eff03cd113e20a844e8e57047408a8b2a8d371a6c395474d86ce13423a5c49d0f3d1ac62d382b30af21ac2399cb4d05322d0a121c02b04851cbe0978e448e57329c56283e7193d0eae01e823c8753069c6dc41b787520eac0db46778b4e19dc382472393ce28a414f896e8cef18bc0ee45f38be628a22d8c5b1156e2c640918c868b27164c3b445558aaa308455b8267191114d629a8677156d1c862c38fa08e3b15242a58f0b049d1c6e1008bf481af00f402c80d719fe02822e9c42b19450a2e148828a86e3174c1b847178eca014c77f41fd8ac607f42ce8dc48e2702cc1588e0c8cef19dc64340db81b62f622f1c3e70bc6192a387c2bd1bf51c1e1f084a68de704f45fa46f180221dd231dc05719a1156631d85588ddf050c5fa40eb852203aa34bc4ed0d2d1bb6029862c8dd32a2c578812317e11b9627587228dc700443d946df802220e236ac4ed1bcd1b4e00888088d87004442446b380d62ae2354c2f118f11a962bd804b047a0c6411f46a3880a3aa214dcc37053631ea282c05f0a091a6e34d8ca107d22b0a34dc3e307ca2b1a052c1450149) (ReplayFast.packedGroup 6 0x4a615b82c9059a0b0c196876504c61a5c0c883df0d4608043248737073a14ac0bb8d670b4204a41b2816503ae0e4a094c37309563f0c0b8876519ca116c2fa8e6708a61174742815f03061b3c09487868d47098c1968697032212ac3b2852d035a192439b839d1ace353c6c085a108b6378c103469786ea098a337c21f0e49098e16482c30cde07240e38649073a1ca41be82630d0f00443f8466f8c920cb40c884ab06fe0f7c15b82c90586085c1ce866f0e6e14ac0f98e1d1c9a09fc01d87eb0b7d19be0c88f051caa146c77241298f6e1de409488548cd31a8c12940d980621d2436d868700220362229c52908a51076216841c82db0cb41c1816d066d19363b2864c8caf0d245bd464d838e0802321c79902761b3a2eec5dd188230b41a38b868bcb17941a28b1f19321a2c62a45e5965a32d43458c648bbb177464d83431735178e5d48be9068a2ffa2eec34506922e522d5c4f71f120e4a2d4c77b08fa21ba18acbaf174e2cbc54083151751164e4d9899b0686270a28bc9b309fb266c1a489d6887b197c32a876888731d9410044258022208a203cd110aee17721e7c3cf0caa0e821e7c3a10cbe1da21d6c0110f690cbe43a844283ab0cb43ef832d035f196c3ed41a7879e369a0d1c63115c2045458e40e58af2224206fc3dd19c902163b4800f842214b424c800f01ca0c6c2e7875101ce07540ad81a301be021404c87f70bce341432b832b19c9068e007849901ca0c6c073815b075a07ec3a881d5042214b40d1866f1a0a028c3fb805b19c9068e07285cf01ce0c6c3a88cc3065a0b540d18283113d068e007849901ca0c6c073815b010e0754108889a81cb197c24c80e5063a20840d181a71b62239434b41a781ca0c7441086091e8d068e072831d1042126410881ab034e182439e40e58022068a06fc4990422004c00c80df01861cf40ad851b01c9068e24c8211001e0e840d1865b0a5a103c1978587080e07646c08d9f1dda0e6c351806504aa17ec2ab81af07f634141838c89156e178c64244078cb620a2197c00f0742068c2ac86b70bfa3d1c0fcc87506f220820d1c499001e07540d181f9001e12643078439084a10dc3ab83a10b2507e613d815a83ab010c01e815a834708bc30740e581323412007c0fb001e13ac276851f01ca173c0de83a1071e22843b040e5801e146c072851f0742068c098813d1e8e0b54682884d1eed068e072800f0a3612640d184351042341418e8f3e83471264007851f01ca0e8421f81330c1e21341e840e5801e146c28f851709da13ac07d80ff04220c6c3a880e7009615ec682802101ca08a47bb885703f606446d081a300222144008884700221ed4008884b0fb63d8c38f41a38422068c2f281f9066a3a2c16a40e581f603fc10887510096008444c8cc2801f0754072800f045e10f418d81d30ea2039c27d840719860cb416a832f1d1510f60ea80e5001e08bc24c8211104210fc09887e8845f15e411d85ce81cb03ec07f849904220084072804b087e182424c81d5042203fc07280fb0042012c01e8751087e06f426f832d0c9a13f40b0865b087907e61ce82af0ebd07560fc831d020203ec24c860f0cb6075411785fb0a9216142d484f50b5621d4439843e8b570844115806a8b5312640e98875087508be07d80ff0b5616a433441d5820203ec07f82110a5a0cb4114822f109a008416a84b103aa335c32185fa887b04c421e84fb071e1d82450c5fd0ca507e607f81f901f6173c2e0828b0932172c453866909fa2282453c1f901f6173c2e0828b0b9613b4450c3a1071e227e32d87608cd314b4334864d8422008407288a083f3126418e85cf0af20844453823f03f20264712843702b603ec44d41f98b9e15e424c88a7047e0ddc27d831d042214b40fc84cf0fee037c07d815b19a623a432685fd0b1519362e7857909fe13ec27585c1042214cc32641f98b9e15e424c88a709fe227c07d81f8914f13ec27580431143012c21e489f842208fc44dc02111330d741a88da0912f159c1f3854491273d6c2ee46bb82ba3c040ad451580221452148c2910d751c5e14887168d7b0a4435e489185223492381c2911cdd12ce14884b28caf1c0c32b41878522061a446cf8d0cad0a1614286569117389c32b47938f26195a0e9c1d30cad1f563ea86568f8b1f1432b48898522374a443c2911ea91c8614887208e3b0a4438e4677852219da442c2911e0d220e14889d48d230a44348454185221502064c291019122061488f6c90ff0a446e344c585221312321c2910c850eb61d686568b8b171432b41bd852206f2319c2910c65006e148801a8f971f2c32b473185221cc2292c2910a4921f61488e0c83bb0a440ee41e18522078233ac2910ce916d614885b480830a4402044458522111243dc29111b10efe14883be90cf0a44433419b8336195a36cc6d90cad21de1488f908ea31d4432b40f5852203d2311c2910c45033614880cc84a30a441284875852235e2439c2911bf521c61488e2290d70a44747486985223e8a349c2910d2521961488dfe90c322cc32b485f8522385a42ecf830cad215e79a865690a70a44761470585221c12427c2911d691fbe3f78656909b0a446de484985222ad241bc2911bd920ce1488d4889bf0a4426f48258522344a35bc2910d6d20861488cf890330a4467845398522))))) (q (q (q (ReplayFast.packedGroup 6 0x15e4307420f8172217c41241f5815e017c01041cf839e18c42cc41cf8c621d6a0bcc27b0c6505ce43b815a82532dc45be8b7f15ca158c05588b705022de42078d1a81df075437181730ff501a60ea876500221fe43d28d5310f1001e034801101de001c09485cd05920b0c10b8765073a3cbc0bc88230666360436c824504fe04dc26a41bf8eca212a0bcc1290b9a001c1ce832d1e5e1d941c180ef05920b0c6a78729197a07d471b819900ba0cec2a9825304fe019c42588510f5213643508f8681df001c09482c905860cb419a8f2f00d203bc3e781790e5204b20bcc0110eca04b47e7880d09aa1b3a096c32d06fd03be0948007066a3cbc034801105920b0c6a78d8101de04dc40683630d9d03be3b2817880d304a419a8f2f0f4d00c61f180310ace06fa003c2b7000e01a427884f307263b02003c007025a03bc09482b70592085c25780050db2161c11241bf88260e2a034c007025a03bc03481290b92173c15b82c9059a0cb430385fd09523f0c12a837d06e6091c129857f0b120fec0088d59037e083c0e78c1905c230fa107cb0b16122c1c5818aff0aca184c2cf83a5041e19ca0e7c343182e0b8461d4007825a03bc09482b705920b3416189e113c62c046098c1f041a181c2fe8c23184a309c2c0859f1852159430984a91f862a5c12a83e9024619cc2c780070e1a19f431641bf98360b84621412d825217f407782b705920b0c09681bf18220b6c60e41bf85ce0b84603412d982630241798c2681df0b2420c82c301de06fc13f876504460d6c36783570ad204a42e782cd03aa181c2fe85e5025a073c2c785950bbe160c1f48aac839f0adc16687090d5a079c53882e114c904b60e7845f025906fe1b284fb037e0dd412541bf80d20d940e381bf01de088c09482cd0586085c02f80650306157c12486dd0c2e1b622afc1290cb61e3a27dc37d06cb03bc20c806902520b3419681d506ca091c12a856906e6094c2bf868d0b1e1c243568ea309f5091e10b806500c614c412386d90c2e13c4672436580d20cb41ef80ef08320adc1618ecf049e15fc3468aae81df088c034803b039203bc03481c90076088c20c82b7059a07541ad855f068a0d942c985a905b62c422d4c58304ca15a40e782e50d6a1b142c883e105ce37345ac459398ae0b84622455f88320d6c034822302520adc16685fd0abe31241708c688abf09940e4803b0ad2157c75182db162d157e2c186b50d8a0b942c883e11b9a0b9c5b5435b856e0b0c0ea836506b60d146378c9505e6314a1adcc4b19020bcc6354223883201a416482c303aa157c111826704b6164c1ad85a90952314c1a28c4a8b5328d41a28a268b270954367895312a23f0a1b2c5fd0251088e2af806905920b0c0ea82230b2604a42e682b7073a07cc008880c8447157c20c856900d204a42e485cf0b9a0adc16682c3042e0e741b2857f0d1a163c38482230d5a3a8c53345938c9a01ba2afc129083209942fe85cd073a15a403485c90b9e0adc16682c3065a085c1b2857f0d1a163c38486ad1536008c0088fad155e088c0e487f106fe19c42968814844709d404c8d59044513ee539834514d112a613a8fc288ef2f1c1a28bd488bf049423b878081a3004406842238ad21c2435682231d46117c58782db1629117e1118ea3163510660ea8419068a0b0c64982b718fa04a417085fd196d106609482b7058631fc63882e10bfa32721a1c3e30ace117a19ac1290b9a0e720e0c11f0232299a0d1c11d034506c657081270ea901a60ea82c3059206c41a1837d00d200441854069842e04a41a1865b03aa0b241be82c3036201a419a836510b2075c0e581c10d9e28bc3374343865a085c09485cd073a0d941a181d90cb614b40ea82c90b92173c2e182b70eca075c1038607002217741c984eb09ee13ec3f98419102a0f54458837e86cb172436c86390c2d0d0e16481d50eca08040eb43358cb621b20d8c73f03622e2c1a28b9083630d0c3ac4129865a1d940d8852d066a04a43248737073a1ca47e783751ace03147c4808d08ba3f2219ac1b1056e19241ce81f30e6d04a60d8852d02520adc16482cd05860cb410b81d50eca192439b839d02ee359c0ec83650952154c2578ee518a20ccc19a841d1b2619a41bf881104fe1ff410382dd179912a629681d5065a1d942548797040e07bc09f810110222fec2c284d105ba00121b2c649073a06c439b8d6705920b0c196876506ca12a41038797026e04045fd858704fe1b3c369436588d206c4324839d03b21cdc19681770a5a0adc16482cd0586085c3b28553095e3b946288333066a10846c9866906fe09fc12a87fd040e0d92254c32d1c6e12a419d451786c61f3a0d8c3410361098e3b285a90f6106c6131832d0e6e05dc2958649073a04a416481d50eca08040eb83831f12145c267816b067606c47728c5100ba10746a341d78efe075a28bc32d04c60dfc12a876504021cdc0bb852b05920b341618f890ca613442d085850bea3644229845d08ae0f6c35d846704fe373c1b2c5151069098e39b852b0c920e7409482c903aa1d941ba83730402098c1b283830a2e19241ce87371ace168431b832d02ee14ac09482170eca134422d85c50bea157c22b85770ec614021b2c1d506d2164c7e142638eca08040ea836506ce075c5d880111d061fc20ebc9f11701) (q (ReplayFast.packedGroup 6 0xe747e781ff06ea10f40d083a1000e085c3b280770cce06546be86cb0dfa141c748883b017e20c203bc52d087a0e74196876502ee196c062865319ca062422e807683ff0df41ba843d073a3f3c1858967103907d604a8632836327641a289c4834709f418f405380a619e4105419580221dda0c9c15b03461db20becd150e9d05ee188828a82f3038c0d8416397de2fdc5458bf317b212fc59b413b95322afc1a28acc80fb00a403e8eaa811b084410a82d080ef02340f940739e62183a038c03d047100d603880350ee2004403b807281eb18bc43440d98c1a182434440cf84c22e72060c29b196102b61038174814b1e2c133825b154d01e6089887080db02cc07940418b5a1684168403580221d9a016c26b0649008e016897312ee10444ba4005804609dc1f582bd0086239407a8a4900460af413b80430476152c1f5870306a201041488005077e12ac0138d05096a293c51b89a7148a262c0b18a3f02fa00d40d980a512a900d61d28035048602b4368404189f213dc2708390804709dc011804100da075415d87191102030403c81d5095e12c427e87bf06760d8c00282ef12d1030625580271a0a12bc2588a5506aa257c1108a5906760d8c1f38a0b04c2225203cc06d04ee008c15d8237001a325c2a5829d05160012036c023095612c47b88277004601e4020c4df057d008e13b832d06ba0d4403c82bf0d62001400885790476008c25580271a0a083451f84b512de28dc4d38041074a20b440380ab02c601b403b817a80f3139c25580271a0a13d422180ce804f009c13b8078804f009c0c980c10276208413d81ff01b104ee060832d004e012c2558f1909ea12c4273813b111a28a4158800505be262c0fa83268277009c060832d045212ac78c817901ce04ea0bcc0c103260362060c193004e05e42558f1909ea139c43a8cc304f603040ff888d032a204c3ef862112f2258409086f0832b12bc25889a5146628a40ea83470c3628920c9c027009612ac258835d032901e6013882109563c6427a84c909ce134c23d807882f3009c0bc832d198609b40bc832d004e330c1be819302f2009c1968875055e0014163800709ea12ac78c84e70c7e1d9410382db136d064e25884ab02f20cb4013804b10ea064c0ca84af07320cf415d878d03a9064e01384ab1e3205e41968875058e13d427380070c7e223415d8cc303aa012c258837306fa3e240c98f4b0f1905e601384ab1e3213240bc887510420ddc13d80c107f6271c248820682f3009c2558f19042213dc27a84b109ce18440bc83f304f60864120888d03a62bcc3898793000a016412483328483009c2558f1909ee18443ca421989563c6427a84c909ce134c15e844082f3009c2558f1909ea139c0ff888d0f2904ee3368a288183132424a8f1c80f318fc4468324804f03041ae813b004e01e426482bd07f20514244413b818204ec1968a288277009c09d800501820cb410884c905be262c57983f8827701e4552402789920fe4060802708c2036619685f2819f29242558179096a1eea013c0c100f20cb40678229095603643dd817912ee009c016813b146105e610c896e81b30364060413b82a6339a06cc32d0969033e27b84e70c9e033c25a84ab0f7621142db8a48819f12ac25a87bb019e25ba060c51502f208441658515007a13241fa8241055e030400280070eca06042a081cb000e0362060c4f909ea12c4043813b018200822a0c20701b1090628a8541012e022412089c68a83132428a83f5138e05446e8451589920fe227ec96312f20d1c4b64355935a297c1a38a3c81b325944e889cb082e0362165c4c905960af441983f8859713241fc84c907ea051c03c8489058e3cac002821115e628a416382df131501e626484fd092a124416583550a2a1c0c1fc809b040e01e228ac355059613d426484e70886214c01e83f8876300144b78295145103664b289cb13ae266c05580d886ab13f4248849509920dec1aa83f8859713f424a84f509ce0b2c22182bf000e124c28a8a288597103c1f0821109621e4c2a080890562001416382cb149228fc2b6855f0e2a1ae41d8802b12a9157e2ce85ba8a830b1c27e8491092a081c4e34355840e084401e83550a821c4c15e8af3000a26fc16f897c8a8313d42738443000e271a1aac4f509ce01e42218355138d13f626483f480f313f403c8e19065a271a27ec9b3138e07542dc84fc80f31c4c03c89d087172bf4573834515dd0d861b08b85035d0cbe432838b065d007665e801d0fed13ee2938676895318ec04e445f8d1e2d8220cc73315bd0a1e3f282ce817b219434980bd050d0fb608980ea876710c4244438b837a00347c9438381660a2a1b2c8e10b4a0b421adc113091106be0d787de86af36043e08d4e869f00ac44b4343812e3d3a150c615054107d610981f4859f387c167433580860b2c21b80f283c7084c0f142458172150206bc24501ad0b665aa82d8844715242a585fb04450cce4c382f113f501c6089801100e108be410822f087d0b36021803d0b610b2670f860905ad0b0e3a88d0510c10ade661870309be10fa150c38707d9089e4f38a49054228a20e7c56b17ba2cec08d8a8c8383331c113834e8347068c2cc81cf038229da124c011101506c611582d88347068c0d8424795922adc1508a98844b2f641d98af08447) (ReplayFast.packedGroup 6 0x29c37385be80e300d401d806904da0abc03880ab80d200ec13d803500460f3c16381610eda064c2a3810d1a96098c32d87a6808f01a403b835f008d01c630086c6808f01a401d826d008d01be0ab81830ed9011e034804700ee0cb401d8035004610f410b81bf06e601bc1d0822d07be3e6c70e86c7072618e42c286dc80df0e84157406980ee0cb4038819100760dcc03883cf000e00d4011807703aa0cb4255806905a634d469b83df02ca02ac72681d5006a01c41e7800705a601dc1968d3700de00ec011827f0ae2031c23b82df0fb1031e5ce82e5165d01a625581d5065a0ad4431838100d20f7c1c580ab1c3a393406382e31739031e063834518061a2c5e140c797d61a2c5db40ab836226d2038c43d03aa0e74038838103ad01c603880ab006a07545b9834917c902ae16e81f303a901c601a8ba100e206fc1c082dd173d01c60eb81d4807710f41d0832d00ee04b401a8023087a07543b2803b0cce14ac038839d040202ac1b385171f86031c0eb84f9055e16fa055c76504022ed45de889d0dc61b4c0778f3904d2142a038c43d00ee00d40118765073a0804171806905de2f12034c1d5055e0e04037403b80ee00d4011865b007601a421c832d0d0e01c45da8bbd04ca0b745ce82af176501c603882e317bd01c612f825b137e14845d0803d0c7612a43538cc3047a277424f822280d31d9410089c1139e26e412f868680770cb403b802303aa145c01d8fc309e213cc21c89d9138a3b041a28393055e26d201dc7650402075419689d713860d1c1a2899b030226ca01ac3cf00e21394273803500760c647e1403b806a00ec1388324807701c41e7803509ce139418b8fc2806b00d403b802308720f3c154800717a20bbc5df4035806a0f3c15d82a90582008c03b8765040201a401d827d173e2eac2b180cb0c1a2ea40558ae680d3008c03b843d073a01c427283cf05520b0418b81390dae041c09681b900d1041e10b87cd025900ee011876500ee080401a807109ce13941e782bb05520b040ea827d019618342548687007607fc37d40cb80ee1f9c096403580e213a41e782bb05520b040118077065a032c21c831103220f7c28d84bb020e0564301860d06360ed41fe8315006a15bc5468a6301562a120acc071019601dc0118439065a0c441ef81910a3612ec08383cf0576001c2be843d073a1d940b8850309da0aa41608303042e075433386c3025a18dc6b385ed0b7e0c940888329022605640b684a10a6e0f8437b86c10696189c12c8b3104b20bd45d941078eca008c1e782c106320c5c08381b51bb62cec57a8a8d022a1db2065c077079e008c0b78765040a0aa4196816b06fe0c6406541b58eca11a41318d4b08dd05ae03b8765004605bc10281d5079e0aec15482c10fce180c306831902d61a1c0ff8735173e0bcc5ce416f879e0aa401180770eca0c6c10080cb81de18a2039c4e709ca134428d816f08a60fbc19540718eca10f41e780710636199c03b8317025a008c03980ca82db1d9423481590746019c364869d036a0e5c3e140c78a560da40638fc30a6213dc76786528197358c034c1d500d221e4310879080e714ac19680cb032101c61e782bb05520b04011807703aa0cb43b2820500e6183418c865b02da075c2f1819503220f7c34f807082db0cb400381d50a2e1a1c72a86fb032205b40ff8b9f15ce06ec5d541ff843a07cc0558ae506922bf20f9cbd506922dc20b6cc0115f22eb43458bbe80e701dc196807302da07cc039807700460f3c3b2820505760b040ea832d064a09f43b6819100e23f742f141f383e601cc21e87650cce01dc01183cf0582001c20284430092082c19686351f363eb46bf41f380e61d9403b8023040a0f3c15d81d503fe07cc25384590bc507ce03b83cf0eca01cc15d8023040a07cc196819108fe0594733420b864a0dcc43141ff865a05b20f9c1d5065a1d9423784a30bc605b60b4847e80e70c9403b87650046081421e81d5079e0aec0eb86670a560b04003832d04fa0dcc7c4816d073a05dc6b3850100e60cec62884511b2a352c22c816b97fe195c5d440738a5600640b580731afe3e020ddc563015702ac20a828080e718d429584b102d614047f3845709a101c61c5812315122a041a28a92804706ec32d8425087a1d9419680110742001c1ce81d9037614b403b8217035a0dcc1ab8d4f1b02081c0f9813f027a03ec07f860f1d9e0da41c0833105a600840428cc300e201cc01187ad1006363c41540a3897a0f0405141f3826203740718640837f10f41ce41bb841a07fc0df8765087a199c03b832d042e0e741d081771b0237046608e39033206ac3f7820b037605440968dc1099e132c71c80071b0214b41968217043207cc16987970456114424e421983b20abc72d827e837710f43b2807702b6019c37186c30f2a14240dd420d83fe06fc3b2843d00ee085c23486e30d8613641ce83a10f2a36047998dc119821be40cc81ab0fde1a746af820b862e04b20ffc1bf087a1d94062839c837f06fc0d68008837f00443b2843d0cce14b403b839d03b2359c65e8207020206fc3618795072a075479986f70b2e1b8c2868812837f178407b8765087a01dc2558f810a361b0c0df87d70f2906fe37a86e1107e38ac41c40bf89f216aa03bc01100ee0dd43fa407780ee0dac0df4077887a))) (q (q (ReplayFast.packedGroup 6 0x9409882d5191600040154029800e009404a813105aa0b6464580010bce00a4658802b9b320742014c007004a025409882d505b2341c37285e7191617841738c5f1d5a194c0424025800e1bca000c007000205c456480251946019465483e500f6322c1fe802902662c9c2098011105500a6003802b00a600a403d8c8b1d9e32c41278551004a01946568ca31952044c5b0844700622c9c17c84e118f101ee03280290056014c181873a80cb001c0128ca302e22b24656860d0c02322c65884bf16c2013e09f8bf48053001c0128ca302e22b24015805f16c200a4656860d0c02034c6454029800e05c40148c8b004a014c0038ac9194632a41f28cad07fa09a40dc4029800e00ac02f8b610c060c046584025800e05c4564802b00a600040898025195a013c18d847b0266053461a8b61195200a4133856900a20fa403d867f0d8a16442bf8731049d013e0158053009e07cc39d404f800e05c4645802500560004089804f00be01940318b6103aa001c5648cad191609a45258ca903ea30d4168816f019507d66728f1883e7001c289802482f30be463c4025800e05e40128cac82f3001c000849f1a0e183416c4025800e00ac029802516c23ac4307831b104221ec16b4025800e05c45648ca907d22c9c012802b00a6044c07b805102b60c6c4108c3505ae099c2b4872100f612e46584171800e00ac0298001022601640bc814f028a0c6c09c8ed302a6093c7708d31164e2d846588cad19521524223862305ae14e41448d4f0062328c1e48d1b012e05c20bcc00702f205445fa41798c1e00ac02c80531d9d00ae0038c5f00562b240f98179191507ce0038c5f00562b2409c8b610c060bfc658402b800e014c000802b03e60f840fa8ca31a0e32b41f48ca90c1a144c16c41f5800e044c1a78cac8057001c0158029004a328c61a8b27154a11ec63c82db191507ce0038113195a15142b28cb280a7001c0298cac812b001c5fa4053800e0c7402982d90dde02520edc27518bd0256003809516c20c7402982d905a202cc64580011592076c0b786b7093e32c425f8ca31baa152c14541db800e02545b0805100a630d418e8c8b04aa044c0658ca903ab0bb43008cb0812b001c18e8053012a0b62029c007063a322c0ed82d500a609b462f82e505ce2d844268cb080a7001c18e8c8b00a62b241378c5f02f30b945b0813717e9014e00381db164e0094116831d02f20954000811304da32b462f81d500a5076e003831d191607cc1588c79000e09b40ed41f3800e0c741838c8a83b70b6c62f41d5800e0f841f383c9194505c62ed81d481a712fc658409582622fd2000c007000230d404a8ac90052218424c8ca9081e044c0b88b2705b20b5c18e8cad07d2099c2b4854518be004443d80d316c105c6003800110c212640b88007012a2b240008c35093232a4301831d026632c47028b61195a111c133801110090256003809502eb053c5fa4095800e000437782d880031994007809502ea00040ea4095800e003c24c8ca90cca044c04a8ac903b60adc4108ca31e8e00ac1f2888303aa32b42a485610a8a317c1b6824c83b7003c33281d506ee000204ac00f0cca076c04a81d483b7001c01e84990dde08ba0bac229000e003c0ba831b1916039c16a87510932199430781db16c20b947688c5e83b7015405c811103aa1ef42f34175800e0c6c64580e7164e12646548113159238440128003195a183c1f48eb100a6317a001c00704d232b2000c00703661264654840f022605d407387cb164e095404a8ac9195a0fa4000867b0d02004400141d785ce317a0bac00703661264207811310ea07d415b8ca31e8e2b2412a8a9502e90756003871a83a30b8c62f41bf8b6e1b7a0ddc0071ce506e60088800836b39f414541b1800e080c1124187800e147434a8527030e27320c9c123089d05f6302832482eb001c021823702ea09ac0be8193106e2d7a0c9c17d19c6001c07b8fe282fb001c0a48bf282eb001c43a8ca11c3232b4021823704aa32240be8ca7032605d4098814316be1a6c563802b03a23a7c5994193800e38646568c89052e1c4c63b417d800e38646568c89052e31dc0be87128303001c5f9417d800e052c5f94175800e010c11f854b07060a4a0b5c00707a102b60038174803f001c00f816b015a05c6168816f8d6e183a0b5c16f0cca081c18f837302d602b400381af14a2001c30e8bf9174a13841a485571e0a2dda056c665000e0b640b78007015905be1be831e803f001c234801f01b20b6200fc60d003d05ae1bc831e803f001c16880b3044e3ae443f84890cea03241b0842f07b2196c1508501070a05ac1b7801e82db001c30e416b867e155c1464159800e12da096c1c7040d04a60a2831e820f09ec1d540ef8402021410340cb80521d4a063c42b008a213a05ec01910ca02f440b81db0a0102fe2d385d681570cfc19d82830462008203bc17d09a101ce13d888480e32c9435f8c8880df001c5ec4069832212f4338404795e217bc5ec403b97ea2f641518af0806b001c11240238c6a21a200fc819081a0a42003c76500ee008c100843d003e0e84003401f887a0e8403482af058e00ec115822d015609ec1368047006a008c03b843d065a1d94038866706e6218c36380bf00e6007c037407381de04a200fc52b0986358c00f84ed00e6) (ReplayFast.packedGroup 6 0x2d72149c00719490a460038caa851b001c6464289800e2b2a141c007195d0a060038b2884eb001c5b14271800e2fda131c00718c109760038c3684b3001c5824257800e30ba124c00705ad090e0038ba48483001c54c423f800e0b4211cc00716ed08de0038b8c8467001c5144231800e290a112c007138d088e00389548443001c4e4421d800e255a10cc007071d08360038ca68417001c6444205800e2fe20ffc007189907d60038c2083e7001c64341db800e316a0ebc007164507560038a6a83a3001c57841cd800e2b120e1c007168d07060038bb88373001c55341a3800e2a2a0c5c007163106260038ab682fb001c5af4179800e2d0a0bac00715bd05c60038388826f001c63d4133800e31d208fc0071699035e0038bc881ab001c62340d3800e31b2068c007156103360038a788197001c59b40a9800e2d4a042c0070e222c8a03ec007164a0a8c644407b800e1062029c0070399013e0038bf0809b001c167843105a100160028579017e13ec1974033800e1562015c02b000e00cc13485b28067001c019825d18b900ce0038ac68057001c6268233156d005e0038e7b1912095c6194003800e2b2c5628a6b0b36100a000c017000600040264017800e2fd40018001040e0d04008865b0eed000e0038bf5000632c400b87650c0200aa016c007008603a442682d0802f001c0168017191632a40928b27023e2d840938ac917ea397c33287690ae2001c0018cb1149207b4328879b0e5d00b60038017191632a40938ac917ea000426a40258c0a17da00bc007002e013c5644017800e000c658803316c200b459380250002292452581231952115400b8053017206242b9800b0d65014e0038c5f05de31e2027c27d000e000c6588001155100ce003802d164e046408a8ca91592001c0018cb10c0a000413e8324805b001c0018cb109c631e401282ef18bd00960038003196200047698ac9004a00cc302802d009e2d8408a8b2717ea001c0018cb11da62b243028001005a013c5b08051186a32b42b4817d04aa1d9410381b300fa0f841f385d315a1013e00385870316112416b4033800e00940018cb11da62b242c380011492292c6548123023a2c9c5b08bf50a0a2af467481e9035a0c640158e211e6100ae00080298682081a012c007000632c400086030645000e0008025005600cc001804f0051000e019802b004a0004001804f84d60c7a001c007000500ce00380328053001c645802b005232a40128001024a047c1668b27106e2d82015c007004a0bac64582a7015100a6003802900a5000e6458025000609b40eb4003800600043b74029804a00ac01482a68057001c0128c79009e09ac0424003800e00ac012807b00060a9c63c4003800e000a03dc25500020c7a001c00305f22d82015c007000600ac5b04003800e01ec56480cb0006322a065c00700f62b240128cad04c2317c68080a985ee31e203dc02500f6178400080af04aa015401e80a10e5e1204716407b800e095401280011492292c0548007004a01ec003800104aa00f477a80551492292c64582d50d56067c3128c5f04be32b2054cce901ae3baa03dc25500020c7c153807a804b001c012805385d6322a012c025015200a402940a9800e16046564053800e32b4003805315921a3461a4095808a2222029c0250c1a001c000832504e600ce17e8c5e804b001c0128c35000232a40298ac900aa02a404a8fc504fa068c5cb8cad006615a42c08da30d6a1b142c883e107c6028401f8ca2812b001c012805315920b6406581db000e0252065c0070a8604ba054c00704aa30d45248a4b195a096c62f8ce91dd616243a6409585ce322a042c2f318bd014e0038c3500a6001c6548cad0ad22b4a03dcc5f05e631e2029c00705d6322c000801f064500c60228836804b001c5b0802500570bb46454025800e00ac5b08031004900ae0038053159200945b0812904e600aa029c007004a2d8461a800100a60c7c2448255081e01ec0668cad194615a42c083e71f96192a03dc00716c217840008ca91efe047422380110ee5014e0038031855605e2014c00110e100960038b61186a0b6416b8025000e0b64000802904aa339a014c0070052328c6568581186a15a4593803115920f9c2354031800e0b64000803104e6339a027c00119cd00c6003802a8053001c65682d9000200a456483f304fa03545fa4029800e00045938115186a02a416c82ff18be09c418f80d0804b001c10a8b61164e17846548119088e00945648cad0062328c003803f00022924525827d038607043c1825b0c4a317a012c00716c232a45938cad0ad2160413383e908d50006003800100f62b2404a802900a632b40278c35004a2d84028811302aa32a40658321010a09c462f4085800e009417d8b6080a7001c656804f186a00a4133805280cb0f942098fb11f55013e02780290002019413586d280cb001c62f8029010a0c5c03240858052000413b832080f7001c0ba802880cb001c014802516c2000419082a70d51013e0038029009e014e0ba8ac8809f001c6568007004a2d84014826118be340417a8c7880570bfc62f4029800e322c01282e916c10096003804f000e02540988b27004a04dc21f80071952328c2098ac907ca00041fe890e804b001c0128c8b00520bac65840298052025409b8d4b000e)) (q (ReplayFast.packedGroup 6 0xc441aa8676841b0fec16e420585b21754167408b81160b720f4c2bf087d07161e982dc832b065432d81b780121bc209fcce5079500263b486550011040e3b4865900131da432e83410dc60e7c3ca86c31f0e1bd437081b70dbe1da400481c501ee04041cc840108da11342f08103027a04fc17581f2838b0e7c0088d81104d06de3b4865d011e1b0c00887fb0ed23f3c37184d903b2071432a84bd036e1e5442186f70b2e14340d787af001107163b48077073d06de36181b70ed106fe1bc81ae836f3ccc1d141b1807a0e6c31285490a4e08f20d6c563069a1c54385858c8357048c0ba416f802221020b6c60f109a0b5207fc6cf01d709fc10740cf90ee0b3a061ce8704ce033a051c0a309da13e427984ff017a030c21b85c103f2077416740c3817a196c33280c305b221d416c837b01de00ea062c6b7047d030e05e80c3047e10ac0b740c3904221d421580bd0cb6199430784d702d60ddc07740bd8146030c02280b1018a02f441040c58146030c058804501d6028c06180b1008a051418e820f09e613e410280528187182405186d5093221c205ec31d01d5028e05181b7014603fc2e580c30c120b241bc81af0cb60df41aa8311086602f406282a11ca60caa07fc0ff10ea0de405140ff8146030c07f82d88147030c41080a3093210a418f82d88147030c41080a3018a0c7c30482c910ca1104107851b035605b438e812d00a506ae1078dc90a72014a0b6c20f0c12208419f80d90592180c18f8113081e0f2c1f0816d035e086c000825d0ac616042c6870d0dd63eec1c8813910f6014a0b6c20f0592182418f836f025a1a44029412d829e02b2062c31105b20d5421040a381861b9430480c30dca13c427b84eb1042199416780a309661c141c38361036204b47eb80c48147208406182cf0dca13c427b84eb037a12cc382801302b605741c38361038a028c73e40c3886a10dc0d581ad018607a441081bf0292205c0b6420584263c4c0d4872683d306b418e8435086e030c0d581b7037f205c11f41ad83f206b20dbc37910e906b621b801e835710dc0d58027003e06ac0d680278956009c68241ad886e089c0a48224835710dc21184350a02149c43a8303062a149c43a8303008a0b5c6718306833308141218349047103fe18e801e812f025c16e4007800e03f61fe82dc8137026c16e40e3880a37ac16e40ab94ea2ce41f38b3c814b01d410740778cb601dc047c011104d01de03b865d0742004416e865b065a0c9c7e78d67035a02ac6608dc10332133c0478469073a03f40db884901c61ecc07f815b0ffa029207fc011062e029610784db0d3a1be47c3881e811f02ac71c81ad1ace0cc4196865b00ee0e8400880ff1b32023c42d815518a21f843cb8379041a083c28780a4811f196c6b3832d1b3218d4047863d1ace0cb42d683310cb6314467087e105161adc3cb8887001a0de411d82d881ff37042678e390cb6076431a863d046a396c07f808f021e06fc000408f9b8206ac660835d03d23ce4047822b04fd07a605482fb03fd03fe0aa829705f6076a055c1ad1ace196c03b865d020234541ce8d670cb60cb4080833118a207a407f8329064e18d429582311c6e0b940558379041e014c09c8642846307bc09f823109a106b66b3832d0cb601dc32e852b035a353c6c08101027e33841ce823108b501de3a281ad0cba14ac1ba82070206089403b43a38caa1e521d0c6550f450b7600882dd105d0e5e18e820e85bb004432d8830841f0044406865b0da506d60f9818907ca0aba0c7c3e705a105ee01c803d05b1054600b81ff04ca0b72062c4eb059e0b642d3865f0cb60a841b080c50dfe06d2062c65f059e196c15082d906c213fc27585a706aa0c44203804902f60de438280bd102e083c062818f0026028c70840858546082c16c849f1a0e0abc042801110560f9c0c481510075021616c840f082a0e5c727808500010c560a4822081830c541c5844701810e76008882f107e11c43614399802220fa101c203008d0e5e20b82a3055d001e003869a850f001c1434047800e011a01dc00700750e5600383b082c7001c0b14071800e01c2046c0070119029600380a48277001c09d4227800e089a06cc00701b10e4e00386ae86c3001c1b04041800e0102161c00705850e4600386988183001c0604365800e0d921c7c0070a69091e00382468717001c342420f800e083a164c00705910e260038808870b001c42e4383800e21821c0c0070e2d0dfe003855a86e3001c3a0436d800e1a221b5c0070fc50a16003828486d3001c445435f800e1f521aec0070f890d56003872286a3001c2aa434b800e0dc21a3c0070dd1036e00380da868b001c452433f800e1e72199c0070b690b5600382d48663001c54f432f800e187a196c0071fc90cae0038b848653001c43542d9800e0b62193c0071ec10c56003845e8623001c787430b800e2572183c0070d050c0e0038eb885f3001c6fc42f7800e3a2217ac00714b50b3e00382ce85df001c52842e9800e28e2172c0071aa10b8e003874a85bf001c58642dd800e302a16bc00713d10b4e003896e85a3001c59242cd800e291a165c00714890b1e0038c5c8583001c52042bb800e2c8215bc00716b50ad60038c72855f001c64242a9800e2fba153c00718b10a760038a3e8537001c3274297800e) (ReplayFast.packedGroup 6 0x340188043001e20da014c05100da03ec16e802d001e065406d8071092612440144071801e1224006406d805a003c006842b091101460078309032900c60078195061208fc00680310d6e0a34016800f018e0abc0fa80b3048e0c0c11380010912032443f842f048a08dc054805101f60dfc1a8819d083d00c6006810d005b003c0ca800d071e00c42448837005a12042224031801a003c0ca838f015e0b74018887d071100c60078031032a00341c780af024e21f41234031832a0e3c00680310369003e004800f0146007a007c06d0c1e0034062800f00da001c410887504aa002c307838d06de367a036c0090932127c007c00d001e0114683806c803f0024007c00d000e04d40a5860102c50036006800f0002007c03880a705ba01dc03e8f47010a063c15d40a780e204fc1fe4071801a01c40998077801e00340ad816d001101c600782d9001a341c0518103001e0b646838d050a3621d4260803b01de01dc100400f801e0b3c0538151131e054416e800f00e203ec06783e701a10546053813f801a04ce24f800881a3075414a80d0819f0aec14a82b4814f00340ad800f059e15e41ca839306d6001c0258875019e341c78c85bd014e04c4099866b0fda1e1405d81868267003c16780cf000e208412a810f04da002a098c4eb0b4618ac44940cf800e028c03ec0090019003e0068173001e003403e842d0852125416e80cf11e604ae072867701eb0b3416083e704390396111829d07ce0b2a067c00d001e017403e8355019e199c2d3842d0665033e216821a80fb003c0878e690c8e086a02ec4970cc2043a007c00d0c0e0172006c195001a01f4007812b02a20d2c3b288770726011c067864503061072067c195001e00343038765069621dc167857906d6039433388870eea194a011c12103a1003e0ca807d0696003416a80b9007614ec00780cf0046199a007c2d500fa06541a5800d090a131c0074023832a0d2c16a884d0172008a067c51f01ea0a6a03ec1950696003406782d5087a01f401d884d017214ec33380238046194a03ec0cf05b20b54000819502560d2c006800f00fa131c2458132801f003c000812b01ae098403e40cf832a0d2c067819502560544098813f021d0546119812105a504c60ca800d0af204ac1a58131072604fc2ec86471a2205440c586190eca060e0f6820282a3065409081d103da14ec101413f8c0e0032099c2dd1a0e03ec1f38121057504c60ca800d0c0e39a2095c3130311044624982dc821b03fc069c14d10e1002e00580d701a6183424f8499005609fc683814b0219034e005860d01a603fa086c2dd01ab068c0c083e70551034e06b800b0c1a034c215849305ba035407dc18902a2082a06ac0d301ae002c215849305ba08e430082e70475034e06b800b0c02183479580d303fe098c17080d481a7034c16d82e7026d035e00586070c02183416c80d7032a003c07d810d05fa0a32086c12105ce0a0207dc18905ce0a2206bc1130932127c68382dd047208ec06b82e70311035e173820b069e0aba04ac2bb069e0b4200fc18905460752007c1b903fe048416f400b800e002c00f8033001e01740fc82ce80bb056c43b816c801f001c0058665003e00cc007815b06d6083c13f857b0096341c2de838d00ba183c16a80b9050a3aea02ec0070016199400f8033001e083c13f8d07071a16f40cb8229009615ec0ad816106d617f47c986d900ba025407d837d0401034e06982f3051902562de812b02220a146d086150ca61d8202ec1c70fda06340b482e31ad61d82007c20f0146066c2e782d502b602e41c1800f02c20174161820106861ef41eb405d81460e0c007804b0af6173c72c851b095a34540e9811109de017409f4033800e00cc05180e6806700ac13f8aa5006600ac13f8131154a01bc0e082db01ad007e0058007032a0e3c0068045015e007c10880951a0e065c491812a812b001c006838f015e0cd4000840f01460ac45518095041607fc0f981fd01a5025609381db05b604ca00fc00b01fd0036006801f03e6048c0c5401f824e04840eb400d8312073409281d480170e5c1078007063202f400582dd1a0e007c00680450c1200041b68381067e0fa40c1401f9a0e37c400f400b800e0c6405e8195052202541a3800b032e0ef40868923071a07bc3d0860904ef09dc124400b8526002c006810b0cca3cb410342939e323dd400f4291832e0e3415f8007063202f43018195000e0a4c14882a10e550afe0038319017a1222148c1db05220bcc09982ff0ae60a5a150c195023a048c0e1817505e60114774811e852706e414482ff01990a2e0be83e7056d060e001824082af181c333414582ae060c0ca402b85420514107828b02860a4c0a58113000e009c66181b70a4e183c015858706de30aa150c28b028a083c0a18350852723941a8428b841e0514037828b11ca0992145c14500de083c089828b0346051c0db860f0302097c76881c085170514037820f04d309a40c04145822605240a2814d0346083c14581b7063605ac00380b3008a028c079428b91ca090c133818080db01b411f412982520af20a8c3e7055d005e00b8151058d0996121826503010a0e02782a907c6060212ec1f304160f8c157423b85120a4c1f38282847306e415383e7058d08d624f82dc84630ea4407421b859e)))) (q (q (ReplayFast.packedGroup 6 0x742bc85ff006208a411582b3024a02dc2ff85a108aa00bc76380f30be2161401440b78bfe15e4214843d1d3500be0af822108aa049c0178019021100be01785ff08aa0cf40108615016e02ec20e85011d3614640a04127805e00540308f21066d04960a285ff08aa1d9407240f38ca203cc3be8218803b01940a2845501d6030c10782d500763aec115801d1d91008e03281250045033e214853e8047051402f80c3041e03ac0d1806505aa00ec05c822d0456023c0858485019e14fc011875c81d701940a2803505b20b3c05c80eb1ae2017c1b4810b0a46353c12985490aa60b646b380c3041e049c0ab83790c8a0b92093c2d90c0e120c330820481d7030c07541258c0e023a084ce3702110196027812500ca049c09a40d3899e034a0c1c19902d20bba0b8c1710e4905e611f8437059d05d6061820e824b298c5438135024a2a32032c065026905ce05980ec82e300e40d281a9013a03720b6c36302bd04c60e7813082c705a40e483530cc5030e03782650007000c0b182551dc20d9c11280c282c701bc0e0825f03010586307808e82bf05c40aa415d844208943a640838e8e0c04041407b80f6023a0adc63b09a2028405841598c1a04f20aac89f011d054e09680fc82a304b4047412b8256023a0a7c5cf011d0536002808e8297196c04741498632023a0a3c0a901a5044e0e28464811f06dc3c4839f068204e41d7808e813f044c04f40a1822602820a1c1130e0d039608980e4813b044c04e41418226128a084c1130211042e089810a827f044c104413d82260c9209cc113040d04de089831e826b05840ca413382ba0652098c15f032902f605e8194816b02d40ca409181220652096c2350329026604c8194810f021c0ca4097812e0652073c0e7032904ae24c81948253123c0ca41238296065208fc155032904760a48194822b05340ca410f82a60652086c1470329040e18b8194820304040ca40dd81ba065207dc143032903d60fd8194800b00140ca40c384de06c2033c0670185007610a801c81e70c9c1b8402789ce009a015c045005502fe21e80be81df09e409440a187c20282072c3e10949036e1f083c481b30f841e540d787c20f1a069c3f505b903461de82dc819f122c16e40c987e60b72063c3b705b903161dd82dc817b125416e40b5891a0b72048c09105b902c61f882dc815f0fbc16e409981320b72056c3b905b9021e04382dc8113022416e409381260b72054c3d505b9029e008881a812b004441d40858f8e3e3a03ec88f049d01ee24d82dc80ef2f8c548812115f501c60cc81ae80cb2a1c2a3812315d9009e27a8027087501761fe81b505b9014615d8257053e0aba00dc1eb003500ae2158d1a803707b4396400f88fa11e43ee400d8f2a196c3d54009864e0a12002c31b0c121834002800d0012001c0a781588013180c18d80091a0200040a7813904e2070417f80ca80130c6c00286090011003618d8609000a0c744108009825a0002002c31d0055000e03782690345000600680010006034c0034001800a003c0288001003605e408a819500ee002200dc077001a0c8c00d80650b4e01dc001807100ba01ec08786470d7a01f416e83f9099213340ee407d800604aa03dc5a7000610b424a82dd01ea039433b833302ad019603b800d014e00140078051000201ec08a81950532000c15a857511da003403282f502aa0cba028c01b001a3a9c002807700020c8c09e832e800b01dc00680050067044c1914031887a2242002c00d032a0014038401b8006001c0008077001a00c4191400582aa0742000c003001a0004019801b000a003c02882df0006044c04a4005801e0144000800500060034003807d00360504145407d8af20b741918141092a070c4fe84c5023e0bcc13a4005801e00042bc80510006003408a8195000a001c0aa807d05ba125426281c105fe0bc409b407d801a0654001807d000d00160008579001a23cc4fe864700090006007805100060034000800700ee021403e8322810b0214153832302820bec15b40858646044c0a0808503ca1b6c33f80a902fa070c13086ec8153079436d867f1f56029e12a8320810b05d417d82de80fb055406a40778006001c306800c80a300341358d01063e0144038815502d501c6001800680a300341358003064200ce3058006801f000c00680070c1a0c8c0068003000e05540d1400380a20034019831f001e09dc028800d00660c7c12a8195001e0004038886500fa183430180d9010a0a9403b8002810b0964091824080fb0954135800a80ef0654306860300160b440eb83e900da0b7423184c680e30034019832280db04740d5401f839a007c14b40518066003402880bd064501462448033801a002418e802b001a002418e8821017a003c12480510066014c06b40518012003418e820f09560034004831d1042003c185824900a6391c34840338a721c7468d403182aa02b2007c00f001a0c8c0078008803f047408a81d680370c8c006400f8c120036006800f003e011421b844b0aee228c255848900361cc407982b9016202d4036803100a213341ea813104a212ec015803304da0d841b1825280db043c292862b030d0146006800f003e10dc244844b116200aa018c607001d00a61fc82dc803f007c014402d802220f2014c007001e0ecc006400f8052) (q (ReplayFast.packedGroup 6 0x12ac00980450a5202bc005808100560ddc05382ad1b2601aa015c4ab0a5206bc0cc84bb00550206255873902710096016820f004600942148e1b0149011600d807d0a5210a401680230016083c75b80451c3601c2022ceb7015e01c42558eb709760de4015c1af0306121c23f401380fa10a42bb8023003602bc064800b008a00ac16284ab0a5203fc3e480ed0e9a004c205846680fb10a401186070281018e5a08a9102362f8a016c023003603240058255005a002c00d80c9015e023c12a860d12a6012410f8a2d13c2099c4a8402d82b21b3a011c02d00360324011800b00c6019c107402d803600b42558063025a02bc024852b0ed100b60318023003602f4057815d049600b4126406386f2006c064800b020609fc011812d016a02f40d78063033206bc177837d1a6d018e16782d9028a15dc6758ead00be08146a7862f04a6154c17240498e9a3c4a011c01b025a002c05e843d00c5006e005807d0036048c08f82d9019a01241af8023001601f400d8123023e035a012c37d0271006e005801b06be1d9403e81390c1a0df409e401b80361d940a180db0b9203aa00dc7650016006c02283c10286183406b401b8eca006c07c814280370334063807d0eca002c21584270836092410a84ab02723adc0d080251b82020400d860d027a0ddc21e81770ccd020675b80130bf2033a012c215027212ac75b852d017207b41ff850107ee18d404080250042033e30680ce81bb072c09c40d78c0e0b6203ec07d014b002c038808f041e1834061407186f201c2011c2d90aee008c05240cf828603940828e8080cf019c0d1407d819e01f4024808f019a002c07c80dd000a0b62067c049084e12ec06b407d809203343b280df00fa031c306814280fb012406f853f0a9a033403e800b011e001409482d9021a03fc06782f906c63c12067c00b000a03fc024853f0a9e08fc1b2854901ae12ac1fb80cf0aba3c4c1be837906e60d6206fc049019a01f43b2800b0856106c1af812b0c1a03942948249027a037c1fb83791f59037e09e82ef037d01f60058049019a1d9403e80df0856092410a828f0bf2152c2d780d90956041c0728d7f02ce077c01087ff1d01041e024807d01f30334075c60d018d037e0a1853f01da3b5c14340c780160d7c063407d80920334005807d0856045429f8ed7047d033e3c282ef035d01f602480cd00160b641248103021e0a3c107854b0aa2036421e84ab1de201f402940cd8aee033a063c2d9047e01140b940bb817202a602a810a814b14fc022820480c7048c08f82d90aee0812005c063014a330c12a826d0016023a052c0630af6041a00dceb70a5a006c2804069890a023a031c08f06de196c212404b887a199a021c20f011e1994019c139018500460088192804f004407c4017863208b416c4015811e010c0a3803309ce139400b866500961524013870f06c2154427080050bd202dc1c580e90632145c00a820e8067005c332804b0a92009c387804306c200142f4843b006613d427780e90632083c28b8147016e005600a80a1030900562a9801507ba3c8419d404b8086005c0028007028e09f405d4043804e005c2a480450086012c0c880d901520724106404b804e028c00b80430632083c00286650bd206bc06380b700ea0e9c0e480688087028c18c820f008a00142f48665035e010c06380b700ea03ac19c851101be0282021c6a50a9203641b080a90c06145c2c54027802e00142f48665035e152421f80a30d4a0c6401380430656083c6b285170b1602a406c80b71b920612021c027002e10fc352824901460c6436a80050aa2010c1478049035e085c0258021096205a40b282e902b6134409d80a50151012e2a4855307ba162c02c851700c60be40f180d90419010e21f801908122bac1e640278c06005e2a98549042e05842c28017087e0b6406680a30096009c08480d90a3611041c284ef081213440d4876b0689005e332854902c2161c0d78017008608fc13f837d0d6e039c09c819901e7058c17740438a9219942f481610b0e005c10b858510e6009c02180e701c2042405b80f2821309ec10640178fa6005c10740cd819a10fa079c06b01df3adc02740eb802214b476480f9131902de23980b6819b330c16c40c18272013a05dc1c9027d029e09c801c81271834047405b8222023a01cc09301120082016c5490a79003e0478665061e00e40078b57058a00b45b4403988d2023c01c8113002203e40538fb702dd003e04786650bc211a404780390226016c16282ab001e264c4c88b4f05e603045a4405b811e11a40b085cf0f3d00b60478319001e2d9c06683e9007229f2007c08f01d611f40168e05001d00e623480390176028402d846481d705f42c081ac817f023c33280be819b0af41558995132e2d9c5a28b510ac616742dd871519ea1c2c0f3817f14fa2d2c060c21300b23b840b88ee2817f11d4008865b109502ee23e8665005901960ea8119019900ce000827d026d00a608e80290cb600ca014c11d06b600a409b843d00ca04e4333860d0c12180c00080ef03c2026c1c58f7f018202de23e802c80cb019408e407781520832032c665006500a626e8000804719ac06d401d8346008c00e807700520bf45da40319566042a017c579017e0aca014c12105ce2ba200ec0eb0186083c032814506d6) (ReplayFast.packedGroup 5 0x3a00ac12f1dd6019a009c0070292083c16282bd000200f41ba837b002a0934009807f00a5004e003814906ea0004162837b002a09340a5820f057a1e9c0d081f70396014a003c005002604dc000806b003e001c13c82730eca0004002840f027207041548243050600dc0c0401f8026001403581370002001c04d801f008a10fa00fc00100d6004c014828280270004035801301fa007c0e58013000201ac07e801f013605d200fc01f0eca001409c806e803f0c240024013800a0c24000806b04b9000e00f806d00c900060028001041e016c03a8013061a062400080130006072c0ba4013800200aa001c001000a05640008043000900063b2837d0006000401081af00b603a400281390026027c1ef827b0331004e002813900b6004c06a4021800610c40008149011a016c03480e901c2004c002822906ee015401d80590042042c09c83a9004e02aa02cc27f02721d7402f80ab05da018a02ac003000200141bb813901d2052402d809f00b2015401d8b988027000400940738bd2023a035c0a3011d015e1ab8154801300240aa40519b820552026c53302a9012e702808e808f36040aa40458c12023a01ec603011d00ee300808e806b17ac047403183b20552017c21902a9007665e8154802f274c0614003800a023c0888001003a174400b820f00ea1214001830d17c20b5405d81888007000400e85d10006024c16c4003800600140478665027218340e5834a80070074000822d041e000c015c60d027a001200ec06900560004002808f0b9e183416a801d0176032c037811703a100ae3b2814b00961d9400280010b9e183416a801301e2121475b852d005602e4018402b8eca001409c837d00021d9400281390b9e183416c837b047a05ec1a54001800a01e4000802f007a00143b280dd005500be21e804d10ce0b641aa842d0b4e0ccc3b28156805700ac0268867006900ae017802b0c0e00ea017c00507da02cc218816a805700ec0178046800b04ac0a6814b0ed20144002802b014610fc2e3800100e60112015c5cf005500160288005029a00b60a7802a8033002c0f44005803200140358320803301440478665014610fc02b82cf005a054c06981bd10ee021c04b80190f4208040994057811e0144051802d02a602641174051811e039c051800101f6015c002820f00a20c1402e4051800a0142035c0990001015e1418098805700ac21f405181f605d2022c1bb00a20f8c17b402d8122031407e402b80160b62011c0570342027200dceb70261004e009801b00f5004e011802d0026083c0a480c6804b353c0aa401380360324011807d005a083c01280d1042e))) (q (q (ReplayFast.packedGroup 4 0xe00280010012000a005c007000200240168149041e053c00c843f000a002c03980e3095a0414674800f07860284029400f800e0004004802d0292083c0a78019087e036401f80528017001c0a78009000200b400c824901721d9400280b70176042c030820c80131d940038015000a002c05b800901c202a4007814f011a03a400b80330272083c04587930752009c06540178152026c0448039041e067c00b81cb0461002e007801f00120014005820f04f606fc1be813901e601c2005c529061a00cc00b82330342072c268845d03ed0026007801f003a002c211817901fe002401a8021010900260078007003a002c0a7801f02f203fc2c38ebd0082108c21a8015011a000407080e9000a02dc0568009009a017c018801a8043161c00083730cd100760078001000a0c3c02e40158002001400380ef029e030400380e101d2003c04687f7003e014400e803100420ac41be8eb100290086000802f047e002c3a1401f8002003c0b08007029d00560e580fe80270f6c291400f8eca001c15e8001000a052410780130272003c09780670a0a01cc674400f800e0054155816d001d00560038005002604e401e8001009e052410782bd002a3dfc05b800f133a01dc126400f800e00140098139007a00040278149041e0af42078067017e) (ReplayFast.packedGroup 3 0x2c03a80111b9202843e8800e802300040e6400f8342001c0a78009000200b400c82490daa001405d81cb03e1002e00080050eca000c0778007029e03040d0852d001200b40a4820f0032092436a80e3001e083405d800b03e1003e0038001001200b40a48019029e10fc26480b10e4e0612005c00103960832001c0070002002401681490032053c21f8765000a000c1078eb700163b2405b8027167e25fc5978b3d168225f456d801104b629d459880b10091002e003814f001200040168019049200140258da90172004a001c007029e0024000802d02921b5421f8765000a002c7bf80b7018a000c01180dd03e1)) (q (ReplayFast.packedGroup 2 0x1e9a002c001029602540a58005084a000c29781b30402052c023810102dd0016001843d001a3e1c37a86e10106000c297843d001a3e1c37a86e1036608040a58151084a14bc023805701ee069c10640038eca052c3dc40018012001c000802d007a000c003814f0002002401681490eca001410780ef0182) (ReplayFast.packedGroup 1 0x30002052c2124001800200140a580950a0e1c0436683731e6e083a002c14b0f4e00140128424800b00140a583ad01ea))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23797 : (runProg 6 (evenMask 217) (s23797,get4 s23797 0) p23797).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h32 h56 h64 h78 h87 h92 h96 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u95 := (R u31 Z1572 31)
  have u29 := (R u32 (R u31 (R u23 Z1574 23) 31) 32)
  have u27 := (R u32 (R u31 (R u23 Z1577 23) 31) 32)
  have u15 := (R u32 (R u31 (R u23 Z1580 23) 31) 32)
  have u63 := (R u32 (R u31 (R u23 Z1581 23) 31) 32)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u108 := (R u128 (R u124 (R u92 Z3097 92) 124) 128)
  have good : Claims4 f s23797 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5079 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z826 u78 78) u96 96),(R Z6366 u30 30),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨(R u45 Z1892 45),(R (R Z7388 u16 16) u116 116),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u128 Z2874 128)⟩,⟨⟨Z167,(R (R (R Z5309 u15 15) u56 56) u63 63),Z167,Z167⟩,⟨(R Z1067 u29 29),(R Z6764 u16 16),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2076,Z7640,Z2076,Z2076⟩,Z3373⟩,⟨⟨Z335,(R (R Z5742 u29 29) u63 63),Z335,Z335⟩,⟨(R u31 (R u23 Z1168 23) 31),Z6934,(R u31 (R u23 Z1168 23) 31),(R u31 (R u23 Z1168 23) 31)⟩,(R u109 Z2328 109),Z3764⟩,⟨⟨Z485,Z6110,Z485,Z485⟩,⟨Z1497,(R (R Z7186 u16 16) u122 122),Z1497,Z1497⟩,(R u49 Z2576 49),Z4791⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5134 u27 27) u56 56) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z905,Z6438,Z905,Z905⟩,⟨Z1975,(R Z7425 u30 30),Z1975,Z1975⟩,Z2965⟩,⟨⟨Z190,(R Z5413 u56 56),Z190,Z190⟩,⟨Z1108,Z6790,Z1108,Z1108⟩,⟨Z2096,(R (R Z7777 u30 30) u116 116),Z2096,Z2096⟩,Z3439⟩,⟨⟨Z365,(R Z5828 u56 56),Z365,Z365⟩,⟨(R (R Z1249 u87 87) u96 96),(R Z7002 u30 30),(R (R Z1249 u87 87) u96 96),(R (R Z1249 u87 87) u96 96)⟩,(R Z2381 u78 78),Z3847⟩,⟨⟨(R u107 Z545 107),Z6178,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z7295 u16 16),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,(R u113 Z2708 113),(R Z4899 u56 56)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5177 u63 63) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z960 u27 27),(R Z6576 u30 30),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1993,(R Z7477 u122 122),Z1993,Z1993⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z244,Z5619,Z244,Z244⟩,⟨Z1135,Z6833,Z1135,Z1135⟩,(R (R Z2204 u108 108) u122 122),Z3564⟩,⟨⟨Z389,(R (R Z5871 u56 56) u63 63),Z389,Z389⟩,⟨Z1307,(R Z7065 u16 16),Z1307,Z1307⟩,(R u49 Z2495 49),(R (R Z4186 u63 63) u78 78)⟩,⟨⟨(R u92 Z597 92),(R Z6248 u16 16),(R u92 Z597 92),(R u92 Z597 92)⟩,⟨Z1775,(R Z7317 u16 16),Z1775,Z1775⟩,Z2763,(R Z4931 u15 15)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5246 u15 15) u63 63),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,Z6713,Z999,Z999⟩,⟨Z2044,(R Z7536 u30 30),Z2044,Z2044⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z283,(R (R Z5683 u27 27) u56 56),Z283,Z283⟩,⟨(R u23 Z1152 23),Z6895,(R u23 Z1152 23),(R u23 Z1152 23)⟩,(R u45 Z2310 45),Z3680⟩,⟨⟨Z405,(R Z6022 u122 122),Z405,Z405⟩,⟨(R Z1358 u122 122),(R Z7141 u30 30),(R Z1358 u122 122),(R Z1358 u122 122)⟩,Z2522,(R (R Z4719 u56 56) u63 63)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z6302,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1837,(R Z7339 u16 16),Z1837,Z1837⟩,Z2787,(R Z5038 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5084 u56 56) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z6384 u116 116),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1925 109),Z7399,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u128 Z2881 128)⟩,⟨⟨Z176,Z5344,Z176,Z176⟩,⟨(R Z1090 u87 87),(R Z6768 u16 16),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2080,(R (R Z7655 u30 30) u116 116),Z2080,Z2080⟩,Z3392⟩,⟨⟨Z348,(R (R (R Z5749 u29 29) u56 56) u63 63),Z348,Z348⟩,⟨(R u23 Z1204 23),Z6943,(R u23 Z1204 23),(R u23 Z1204 23)⟩,(R u45 Z2332 45),Z3794⟩,⟨⟨Z501,Z6126,Z501,Z501⟩,⟨(R Z1513 u95 95),(R Z7218 u30 30),(R Z1513 u95 95),(R Z1513 u95 95)⟩,(R u113 Z2617 113),(R Z4795 u56 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5147 u29 29) u63 63) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z920,(R Z6458 u30 30),Z920,Z920⟩,⟨Z1981,(R Z7432 u122 122),Z1981,Z1981⟩,(R u109 Z3134 109)⟩,⟨⟨(R u1 Z195 1),(R (R Z5463 u29 29) u63 63),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1123,Z6800,Z1123,Z1123⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7783 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3458⟩,⟨⟨(R Z375 u16 16),(R Z5842 u63 63),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1254,(R Z7006 u30 30),Z1254,Z1254⟩,(R u109 (R u107 Z2419 107) 109),Z3861⟩,⟨⟨(R u107 Z554 107),Z6210,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z7301 u16 16),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2718 113),(R (R Z4909 u27 27) u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5183 u56 56) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,(R Z6586 u30 30),Z982,Z982⟩,⟨Z2017,(R Z7499 u122 122),Z2017,Z2017⟩,(R u128 Z3199 128)⟩,⟨⟨Z261,(R Z5639 u56 56),Z261,Z261⟩,⟨Z1139,(R Z6852 u30 30),Z1139,Z1139⟩,(R u107 Z2232 107),Z3616⟩,⟨⟨Z393,Z5972,Z393,Z393⟩,⟨Z1327,Z7091,Z1327,Z1327⟩,(R u113 Z2506 113),Z4338⟩,⟨⟨(R u92 Z605 92),(R (R Z6260 u16 16) u30 30),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1780,(R (R Z7323 u16 16) u30 30),Z1780,Z1780⟩,Z2773,Z4946⟩⟩,⟨⟨⟨Z146,(R (R (R Z5257 u15 15) u27 27) u63 63),Z146,Z146⟩,⟨Z1008,Z6720,Z1008,Z1008⟩,⟨Z2049,(R Z7564 u122 122),Z2049,Z2049⟩,Z3317⟩,⟨⟨Z292,(R (R Z5694 u27 27) u56 56),Z292,Z292⟩,⟨(R u31 (R u23 Z1156 23) 31),(R Z6918 u16 16),(R u31 (R u23 Z1156 23) 31),(R u31 (R u23 Z1156 23) 31)⟩,(R u109 Z2315 109),Z3691⟩,⟨⟨(R u65 Z440 65),Z6046,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1412 u95 95) u123 123),Z7167,(R (R Z1412 u95 95) u123 123),(R (R Z1412 u95 95) u123 123)⟩,(R u49 Z2526 49),Z4745⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z6316 u30 30),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1856,(R Z7347 u16 16),Z1856,Z1856⟩,Z2819,(R Z5050 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5091 u29 29) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z6402,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1955,Z7408,Z1955,Z1955⟩,Z2893⟩,⟨⟨Z180,(R (R Z5362 u27 27) u63 63),Z180,Z180⟩,⟨Z1095,(R Z6776 u16 16),Z1095,Z1095⟩,⟨Z2086,(R Z7676 u122 122),Z2086,Z2086⟩,Z3399⟩,⟨⟨(R Z352 u87 87),Z5794,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1213,Z6960,Z1213,Z1213⟩,(R u45 Z2338 45),Z3810⟩,⟨⟨(R Z508 u78 78),Z6154,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1517,(R Z7236 u122 122),Z1517,Z1517⟩,(R Z2651 u56 56),(R (R Z4858 u29 29) u63 63)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5164 u63 63) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z926,Z6478,Z926,Z926⟩,⟨Z1985,(R Z7455 u30 30),Z1985,Z1985⟩,(R u109 Z3143 109)⟩,⟨⟨(R u65 Z225 65),(R Z5504 u56 56),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1127,(R Z6809 u30 30),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7791 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3493⟩,⟨⟨Z381,(R Z5853 u56 56),Z381,Z381⟩,⟨Z1292,(R Z7054 u16 16),Z1292,Z1292⟩,(R Z2456 u64 64),Z3875⟩,⟨⟨Z559,(R Z6226 u122 122),Z559,Z559⟩,⟨Z1754,(R (R Z7305 u16 16) u122 122),Z1754,Z1754⟩,(R u113 Z2726 113),(R Z4916 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5192 u63 63) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z986,(R (R Z6596 u30 30) u122 122),Z986,Z986⟩,⟨Z2025,(R Z7507 u116 116),Z2025,Z2025⟩,(R u128 Z3239 128)⟩,⟨⟨Z268,(R Z5646 u63 63),Z268,Z268⟩,⟨Z1143,(R Z6869 u116 116),Z1143,Z1143⟩,(R (R (R u107 Z2241 107) u108 108) u123 123),Z3632⟩,⟨⟨Z397,Z5982,Z397,Z397⟩,⟨(R u92 Z1335 92),Z7104,(R u92 Z1335 92),(R u92 Z1335 92)⟩,(R u113 Z2511 113),(R (R Z4500 u27 27) u56 56)⟩,⟨⟨(R u45 Z625 45),(R Z6278 u16 16),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u43 Z1789 43),(R Z7328 u16 16),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2779,(R (R Z4998 u27 27) u56 56)⟩⟩,⟨⟨⟨Z158,(R (R Z5284 u15 15) u63 63),Z158,Z158⟩,⟨(R u92 Z1020 92),Z6728,(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2054,(R Z7583 u116 116),Z2054,Z2054⟩,Z3326⟩,⟨⟨(R Z297 u78 78),(R (R Z5703 u27 27) u56 56),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1160 23),(R (R Z6923 u16 16) u30 30),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R u109 Z2320 109),Z3715⟩,⟨⟨Z459,(R Z6068 u30 30),Z459,Z459⟩,⟨(R u92 Z1447 92),(R Z7175 u16 16),(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R u49 Z2530 49),(R Z4759 u78 78)⟩,⟨⟨Z772,(R Z6332 u116 116),Z772,Z772⟩,⟨Z1867,(R (R Z7364 u16 16) u30 30),Z1867,Z1867⟩,Z2834,(R (R Z5057 u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5126 u63 63) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z6422,Z883,Z883⟩,⟨Z1965,Z7417,Z1965,Z1965⟩,Z2952⟩,⟨⟨Z186,(R Z5396 u63 63),Z186,Z186⟩,⟨Z1101,(R Z6784 u30 30),Z1101,Z1101⟩,⟨Z2091,(R Z7718 u116 116),Z2091,Z2091⟩,Z3432⟩,⟨⟨Z357,(R (R Z5813 u56 56) u63 63),Z357,Z357⟩,⟨Z1240,(R Z6973 u30 30),Z1240,Z1240⟩,(R u109 Z2358 109),Z3817⟩,⟨⟨Z512,(R Z6162 u122 122),Z512,Z512⟩,⟨Z1554,(R (R Z7263 u30 30) u122 122),Z1554,Z1554⟩,Z2681,(R Z4885 u56 56)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5168 u56 56) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z931,(R Z6500 u30 30),Z931,Z931⟩,⟨Z1989,(R (R Z7459 u30 30) u122 122),Z1989,Z1989⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z232 65),(R (R Z5597 u27 27) u63 63),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,Z6823,Z1131,Z1131⟩,Z2178,Z3517⟩,⟨⟨Z385,(R Z5862 u63 63),Z385,Z385⟩,⟨Z1302,(R Z7061 u16 16),Z1302,Z1302⟩,(R (R Z2460 u16 16) u64 64),(R Z4130 u78 78)⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z6240 u16 16),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1769,(R (R Z7311 u16 16) u30 30),Z1769,Z1769⟩,(R Z2756 u56 56),(R Z4924 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5207 u15 15) u63 63),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,(R Z6674 u116 116),Z992,Z992⟩,⟨Z2035,(R Z7532 u30 30),Z2035,Z2035⟩,(R u128 Z3293 128)⟩,⟨⟨Z272,(R (R (R Z5659 u27 27) u29 29) u56 56),Z272,Z272⟩,⟨Z1147,(R Z6875 u116 116),Z1147,Z1147⟩,(R u43 Z2249 43),Z3639⟩,⟨⟨Z401,Z6002,Z401,Z401⟩,⟨(R u92 Z1344 92),Z7125,(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R u113 Z2516 113),(R (R Z4552 u29 29) u63 63)⟩,⟨⟨(R u109 Z660 109),(R (R Z6288 u16 16) u122 122),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u107 Z1827 107),(R (R Z7334 u16 16) u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2783,Z5023⟩⟩,⟨⟨⟨Z162,(R (R Z5302 u15 15) u63 63),Z162,Z162⟩,⟨Z1027,(R Z6739 u30 30),Z1027,Z1027⟩,⟨Z2062,(R Z7601 u30 30),Z2062,Z2062⟩,Z3351⟩,⟨⟨(R u23 Z310 23),(R (R Z5731 u29 29) u63 63),(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1164 23),(R Z6928 u16 16),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u109 Z2324 109),Z3760⟩,⟨⟨Z478,(R Z6094 u122 122),Z478,Z478⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z7181 u16 16),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,(R u113 Z2555 113),(R Z4768 u15 15)⟩,⟨⟨(R Z776 u95 95),Z6350,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨(R (R Z1887 u108 108) u116 116),(R (R (R Z7368 u16 16) u30 30) u122 122),(R (R Z1887 u108 108) u116 116),(R (R Z1887 u108 108) u116 116)⟩,(R Z2838 u87 87),(R (R Z5068 u15 15) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5080 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z827 u78 78) u96 96),Z6374,(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨(R u45 Z1905 45),(R (R (R Z7390 u16 16) u116 116) u122 122),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u128 Z2875 128)⟩,⟨⟨Z172,(R (R Z5312 u15 15) u63 63),Z172,Z172⟩,⟨Z1076,(R Z6765 u16 16),Z1076,Z1076⟩,⟨Z2077,(R Z7641 u122 122),Z2077,Z2077⟩,Z3375⟩,⟨⟨Z341,(R (R Z5743 u29 29) u56 56),Z341,Z341⟩,⟨Z1201,Z6935,Z1201,Z1201⟩,Z2329,Z3767⟩,⟨⟨Z489,Z6114,Z489,Z489⟩,⟨Z1498,Z7190,Z1498,Z1498⟩,(R u49 Z2579 49),Z4792⟩⟩,⟨⟨⟨Z35,(R (R (R Z5137 u27 27) u63 63) u78 78),Z35,Z35⟩,⟨Z906,(R Z6442 u122 122),Z906,Z906⟩,⟨Z1976,Z7428,Z1976,Z1976⟩,(R Z2970 u60 60)⟩,⟨⟨Z191,Z5435,Z191,Z191⟩,⟨Z1111,Z6793,Z1111,Z1111⟩,⟨Z2099,(R Z7778 u30 30),Z2099,Z2099⟩,Z3451⟩,⟨⟨Z366,Z5830,Z366,Z366⟩,⟨(R (R Z1251 u87 87) u96 96),(R Z7003 u30 30),(R (R Z1251 u87 87) u96 96),(R (R Z1251 u87 87) u96 96)⟩,(R u45 (R u43 Z2383 43) 45),Z3848⟩,⟨⟨(R u107 Z547 107),Z6182,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64),(R Z7296 u16 16),(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64),(R (R u32 (R (R (R Z1651 u16 16) u28 28) u30 30) 32) u64 64)⟩,(R u113 Z2712 113),(R (R Z4900 u56 56) u63 63)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5179 u56 56) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R Z6578 u30 30),Z970,Z970⟩,⟨Z1994,(R Z7480 u116 116),Z1994,Z1994⟩,(R Z3183 u30 30)⟩,⟨⟨Z247,Z5626,Z247,Z247⟩,⟨Z1136,(R Z6849 u30 30),Z1136,Z1136⟩,(R (R Z2205 u108 108) u122 122),Z3570⟩,⟨⟨Z390,Z5962,Z390,Z390⟩,⟨Z1315,(R Z7073 u30 30),Z1315,Z1315⟩,(R u49 Z2496 49),(R (R Z4188 u63 63) u78 78)⟩,⟨⟨(R u92 Z599 92),(R Z6250 u16 16),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1776,(R (R Z7318 u16 16) u122 122),Z1776,Z1776⟩,Z2764,(R Z4932 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5247 u15 15) u27 27) u29 29),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1001,(R Z6715 u16 16),Z1001,Z1001⟩,⟨Z2046,(R Z7552 u116 116),Z2046,Z2046⟩,(R u128 Z3304 128)⟩,⟨⟨Z285,(R (R Z5686 u27 27) u63 63),Z285,Z285⟩,⟨(R u31 (R u23 Z1153 23) 31),Z6898,(R u31 (R u23 Z1153 23) 31),(R u31 (R u23 Z1153 23) 31)⟩,(R u45 Z2311 45),Z3684⟩,⟨⟨(R u1 Z414 1),Z6034,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1388 92),(R Z7142 u30 30),(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u49 Z2523 49),(R (R Z4720 u56 56) u63 63)⟩,⟨⟨(R Z693 u16 16),Z6304,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1849,(R Z7340 u16 16),Z1849,Z1849⟩,(R u23 Z2806 23),(R Z5041 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5086 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z6386,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u109 Z1931 109),(R Z7402 u30 30),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2882⟩,⟨⟨Z177,Z5346,Z177,Z177⟩,⟨(R Z1091 u87 87),(R (R Z6770 u16 16) u30 30),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2081,(R Z7656 u30 30),Z2081,Z2081⟩,Z3393⟩,⟨⟨(R Z349 u87 87),(R (R Z5752 u29 29) u63 63),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u32 (R u23 Z1206 23) 32),(R Z6944 u122 122),(R u32 (R u23 Z1206 23) 32),(R u32 (R u23 Z1206 23) 32)⟩,(R u45 Z2333 45),Z3795⟩,⟨⟨Z505,(R Z6134 u30 30),Z505,Z505⟩,⟨(R Z1514 u95 95),Z7227,(R Z1514 u95 95),(R Z1514 u95 95)⟩,(R (R Z2626 u116 116) u123 123),(R Z4834 u56 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5157 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z921,(R Z6460 u30 30),Z921,Z921⟩,⟨Z1982,(R Z7435 u30 30),Z1982,Z1982⟩,(R u109 Z3137 109)⟩,⟨⟨(R u1 Z200 1),Z5473,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1124,(R Z6801 u116 116),Z1124,Z1124⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z7784 u30 30),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3488⟩,⟨⟨(R Z377 u16 16),(R Z5843 u56 56),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1279 u29 29),Z7024,(R Z1279 u29 29),(R Z1279 u29 29)⟩,(R u109 (R u107 Z2420 107) 109),Z3866⟩,⟨⟨(R u107 Z556 107),(R Z6214 u116 116),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7302 u16 16) u116 116),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2719 113),(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5186 u63 63) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z983 u87 87),(R Z6588 u30 30),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2018,Z7501,Z2018,Z2018⟩,(R u128 Z3200 128)⟩,⟨⟨Z262,Z5641,Z262,Z262⟩,⟨Z1140,(R Z6853 u30 30),Z1140,Z1140⟩,(R u107 Z2234 107),Z3618⟩,⟨⟨Z394,Z5974,Z394,Z394⟩,⟨(R (R Z1328 u28 28) u30 30),Z7092,(R (R Z1328 u28 28) u30 30),(R (R Z1328 u28 28) u30 30)⟩,(R u113 Z2507 113),(R (R Z4497 u27 27) u56 56)⟩,⟨⟨(R u92 Z608 92),(R Z6266 u16 16),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨Z1781,(R Z7325 u16 16),Z1781,Z1781⟩,Z2774,(R Z4955 u29 29)⟩⟩,⟨⟨⟨Z150,(R (R (R Z5264 u15 15) u29 29) u56 56),Z150,Z150⟩,⟨Z1016,(R Z6722 u30 30),Z1016,Z1016⟩,⟨Z2050,Z7567,Z2050,Z2050⟩,Z3318⟩,⟨⟨(R Z294 u78 78),(R (R Z5697 u27 27) u63 63),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u31 (R u23 Z1157 23) 31),(R Z6919 u16 16),(R u31 (R u23 Z1157 23) 31),(R u31 (R u23 Z1157 23) 31)⟩,(R u109 Z2316 109),Z3694⟩,⟨⟨(R u65 Z446 65),Z6050,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1441 92),(R Z7170 u122 122),(R u92 Z1441 92),(R u92 Z1441 92)⟩,(R u49 Z2527 49),(R Z4747 u56 56)⟩,⟨⟨Z751,Z6322,Z751,Z751⟩,⟨Z1858,(R (R Z7348 u16 16) u116 116),Z1858,Z1858⟩,Z2821,(R Z5052 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5098 u56 56) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z6406,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,Z7411,Z1956,Z1956⟩,(R u49 Z2902 49)⟩,⟨⟨Z182,(R (R Z5372 u29 29) u63 63),Z182,Z182⟩,⟨Z1096,(R (R Z6777 u16 16) u122 122),Z1096,Z1096⟩,⟨Z2087,(R (R Z7680 u116 116) u122 122),Z2087,Z2087⟩,Z3412⟩,⟨⟨Z353,(R Z5795 u63 63),Z353,Z353⟩,⟨(R u32 Z1215 32),(R Z6962 u30 30),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u45 Z2339 45),Z3811⟩,⟨⟨Z509,Z6156,Z509,Z509⟩,⟨(R Z1518 u95 95),(R Z7239 u30 30),(R Z1518 u95 95),(R Z1518 u95 95)⟩,(R Z2652 u60 60),Z4870⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5165 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z927,(R Z6486 u122 122),Z927,Z927⟩,⟨Z1986,(R (R Z7456 u30 30) u116 116),Z1986,Z1986⟩,(R u109 Z3145 109)⟩,⟨⟨(R u65 Z226 65),(R Z5508 u63 63),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1128,Z6812,Z1128,Z1128⟩,⟨Z2155,(R (R Z7792 u30 30) u122 122),Z2155,Z2155⟩,Z3495⟩,⟨⟨Z382,(R Z5856 u63 63),Z382,Z382⟩,⟨Z1293,(R Z7055 u16 16),Z1293,Z1293⟩,(R Z2457 u16 16),Z3876⟩,⟨⟨Z565,(R Z6234 u16 16),Z565,Z565⟩,⟨Z1755,(R Z7307 u16 16),Z1755,Z1755⟩,Z2734,(R (R Z4917 u56 56) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5195 u15 15),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z988 u87 87),Z6630,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2028,(R Z7510 u122 122),Z2028,Z2028⟩,(R (R Z3263 u95 95) u123 123)⟩,⟨⟨Z269,(R Z5648 u56 56),Z269,Z269⟩,⟨Z1144,Z6870,Z1144,Z1144⟩,(R u43 Z2243 43),Z3633⟩,⟨⟨Z398,Z5984,Z398,Z398⟩,⟨(R u92 Z1336 92),(R Z7109 u30 30),(R u92 Z1336 92),(R u92 Z1336 92)⟩,(R u113 Z2512 113),(R (R Z4510 u27 27) u63 63)⟩,⟨⟨(R u45 Z627 45),(R Z6280 u16 16),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u107 Z1815 107),(R Z7329 u16 16),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2780,(R (R Z5001 u27 27) u63 63)⟩⟩,⟨⟨⟨Z159,(R (R Z5288 u15 15) u56 56),Z159,Z159⟩,⟨Z1021,(R Z6729 u122 122),Z1021,Z1021⟩,⟨Z2056,(R Z7598 u30 30),Z2056,Z2056⟩,Z3327⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5704 u27 27) u56 56) u63 63),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1161 23),(R Z6925 u16 16),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u109 Z2321 109),Z3756⟩,⟨⟨Z471,Z6074,Z471,Z471⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z7176 u16 16),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,(R u49 Z2531 49),(R Z4761 u78 78)⟩,⟨⟨(R Z773 u95 95),Z6334,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1876,(R (R (R Z7365 u16 16) u30 30) u116 116),Z1876,Z1876⟩,(R Z2835 u87 87),(R (R Z5058 u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5131 u27 27) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z894,Z6426,Z894,Z894⟩,⟨Z1970,(R Z7418 u116 116),Z1970,Z1970⟩,Z2953⟩,⟨⟨Z187,(R Z5402 u63 63),Z187,Z187⟩,⟨Z1102,Z6786,Z1102,Z1102⟩,⟨Z2092,(R Z7721 u122 122),Z2092,Z2092⟩,Z3433⟩,⟨⟨Z359,(R Z5819 u56 56),Z359,Z359⟩,⟨Z1243,Z6975,Z1243,Z1243⟩,(R u109 Z2360 109),Z3823⟩,⟨⟨(R u43 Z516 43),(R Z6170 u16 16),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z7281 u122 122),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,(R u49 Z2682 49),(R Z4890 u56 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5171 u63 63) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z932,(R Z6514 u116 116),Z932,Z932⟩,⟨Z1990,Z7471,Z1990,Z1990⟩,Z3153⟩,⟨⟨(R u65 Z233 65),(R (R Z5604 u29 29) u56 56),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1132,(R Z6824 u116 116),Z1132,Z1132⟩,Z2199,Z3553⟩,⟨⟨Z386,(R Z5864 u56 56),Z386,Z386⟩,⟨Z1304,(R Z7062 u16 16),Z1304,Z1304⟩,(R u128 Z2481 128),(R (R Z4146 u29 29) u78 78)⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z6242 u16 16),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1770,(R Z7314 u16 16),Z1770,Z1770⟩,(R Z2757 u56 56),(R (R Z4926 u15 15) u29 29)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5218 u15 15) u56 56),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z993,(R Z6680 u116 116),Z993,Z993⟩,⟨Z2038,(R Z7533 u30 30),Z2038,Z2038⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z273,(R (R (R Z5662 u27 27) u29 29) u63 63),Z273,Z273⟩,⟨(R u23 Z1149 23),(R Z6885 u16 16),(R u23 Z1149 23),(R u23 Z1149 23)⟩,(R u43 Z2251 43),Z3641⟩,⟨⟨Z402,(R Z6010 u116 116),Z402,Z402⟩,⟨(R u92 Z1345 92),(R Z7138 u30 30),(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R u113 Z2517 113),(R Z4692 u63 63)⟩,⟨⟨(R u109 Z663 109),Z6294,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u107 Z1828 107),(R Z7336 u16 16),(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2784,(R Z5028 u63 63)⟩⟩,⟨⟨⟨Z164,(R (R Z5303 u15 15) u56 56),Z164,Z164⟩,⟨(R u92 Z1029 92),Z6742,(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2064,(R Z7602 u30 30),Z2064,Z2064⟩,Z3352⟩,⟨⟨Z328,(R (R Z5734 u29 29) u56 56),Z328,Z328⟩,⟨(R u31 (R u23 Z1165 23) 31),(R Z6929 u16 16),(R u31 (R u23 Z1165 23) 31),(R u31 (R u23 Z1165 23) 31)⟩,(R u109 Z2325 109),Z3761⟩,⟨⟨Z481,Z6102,Z481,Z481⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z7182 u16 16),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,(R u113 Z2558 113),(R (R Z4780 u15 15) u56 56)⟩,⟨⟨Z808,Z6354,Z808,Z808⟩,⟨(R (R Z1888 u108 108) u116 116),(R Z7379 u16 16),(R (R Z1888 u108 108) u116 116),(R (R Z1888 u108 108) u116 116)⟩,(R Z2839 u87 87),(R (R (R Z5069 u15 15) u56 56) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5081 u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z828 u96 96),Z6378,(R Z828 u96 96),(R Z828 u96 96)⟩,⟨(R u109 Z1918 109),(R (R Z7393 u16 16) u122 122),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2876⟩,⟨⟨Z173,(R Z5323 u56 56),Z173,Z173⟩,⟨Z1077,(R Z6766 u16 16),Z1077,Z1077⟩,⟨Z2078,(R Z7653 u30 30),Z2078,Z2078⟩,Z3378⟩,⟨⟨Z344,(R (R Z5746 u29 29) u63 63),Z344,Z344⟩,⟨(R u23 Z1202 23),(R Z6937 u30 30),(R u23 Z1202 23),(R u23 Z1202 23)⟩,(R u45 Z2330 45),Z3773⟩,⟨⟨Z495,Z6118,Z495,Z495⟩,⟨Z1509,(R Z7193 u30 30),Z1509,Z1509⟩,(R u113 Z2613 113),Z4793⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5142 u29 29) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z907,Z6450,Z907,Z907⟩,⟨Z1979,(R Z7429 u116 116),Z1979,Z1979⟩,Z2971⟩,⟨⟨Z192,(R Z5439 u56 56),Z192,Z192⟩,⟨Z1114,Z6794,Z1114,Z1114⟩,⟨Z2100,(R Z7779 u30 30),Z2100,Z2100⟩,Z3452⟩,⟨⟨Z369,(R (R Z5834 u56 56) u63 63),Z369,Z369⟩,⟨(R (R Z1252 u87 87) u96 96),(R (R Z7004 u30 30) u116 116),(R (R Z1252 u87 87) u96 96),(R (R Z1252 u87 87) u96 96)⟩,(R u45 (R u43 Z2393 43) 45),Z3849⟩,⟨⟨(R u107 Z548 107),Z6186,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7298 u16 16) u30 30),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2713 113),(R (R Z4904 u15 15) u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5181 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,(R (R Z6582 u30 30) u116 116),Z971,Z971⟩,⟨Z1995,Z7490,Z1995,Z1995⟩,(R u128 Z3186 128)⟩,⟨⟨Z249,(R Z5631 u63 63),Z249,Z249⟩,⟨Z1137,(R Z6850 u30 30),Z1137,Z1137⟩,(R u43 Z2214 43),Z3613⟩,⟨⟨Z391,(R Z5968 u16 16),Z391,Z391⟩,⟨Z1316,Z7079,Z1316,Z1316⟩,(R u49 Z2499 49),(R (R Z4240 u15 15) u56 56)⟩,⟨⟨Z602,(R Z6252 u16 16),Z602,Z602⟩,⟨Z1778,(R Z7320 u16 16),Z1778,Z1778⟩,Z2770,(R (R Z4933 u15 15) u56 56)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5252 u15 15) u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z6718,Z1002,Z1002⟩,⟨Z2047,(R Z7555 u122 122),Z2047,Z2047⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨Z286,(R (R Z5689 u27 27) u56 56),Z286,Z286⟩,⟨(R u23 Z1154 23),(R Z6901 u16 16),(R u23 Z1154 23),(R u23 Z1154 23)⟩,(R u109 Z2313 109),Z3688⟩,⟨⟨(R u65 Z434 65),(R Z6038 u16 16),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1389 92),Z7160,(R u92 Z1389 92),(R u92 Z1389 92)⟩,(R u49 Z2524 49),(R Z4732 u63 63)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z6306,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1850,(R (R Z7341 u16 16) u122 122),Z1850,Z1850⟩,Z2815,(R Z5043 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5087 u63 63) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z6390,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1939,Z7405,Z1939,Z1939⟩,(R u128 Z2886 128)⟩,⟨⟨Z178,(R Z5348 u56 56),Z178,Z178⟩,⟨Z1093,(R Z6773 u16 16),Z1093,Z1093⟩,⟨Z2082,(R Z7657 u30 30),Z2082,Z2082⟩,Z3394⟩,⟨⟨(R Z350 u87 87),Z5790,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1207 23),(R Z6950 u30 30),(R u23 Z1207 23),(R u23 Z1207 23)⟩,(R u45 Z2335 45),Z3799⟩,⟨⟨(R Z506 u78 78),Z6148,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1515 u95 95),(R Z7229 u30 30),(R Z1515 u95 95),(R Z1515 u95 95)⟩,(R (R Z2649 u56 56) u60 60),(R (R Z4845 u27 27) u56 56)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5159 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R Z6474 u116 116),Z922,Z922⟩,⟨Z1983,Z7438,Z1983,Z1983⟩,(R u109 Z3139 109)⟩,⟨⟨(R u1 Z206 1),Z5475,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,Z6803,Z1125,Z1125⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7787 u30 30) u116 116),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3489⟩,⟨⟨(R Z378 u16 16),(R (R Z5849 u56 56) u63 63),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1281,(R Z7025 u122 122),Z1281,Z1281⟩,(R u109 (R u107 Z2421 107) 109),Z3868⟩,⟨⟨(R u107 Z557 107),Z6218,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1731,(R Z7303 u16 16),Z1731,Z1731⟩,(R u113 Z2720 113),(R Z4913 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R Z5188 u56 56) u78 78),Z87,Z87⟩,⟨(R Z984 u87 87),(R Z6590 u30 30),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2020,(R Z7503 u30 30),Z2020,Z2020⟩,Z3204⟩,⟨⟨Z263,(R Z5642 u63 63),Z263,Z263⟩,⟨Z1141,(R (R Z6854 u30 30) u122 122),Z1141,Z1141⟩,(R u107 Z2235 107),Z3619⟩,⟨⟨Z395,Z5976,Z395,Z395⟩,⟨(R (R Z1333 u28 28) u30 30),(R Z7098 u30 30),(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u113 Z2508 113),(R (R Z4498 u27 27) u56 56)⟩,⟨⟨(R Z613 u108 108),(R Z6272 u16 16),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1782,(R Z7326 u16 16),Z1782,Z1782⟩,Z2775,(R Z4987 u56 56)⟩⟩,⟨⟨⟨Z151,(R (R (R Z5267 u15 15) u29 29) u63 63),Z151,Z151⟩,⟨(R u92 Z1017 92),Z6724,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z2051,(R Z7569 u30 30),Z2051,Z2051⟩,Z3324⟩,⟨⟨(R Z295 u78 78),(R (R Z5698 u27 27) u56 56),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1158 23),(R Z6920 u16 16),(R u23 Z1158 23),(R u23 Z1158 23)⟩,(R u109 Z2317 109),Z3708⟩,⟨⟨(R u65 Z449 65),Z6058,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1442 92),(R Z7173 u16 16),(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u49 Z2528 49),(R (R Z4751 u15 15) u78 78)⟩,⟨⟨Z752,Z6326,Z752,Z752⟩,⟨Z1859,(R (R Z7351 u16 16) u122 122),Z1859,Z1859⟩,Z2827,(R (R Z5053 u56 56) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5101 u63 63) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z6414 u30 30),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1959,(R Z7414 u30 30),Z1959,Z1959⟩,(R u113 Z2937 113)⟩,⟨⟨Z184,Z5384,Z184,Z184⟩,⟨Z1098,Z6779,Z1098,Z1098⟩,⟨Z2088,(R Z7685 u122 122),Z2088,Z2088⟩,Z3417⟩,⟨⟨Z354,(R Z5807 u56 56),Z354,Z354⟩,⟨(R u32 Z1218 32),Z6964,(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u109 Z2356 109),Z3813⟩,⟨⟨(R Z510 u78 78),Z6158,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1550,Z7242,Z1550,Z1550⟩,(R (R Z2653 u56 56) u60 60),(R Z4872 u56 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5166 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z928,(R Z6488 u122 122),Z928,Z928⟩,⟨Z1987,(R Z7457 u30 30),Z1987,Z1987⟩,(R u109 Z3147 109)⟩,⟨⟨(R u65 Z227 65),(R (R Z5587 u27 27) u29 29),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1129,Z6815,Z1129,Z1129⟩,⟨Z2175,(R (R Z7835 u116 116) u122 122),Z2175,Z2175⟩,Z3496⟩,⟨⟨Z383,(R Z5858 u56 56),Z383,Z383⟩,⟨Z1299,(R Z7056 u16 16),Z1299,Z1299⟩,(R (R Z2458 u16 16) u64 64),Z3881⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R Z6236 u16 16),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1756,(R Z7308 u16 16),Z1756,Z1756⟩,Z2743,(R (R Z4920 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5199 u15 15),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z6638,Z989,Z989⟩,⟨Z2032,Z7516,Z2032,Z2032⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨Z270,(R (R Z5649 u56 56) u63 63),Z270,Z270⟩,⟨Z1145,Z6871,Z1145,Z1145⟩,(R u43 Z2246 43),Z3635⟩,⟨⟨Z399,(R Z5994 u30 30),Z399,Z399⟩,⟨Z1338,Z7112,Z1338,Z1338⟩,(R u113 Z2513 113),(R (R Z4512 u27 27) u63 63)⟩,⟨⟨(R u109 Z657 109),(R Z6284 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1818 107),(R (R Z7330 u16 16) u122 122),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2781,(R (R Z5008 u29 29) u56 56)⟩⟩,⟨⟨⟨Z160,(R (R Z5294 u15 15) u56 56),Z160,Z160⟩,⟨(R u92 Z1023 92),(R Z6732 u16 16),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2058,(R Z7599 u30 30),Z2058,Z2058⟩,Z3328⟩,⟨⟨(R Z299 u78 78),(R (R Z5707 u27 27) u63 63),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u31 (R u23 Z1162 23) 31),(R Z6926 u16 16),(R u31 (R u23 Z1162 23) 31),(R u31 (R u23 Z1162 23) 31)⟩,(R u109 Z2322 109),Z3758⟩,⟨⟨Z472,Z6078,Z472,Z472⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z7177 u16 16),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,(R u49 Z2532 49),(R (R Z4764 u56 56) u78 78)⟩,⟨⟨(R Z774 u95 95),Z6338,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨(R (R Z1884 u108 108) u116 116),(R (R Z7366 u16 16) u30 30),(R (R Z1884 u108 108) u116 116),(R (R Z1884 u108 108) u116 116)⟩,(R Z2836 u87 87),(R (R (R Z5061 u15 15) u27 27) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5132 u27 27) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z898,(R Z6430 u116 116),Z898,Z898⟩,⟨Z1972,Z7420,Z1972,Z1972⟩,Z2963⟩,⟨⟨Z188,(R Z5408 u56 56),Z188,Z188⟩,⟨Z1105,Z6787,Z1105,Z1105⟩,⟨Z2093,(R Z7724 u116 116),Z2093,Z2093⟩,Z3434⟩,⟨⟨Z360,(R Z5824 u56 56),Z360,Z360⟩,⟨Z1246,Z6976,Z1246,Z1246⟩,(R u109 Z2361 109),Z3830⟩,⟨⟨(R u43 Z521 43),(R Z6172 u16 16),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1568 u78 78) u96 96),(R Z7293 u16 16),(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,(R u49 Z2688 49),(R Z4893 u63 63)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5173 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,Z6518,Z933,Z933⟩,⟨Z1991,(R Z7474 u116 116),Z1991,Z1991⟩,Z3158⟩,⟨⟨(R u65 Z237 65),(R (R Z5607 u29 29) u63 63),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1133,Z6826,Z1133,Z1133⟩,(R (R Z2202 u108 108) u122 122),Z3560⟩,⟨⟨Z387,(R (R Z5865 u56 56) u63 63),Z387,Z387⟩,⟨Z1305,(R (R Z7063 u16 16) u116 116),Z1305,Z1305⟩,(R Z2483 u108 108),(R (R Z4174 u56 56) u78 78)⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R Z6244 u16 16),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨Z1772,(R (R Z7315 u16 16) u116 116),Z1772,Z1772⟩,Z2759,(R Z4928 u15 15)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5241 u15 15),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,(R (R Z6682 u116 116) u122 122),Z995,Z995⟩,⟨Z2041,(R (R Z7534 u30 30) u116 116),Z2041,Z2041⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z276,(R (R Z5676 u27 27) u56 56),Z276,Z276⟩,⟨(R u31 (R u23 Z1150 23) 31),Z6889,(R u31 (R u23 Z1150 23) 31),(R u31 (R u23 Z1150 23) 31)⟩,(R u45 Z2300 45),Z3654⟩,⟨⟨Z403,(R Z6012 u116 116),Z403,Z403⟩,⟨(R u92 Z1347 92),(R Z7139 u30 30),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u113 Z2518 113),(R (R Z4717 u56 56) u63 63)⟩,⟨⟨(R u109 Z664 109),Z6296,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1830 107),(R Z7337 u16 16),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2785,(R Z5032 u56 56)⟩⟩,⟨⟨⟨Z165,(R (R Z5306 u15 15) u63 63),Z165,Z165⟩,⟨(R u92 Z1032 92),Z6745,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2067,(R (R Z7625 u116 116) u122 122),Z2067,Z2067⟩,Z3357⟩,⟨⟨Z330,(R Z5738 u29 29),Z330,Z330⟩,⟨(R u31 (R u23 Z1166 23) 31),(R (R Z6930 u16 16) u122 122),(R u31 (R u23 Z1166 23) 31),(R u31 (R u23 Z1166 23) 31)⟩,(R u109 Z2326 109),Z3762⟩,⟨⟨Z483,(R Z6106 u16 16),Z483,Z483⟩,⟨(R u124 (R u92 Z1459 92) 124),(R (R Z7183 u16 16) u116 116),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,(R (R Z2574 u116 116) u122 122),(R (R Z4783 u15 15) u63 63)⟩,⟨⟨Z810,Z6356,Z810,Z810⟩,⟨(R (R Z1889 u108 108) u116 116),(R (R Z7383 u16 16) u116 116),(R (R Z1889 u108 108) u116 116),(R (R Z1889 u108 108) u116 116)⟩,(R u128 Z2868 128),(R (R Z5071 u15 15) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5082 u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z829 u78 78) u96 96),(R Z6382 u116 116),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨(R u109 Z1924 109),Z7398,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u128 Z2880 128)⟩,⟨⟨Z174,(R Z5326 u63 63),Z174,Z174⟩,⟨(R Z1089 u87 87),(R Z6767 u16 16),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2079,(R Z7654 u30 30),Z2079,Z2079⟩,Z3380⟩,⟨⟨(R Z347 u87 87),(R (R Z5748 u29 29) u56 56),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u32 (R u23 Z1203 23) 32),Z6939,(R u32 (R u23 Z1203 23) 32),(R u32 (R u23 Z1203 23) 32)⟩,(R u45 Z2331 45),Z3793⟩,⟨⟨Z500,Z6122,Z500,Z500⟩,⟨Z1510,Z7196,Z1510,Z1510⟩,(R u113 Z2614 113),Z4794⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5144 u29 29) u56 56) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z908,Z6452,Z908,Z908⟩,⟨Z1980,Z7431,Z1980,Z1980⟩,Z3105⟩,⟨⟨Z193,(R (R Z5450 u27 27) u56 56),Z193,Z193⟩,⟨Z1122,(R Z6797 u30 30),Z1122,Z1122⟩,⟨Z2101,(R (R Z7782 u30 30) u116 116),Z2101,Z2101⟩,Z3454⟩,⟨⟨Z372,(R Z5839 u56 56),Z372,Z372⟩,⟨(R Z1253 u96 96),(R Z7005 u30 30),(R Z1253 u96 96),(R Z1253 u96 96)⟩,(R u109 (R u107 Z2409 107) 109),Z3854⟩,⟨⟨(R u107 Z551 107),(R Z6198 u30 30),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7300 u16 16),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2714 113),(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5182 u63 63) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,(R (R Z6584 u30 30) u116 116),Z972,Z972⟩,⟨Z2006,(R Z7492 u30 30),Z2006,Z2006⟩,(R u128 Z3198 128)⟩,⟨⟨Z258,Z5632,Z258,Z258⟩,⟨Z1138,(R (R Z6851 u30 30) u116 116),Z1138,Z1138⟩,(R u43 Z2223 43),Z3615⟩,⟨⟨Z392,Z5970,Z392,Z392⟩,⟨Z1317,(R Z7086 u30 30),Z1317,Z1317⟩,(R u49 Z2505 49),(R (R Z4252 u15 15) u63 63)⟩,⟨⟨(R u92 Z603 92),(R (R Z6258 u16 16) u30 30),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨Z1779,(R Z7321 u16 16),Z1779,Z1779⟩,Z2772,(R (R Z4936 u15 15) u63 63)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5254 u15 15) u27 27) u56 56),Z141,Z141⟩,⟨Z1005,Z6719,Z1005,Z1005⟩,⟨Z2048,(R Z7558 u116 116),Z2048,Z2048⟩,(R u128 (R Z3314 u96 96) 128)⟩,⟨⟨Z289,(R (R Z5692 u27 27) u63 63),Z289,Z289⟩,⟨(R u23 Z1155 23),(R Z6917 u16 16),(R u23 Z1155 23),(R u23 Z1155 23)⟩,(R u109 Z2314 109),Z3690⟩,⟨⟨(R u65 Z437 65),(R Z6040 u16 16),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1394 92),(R Z7164 u116 116),(R u92 Z1394 92),(R u92 Z1394 92)⟩,(R u49 Z2525 49),(R Z4733 u78 78)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z6314 u30 30),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1853,(R (R Z7344 u16 16) u30 30),Z1853,Z1853⟩,Z2818,(R Z5046 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5090 u27 27) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z6394 u122 122),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1943,(R Z7406 u116 116),Z1943,Z1943⟩,(R Z2889 u116 116)⟩,⟨⟨Z179,(R (R Z5359 u27 27) u56 56),Z179,Z179⟩,⟨(R Z1094 u87 87),(R (R Z6774 u16 16) u116 116),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2085,(R Z7673 u116 116),Z2085,Z2085⟩,Z3395⟩,⟨⟨(R Z351 u87 87),(R Z5792 u56 56),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u32 (R u23 Z1209 23) 32),Z6952,(R u32 (R u23 Z1209 23) 32),(R u32 (R u23 Z1209 23) 32)⟩,(R u45 Z2336 45),Z3800⟩,⟨⟨(R Z507 u78 78),(R Z6152 u116 116),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1516 u95 95),Z7232,(R Z1516 u95 95),(R Z1516 u95 95)⟩,(R (R Z2650 u56 56) u60 60),(R (R Z4848 u27 27) u63 63)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5161 u56 56) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,(R Z6476 u116 116),Z923,Z923⟩,⟨Z1984,(R Z7454 u30 30),Z1984,Z1984⟩,(R u109 Z3141 109)⟩,⟨⟨(R u65 Z221 65),Z5482,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1126,Z6806,Z1126,Z1126⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7788 u30 30) u116 116),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3491⟩,⟨⟨Z380,(R Z5852 u63 63),Z380,Z380⟩,⟨Z1286,(R Z7053 u16 16),Z1286,Z1286⟩,Z2435,Z3874⟩,⟨⟨(R u107 Z558 107),Z6222,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1742,(R Z7304 u16 16),Z1742,Z1742⟩,(R u113 Z2725 113),(R Z4915 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5189 u56 56) u63 63) u78 78),Z88,Z88⟩,⟨(R Z985 u87 87),(R (R Z6594 u30 30) u122 122),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2022,Z7506,Z2022,Z2022⟩,(R Z3209 u122 122)⟩,⟨⟨Z267,(R Z5643 u56 56),Z267,Z267⟩,⟨Z1142,Z6863,Z1142,Z1142⟩,(R u107 Z2239 107),Z3620⟩,⟨⟨Z396,Z5978,Z396,Z396⟩,⟨(R u92 Z1334 92),Z7103,(R u92 Z1334 92),(R u92 Z1334 92)⟩,(R u113 Z2510 113),(R (R Z4499 u27 27) u56 56)⟩,⟨⟨Z618,(R (R Z6276 u16 16) u116 116),Z618,Z618⟩,⟨Z1784,(R (R Z7327 u16 16) u116 116),Z1784,Z1784⟩,Z2776,(R Z4990 u63 63)⟩⟩,⟨⟨⟨Z152,(R (R Z5281 u15 15) u56 56),Z152,Z152⟩,⟨Z1018,Z6725,Z1018,Z1018⟩,⟨Z2053,(R Z7576 u122 122),Z2053,Z2053⟩,Z3325⟩,⟨⟨Z296,(R (R Z5701 u27 27) u63 63),Z296,Z296⟩,⟨(R u31 (R u23 Z1159 23) 31),(R Z6921 u16 16),(R u31 (R u23 Z1159 23) 31),(R u31 (R u23 Z1159 23) 31)⟩,(R u109 Z2319 109),Z3710⟩,⟨⟨Z455,(R Z6066 u30 30),Z455,Z455⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z7174 u16 16),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,(R u49 Z2529 49),(R Z4752 u78 78)⟩,⟨⟨Z755,(R Z6330 u116 116),Z755,Z755⟩,⟨Z1864,(R (R Z7363 u16 16) u30 30),Z1864,Z1864⟩,Z2830,(R Z5056 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5123 u56 56) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z6416 u30 30),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,Z7416,Z1962,Z1962⟩,(R (R Z2942 u122 122) u123 123)⟩,⟨⟨Z185,Z5391,Z185,Z185⟩,⟨Z1099,Z6781,Z1099,Z1099⟩,⟨Z2090,(R (R Z7703 u30 30) u122 122),Z2090,Z2090⟩,Z3418⟩,⟨⟨Z356,(R Z5810 u63 63),Z356,Z356⟩,⟨Z1239,(R Z6969 u122 122),Z1239,Z1239⟩,(R u109 Z2357 109),Z3816⟩,⟨⟨(R Z511 u78 78),Z6160,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1552,(R Z7261 u30 30),Z1552,Z1552⟩,(R (R Z2654 u56 56) u60 60),(R Z4879 u56 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5167 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z930,(R Z6498 u30 30),Z930,Z930⟩,⟨Z1988,(R Z7458 u30 30),Z1988,Z1988⟩,(R u109 Z3150 109)⟩,⟨⟨(R u65 Z231 65),(R (R Z5594 u27 27) u56 56),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1130,(R Z6820 u30 30),Z1130,Z1130⟩,⟨Z2177,(R (R Z7846 u116 116) u122 122),Z2177,Z2177⟩,Z3498⟩,⟨⟨Z384,(R (R Z5859 u56 56) u63 63),Z384,Z384⟩,⟨Z1301,(R (R Z7059 u16 16) u30 30),Z1301,Z1301⟩,(R (R Z2459 u16 16) u64 64),(R (R Z4122 u15 15) u78 78)⟩,⟨⟨(R Z587 u16 16),(R Z6238 u16 16),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1768,(R Z7309 u16 16),Z1768,Z1768⟩,Z2754,(R Z4921 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5202 u15 15),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z6658,Z990,Z990⟩,⟨Z2034,Z7519,Z2034,Z2034⟩,(R u128 Z3292 128)⟩,⟨⟨Z271,(R Z5652 u63 63),Z271,Z271⟩,⟨Z1146,(R Z6872 u122 122),Z1146,Z1146⟩,(R u43 Z2247 43),Z3637⟩,⟨⟨Z400,(R Z5996 u30 30),Z400,Z400⟩,⟨Z1339,Z7115,Z1339,Z1339⟩,(R u113 Z2515 113),(R (R Z4540 u29 29) u56 56)⟩,⟨⟨(R u109 Z659 109),(R (R Z6286 u16 16) u122 122),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1819 107),(R Z7332 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2782,(R (R Z5011 u29 29) u63 63)⟩⟩,⟨⟨⟨Z161,(R (R Z5299 u15 15) u56 56),Z161,Z161⟩,⟨(R u92 Z1026 92),Z6736,(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2060,(R (R Z7600 u30 30) u116 116),Z2060,Z2060⟩,Z3339⟩,⟨⟨Z300,(R (R Z5728 u29 29) u56 56),Z300,Z300⟩,⟨(R u31 (R u23 Z1163 23) 31),(R (R Z6927 u16 16) u116 116),(R u31 (R u23 Z1163 23) 31),(R u31 (R u23 Z1163 23) 31)⟩,(R u109 Z2323 109),Z3759⟩,⟨⟨Z475,Z6086,Z475,Z475⟩,⟨(R u92 Z1453 92),(R (R Z7179 u16 16) u30 30),(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u113 Z2554 113),(R (R Z4767 u63 63) u78 78)⟩,⟨⟨(R Z775 u95 95),(R Z6342 u122 122),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨(R Z1885 u108 108),(R (R Z7367 u16 16) u30 30),(R Z1885 u108 108),(R Z1885 u108 108)⟩,(R Z2837 u87 87),(R (R Z5066 u15 15) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5133 u27 27) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z904,Z6434,Z904,Z904⟩,⟨Z1973,Z7423,Z1973,Z1973⟩,Z2964⟩,⟨⟨Z189,(R Z5411 u63 63),Z189,Z189⟩,⟨Z1107,(R Z6788 u116 116),Z1107,Z1107⟩,⟨Z2094,(R Z7776 u30 30),Z2094,Z2094⟩,Z3436⟩,⟨⟨Z363,(R Z5827 u63 63),Z363,Z363⟩,⟨(R (R Z1248 u87 87) u96 96),Z6986,(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,(R u109 Z2363 109),Z3843⟩,⟨⟨(R u107 Z542 107),Z6174,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z7294 u16 16),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,(R u49 Z2694 49),(R Z4894 u56 56)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5174 u56 56) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z934,(R Z6574 u30 30),Z934,Z934⟩,⟨Z1992,Z7476,Z1992,Z1992⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u65 Z239 65),Z5617,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1134,(R Z6830 u30 30),Z1134,Z1134⟩,(R Z2203 u108 108),Z3561⟩,⟨⟨Z388,(R Z5868 u63 63),Z388,Z388⟩,⟨Z1306,(R Z7064 u16 16),Z1306,Z1306⟩,(R u49 Z2490 49),(R (R Z4176 u56 56) u78 78)⟩,⟨⟨(R u92 Z594 92),(R Z6246 u16 16),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1774,(R Z7316 u16 16),Z1774,Z1774⟩,(R Z2760 u56 56),(R Z4929 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5243 u15 15) u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z996,(R Z6694 u122 122),Z996,Z996⟩,⟨Z2043,(R Z7535 u30 30),Z2043,Z2043⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z277,(R (R Z5679 u27 27) u63 63),Z277,Z277⟩,⟨(R u23 Z1151 23),(R Z6892 u30 30),(R u23 Z1151 23),(R u23 Z1151 23)⟩,(R u45 Z2301 45),Z3672⟩,⟨⟨Z404,Z6014,Z404,Z404⟩,⟨Z1350,(R (R Z7140 u30 30) u116 116),Z1350,Z1350⟩,(R u113 Z2521 113),(R (R Z4718 u56 56) u63 63)⟩,⟨⟨(R Z665 u78 78),Z6298,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1833,(R (R Z7338 u16 16) u116 116),Z1833,Z1833⟩,Z2786,(R Z5035 u63 63)⟩⟩,⟨⟨⟨Z166,(R (R Z5308 u15 15) u56 56),Z166,Z166⟩,⟨(R Z1038 u116 116),Z6758,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z2072 u56 56),(R Z7638 u116 116),(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z3359⟩,⟨⟨Z331,(R (R Z5739 u29 29) u56 56),Z331,Z331⟩,⟨(R u23 Z1167 23),Z6933,(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u109 Z2327 109),Z3763⟩,⟨⟨Z484,(R Z6108 u16 16),Z484,Z484⟩,⟨(R (R u92 Z1460 92) u96 96),(R Z7184 u16 16),(R (R u92 Z1460 92) u96 96),(R (R u92 Z1460 92) u96 96)⟩,Z2575,Z4790⟩,⟨⟨Z812,Z6358,Z812,Z812⟩,⟨Z1890,(R (R Z7386 u16 16) u122 122),Z1890,Z1890⟩,Z2869,(R (R (R Z5072 u15 15) u63 63) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23797 ok23797)

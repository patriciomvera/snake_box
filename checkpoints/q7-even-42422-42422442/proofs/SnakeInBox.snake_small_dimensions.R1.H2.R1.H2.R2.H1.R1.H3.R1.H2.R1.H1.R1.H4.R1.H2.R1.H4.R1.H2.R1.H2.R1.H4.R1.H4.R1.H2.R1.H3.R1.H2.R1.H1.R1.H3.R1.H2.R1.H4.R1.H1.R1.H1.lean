import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s33671 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457357) (lf 7010528450110397169700) (lf 57349)) (node (lf 128104447402149) (lf 100066161770526) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026937276495052932) (lf 954857684640055340) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15638012073) (lf 127558314950716) (lf 15638012073) (lf 15638012073))) (node (node (lf 92919001325701) (lf 3211649) (lf 882798990016839722) (lf 92919001325701)) (node (lf 1062946280693907596) (lf 123159127523406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1712209) (lf 8265042165009354391606) (lf 1712209) (lf 1712209)) (node (lf 16712114419) (lf 882780298319200264) (lf 16712114419) (lf 16712114419))) (node (node (lf 2080563207) (lf 102265520603164) (lf 2080563207) (lf 2080563207)) (node (lf 34638441930791) (lf 9372062965723380514840) (lf 34638441930791) (lf 34638441930791)) (node (lf 16711950553) (lf 1004392886252634124) (lf 16711950553) (lf 16711950553)) (node (lf 140204578824383) (lf 7231889365801174908940) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105563922088088) (lf 954870335600754742) (lf 105563922088088) (lf 105563922088088)) (node (lf 35738356244527) (lf 9150359766565317345310) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876163) (lf 1044951123033391140) (lf 1876163) (lf 1876163)) (node (lf 3309861) (lf 1062937482922655764) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1335435) (lf 3359067) (lf 855774093315112996) (lf 1335435)) (node (lf 58827831894059) (lf 123156577386536) (lf 58827831894059) (lf 58827831894059)) (node (lf 99135164195684672269221896) (lf 9150422824656682041388) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9224444023324234301610) (lf 6051162634893771505672) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 13087637548) (lf 9003083058147849257002) (lf 13624254603)) (node (lf 34637770743823) (lf 1143997876691763224) (lf 34637770743823) (lf 34637770743823)) (node (lf 1744981) (lf 9150512904345811009594) (lf 1744981) (lf 1744981)) (node (lf 17114800375) (lf 6493893502061884063756) (lf 17114800375) (lf 17114800375))) (node (node (lf 10330573028832560988180) (lf 878307491057238046) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1107986125593821334) (lf 94561087356956) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1810635) (lf 950349690858405902) (lf 1810635) (lf 1810635)) (node (lf 3195139) (lf 8707664920497642422284) (lf 3195139) (lf 3195139))) (node (node (lf 88255274378863047984037892) (lf 900827140743299136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 9371783745845017919518) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315693637) (lf 1044957720237375526) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 765702107344224292) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9463472261) (lf 3211625) (lf 8781442903887011250214) (lf 9463472261)) (node (lf 33538393350187) (lf 13422362670) (lf 33538393350187) (lf 33538393350187)) (node (lf 647243) (lf 9371873825534146887724) (lf 647243) (lf 647243)) (node (lf 17114718439) (lf 87970057486344) (lf 17114718439) (lf 17114718439))) (node (node (lf 94567463469188) (lf 13826023502) (lf 8781713125362212110384) (lf 94567463469188)) (node (lf 1369129474381430828) (lf 7600833261072361553944) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 103367511432038938879508502) (lf 9371954905720602493000) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 136905775554793) (lf 765699906978791436) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3959660571) (lf 1116985077504344104) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 864791188308672540) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 1071972719321268238) (lf 761941) (lf 761941)) (node (lf 3293453) (lf 9002866868873060663308) (lf 3293453) (lf 3293453))) (node (node (lf 88859811120685952352403462) (lf 1144050655733727352) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1144019871287689374) (lf 864783491727212584) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7449944167) (lf 1044951123436044330) (lf 7449944167) (lf 7449944167)) (node (lf 3309881) (lf 882798996190953514) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10134560903) (lf 3228021) (lf 8781713119864653971494) (lf 10134560903)) (node (lf 59927477723173) (lf 113262180548666) (lf 59927477723173) (lf 59927477723173)) (node (lf 1695823) (lf 954868679756480558) (lf 1695823) (lf 1695823)) (node (lf 1071986469257216176) (lf 7010528434717234380808) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 7748434236364146507923) (lf 878296495538143256) (lf 1071961172301299772) (lf 7748434236364146507923)) (node (lf 16308986035) (lf 9371783742546483036184) (lf 16308986035) (lf 16308986035)) (node (lf 1777753) (lf 122604673761288) (lf 1777753) (lf 1777753)) (node (lf 16846315707) (lf 7674584201973245181964) (lf 16846315707) (lf 16846315707))) (node (node (lf 10551960982613777399830) (lf 1116987276527599660) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 855786745484361882) (lf 1117009263874179100) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890896033) (lf 116009886548010) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375389) (lf 792711603769704462) (lf 3375389) (lf 3375389))) (node (node (lf 57727649128487) (lf 10603446300) (lf 57727649128487) (lf 57727649128487)) (node (lf 12953567408) (lf 8265006128515753967656) (lf 12953567408) (lf 12953567408)) (node (lf 13282196222757368004680) (lf 1071972721737187378) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506497) (lf 114359947362364) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3440975) (lf 8781415881189735350308) (lf 155659)) (node (lf 97318121808009) (lf 116558836432926) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893181639) (lf 6863008545114027376684) (lf 13893181639) (lf 13893181639)) (node (lf 7449976939) (lf 130856849883196) (lf 7449976939) (lf 7449976939))) (node (node (lf 900803497552822404) (lf 1335363) (lf 855777391849996330) (lf 900803497552822404)) (node (lf 34637904994347) (lf 136353669906516) (lf 34637904994347) (lf 34637904994347)) (node (lf 6510223433) (lf 8265096208204882935862) (lf 6510223433) (lf 6510223433)) (node (lf 16712114389) (lf 1071931485487333384) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893319) (lf 109964249595932) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407855638) (lf 1116979577059786780) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711884953) (lf 116007872430092) (lf 16711884953) (lf 16711884953)) (node (lf 1148555359906676926) (lf 8781415867995595816972) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123158188531864) (lf 1116999922186387510) (lf 123158188531864) (lf 123158188531864)) (node (lf 35738356211743) (lf 864777994169073694) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 1071972720797663268) (lf 1990891) (lf 1990891)) (node (lf 3227943) (lf 6494019607249497178132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 1062939679261163556) (lf 7158066364012550996100)) (node (lf 90068884532266470469812234) (lf 100067101294636) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107132035269) (lf 7822284272944942678060) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726061) (lf 630578718649188360) (lf 15906726061) (lf 15906726061))) (node (node (lf 11476885643) (lf 12215148598) (lf 1044931877552980016) (lf 11476885643)) (node (lf 61027123585063) (lf 6715371531134182948888) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762974726248130400632852) (lf 9371954898024021098554) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880247) (lf 8559928838321111941132) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954912905) (lf 1008913529518686238) (lf 88520954912905) (lf 88520954912905)) (node (lf 66524816023607) (lf 1116987273641295900) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826971) (lf 950352989393338382) (lf 1826971) (lf 1826971)) (node (lf 3293443) (lf 1062926485121597452) (lf 3293443) (lf 3293443))) (node (node (lf 125905692598437) (lf 1116998271643877440) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691405471) (lf 9371846796239801221150) (lf 106115691405471) (lf 106115691405471)) (node (lf 6778560549) (lf 1098994318696153126) (lf 6778560549) (lf 6778560549)) (node (lf 3326257) (lf 1044925284241702948) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 91263492096038) (lf 10000375941)) (node (lf 24741897609229) (lf 16643981358) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436432453) (lf 9150593961442522431532) (lf 5436432453) (lf 5436432453)) (node (lf 16040960233) (lf 6272631650169745866760) (lf 16040960233) (lf 16040960233))) (node (node (lf 43433863667727) (lf 15033172035) (lf 1071954575231516722) (lf 43433863667727)) (node (lf 11879686313) (lf 9371720692151699734552) (lf 11879686313) (lf 11879686313)) (node (lf 2023641) (lf 1004379691844468744) (lf 2023641) (lf 2023641)) (node (lf 1121531563521933528) (lf 882793497290637324) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12550660251) (lf 878301994438541356) (lf 12550660251) (lf 12550660251)) (node (lf 33539064487963) (lf 864793387331960860) (lf 33539064487963) (lf 33539064487963)) (node (lf 1843421) (lf 950356288330924052) (lf 1843421) (lf 1843421)) (node (lf 3326223) (lf 9003056020057410568204) (lf 3326223) (lf 3326223))) (node (node (lf 819747502366670982) (lf 92369177608216) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356260921) (lf 6863008542915004121128) (lf 35738356260921) (lf 35738356260921)) (node (lf 16040927463) (lf 1071972721200316458) (lf 16040927463) (lf 16040927463)) (node (lf 3506491) (lf 96767761121328) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208417415) (lf 3449251) (lf 7231916403891613597738) (lf 11208417415)) (node (lf 97318390292645) (lf 139650460008506) (lf 97318390292645) (lf 97318390292645)) (node (lf 100949364644900102929465358) (lf 1144024264971190318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 9002776794681489833992) (lf 1990771) (lf 1990771))) (node (node (lf 10182981044251920580612) (lf 864780748853870616) (lf 1071964470836232252) (lf 10182981044251920580612)) (node (lf 16443138213) (lf 9150449835259330035736) (lf 16443138213) (lf 16443138213)) (node (lf 5973385241) (lf 950367282642059272) (lf 5973385241) (lf 5973385241)) (node (lf 137455329968348) (lf 6272640659568023879692) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 88521357615247) (lf 100060054863918) (lf 88521357615247) (lf 88521357615247)) (node (lf 1126002723126591642) (lf 756691601904173086) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1013431976714698912) (lf 14966587452) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3490077) (lf 78069352562702) (lf 3490077) (lf 3490077))) (node (node (lf 31339370061861) (lf 12214255644) (lf 31339370061861) (lf 31339370061861)) (node (lf 581699) (lf 9150485872852442087464) (lf 581699) (lf 581699)) (node (lf 13282196222757367775272) (lf 116011630624824) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3260741) (lf 134151156957244) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 8707655926492527198244) (lf 1204357)) (node (lf 792726454291169416) (lf 94569274638376) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893165191) (lf 8264961094718503436332) (lf 13893165191) (lf 13893165191)) (node (lf 16846266603) (lf 1071979319612260414) (lf 16846266603) (lf 16846266603))) (node (node (lf 900812294652502148) (lf 548892) (lf 1062942977796046890) (lf 900812294652502148)) (node (lf 26941189316623) (lf 139654620758136) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 9371954895824997842998) (lf 15101206729) (lf 15101206729)) (node (lf 16443547861) (lf 8560226073697495678984) (lf 16443547861) (lf 16443547861))) (node (node (lf 10671546503) (lf 123158389325852) (lf 10671546503) (lf 10671546503)) (node (lf 105015642841255) (lf 837761893560287260) (lf 105015642841255) (lf 105015642841255)) (node (lf 761883) (lf 122604942229516) (lf 761883) (lf 761883)) (node (lf 8523817025) (lf 792710504258076684) (lf 8523817025) (lf 8523817025))) (node (node (lf 417827) (lf 878307492936286266) (lf 417827) (lf 417827)) (node (lf 69823350956063) (lf 7084369466302363254814) (lf 69823350956063) (lf 69823350956063)) (node (lf 1597603) (lf 950357389050527782) (lf 1597603) (lf 1597603)) (node (lf 3162411) (lf 8781415872393642328084) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2483101701) (lf 3473761) (lf 9003056033251550101540) (lf 2483101701)) (node (lf 129204227498123) (lf 113261241024556) (lf 129204227498123) (lf 129204227498123)) (node (lf 128107132035209) (lf 7600959372857044434988) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676909) (lf 6272532570977943535624) (lf 15906676909) (lf 15906676909))) (node (node (lf 1946263563) (lf 12482797626) (lf 882802288551755824) (lf 1946263563)) (node (lf 1450033) (lf 8264898033328603856920) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 8265069192104676802624) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372063017957968363702) (lf 6272559594774731063308) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 972865490711134356) (lf 92369915854888) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 35737953443865) (lf 105557411610652) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056395) (lf 116008006647822) (lf 2056395) (lf 2056395)) (node (lf 3547567) (lf 936825693676208140) (lf 3547567) (lf 3547567))) (node (node (lf 15369347237) (lf 1008916280780783688) (lf 15369347237) (lf 15369347237)) (node (lf 140200686117023) (lf 9150593953745941037086) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638241445) (lf 116009885696042) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 91270202982438) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221666949) (lf 3309933) (lf 855775192826740774) (lf 13221666949)) (node (lf 59926403964941) (lf 109963377180726) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436383245) (lf 864791188308672558) (lf 5436383245) (lf 5436383245)) (node (lf 16040927409) (lf 6494001586253917896712) (lf 16040927409) (lf 16040927409))) (node (node (lf 86871016292486) (lf 16644595832) (lf 107756703416376) (lf 86871016292486)) (node (lf 1466419) (lf 1143997876691910680) (lf 1466419) (lf 1466419)) (node (lf 1728663) (lf 950349690455752712) (lf 1728663) (lf 1728663)) (node (lf 8523833403) (lf 1098966279404814348) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537050976269) (lf 878307491996762156) (lf 33537050976269) (lf 33537050976269)) (node (lf 94905178124558541550665770) (lf 927847081589604380) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1040479) (lf 950363984912433172) (lf 1040479) (lf 1040479)) (node (lf 3277077) (lf 738668408241160206) (lf 3277077) (lf 3277077))) (node (node (lf 1035927981061849222) (lf 102264782405656) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 4362592313) (lf 9371765736944066543656) (lf 4362592313) (lf 4362592313)) (node (lf 16577847527) (lf 116010288382000) (lf 16577847527) (lf 16577847527)) (node (lf 3244349) (lf 97867272781874) (lf 3244349) (lf 3244349)))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 8781442906086034505770) (lf 9740061028098481635332)) (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 114912858267791) (lf 7084387493895012302902) (lf 114912858267791) (lf 114912858267791)) (node (lf 16577880243) (lf 8560081958509419560968) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268876933) (lf 1008913529116033048) (lf 1071984262045827132) (lf 10268876933)) (node (lf 16376021156) (lf 9371846792941266337816) (lf 16376021156) (lf 16376021156)) (node (lf 8120901705) (lf 1044957718224109576) (lf 8120901705) (lf 8120901705)) (node (lf 137455329968348) (lf 7010510422517748121612) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 8191075032088930599054) (lf 123156241842222) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064438813) (lf 8264898036627138740254) (lf 33539064438813) (lf 33539064438813)) (node (lf 827427) (lf 1004396186398179364) (lf 827427) (lf 827427)) (node (lf 3440927) (lf 1044913185855340558) (lf 3440927) (lf 3440927))) (node (node (lf 57728185999397) (lf 13825064988) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 9371900844932887904296) (lf 1613893) (lf 1613893)) (node (lf 15638257833) (lf 130856044576824) (lf 15638257833) (lf 15638257833)) (node (lf 3375433) (lf 6567788577942053109796) (lf 3375433) (lf 3375433))))) (node (node (node (node (lf 1204359) (lf 3359063) (lf 90163980468260) (lf 1204359)) (node (lf 1044931881915957384) (lf 105564391079976) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535120437257) (lf 7379535393577343860780) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040943819) (lf 1071986468652433516) (lf 16040943819) (lf 16040943819))) (node (node (lf 2885804043) (lf 13087522846) (lf 8560145027595900534826) (lf 2885804043)) (node (lf 61026184060943) (lf 837753097467166744) (lf 61026184060943) (lf 61026184060943)) (node (lf 1745107) (lf 9150449853951027707962) (lf 1745107) (lf 1745107)) (node (lf 8523817079) (lf 5460875833932270125068) (lf 8523817079) (lf 8523817079))) (node (node (lf 13745439023113) (lf 774708756708950046) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505322663) (lf 954855485616750620) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007643) (lf 1044957718492545036) (lf 1007643) (lf 1007643)) (node (lf 1729451534196670528) (lf 8707655913298387664908) (lf 1729451534196670528) (lf 1729451534196670528))) (node (node (lf 1466531) (lf 1116994973108994106) (lf 1466531) (lf 1466531)) (node (lf 34638576082975) (lf 7084387480700872769566) (lf 34638576082975) (lf 34638576082975)) (node (lf 7852597349) (lf 122606687060006) (lf 7852597349) (lf 7852597349)) (node (lf 3326251) (lf 81367887446036) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630618117) (lf 3228003) (lf 792724797640802342) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 139649520484396) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262138234951729288) (lf 9371846803936382615596) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13503584176538450182190) (lf 8781289765007005958152) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 94567463469188) (lf 12885450816) (lf 1071953475719888944) (lf 94567463469188)) (node (lf 35737416605737) (lf 6715389545532692463640) (lf 35737416605737) (lf 35737416605737)) (node (lf 974937) (lf 9150593972437638709312) (lf 974937) (lf 974937)) (node (lf 66528306077753) (lf 7010429357724455305228) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269787) (lf 864783498371137576) (lf 1269787) (lf 1269787)) (node (lf 11511056563710617518104) (lf 123151745138716) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810525) (lf 950363984509779982) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 1098955282677465100) (lf 3178765) (lf 3178765))) (node (node (lf 88858040197222780681601030) (lf 1144030864524427348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551833759) (lf 6862963506918730334248) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443547845) (lf 950363986388828202) (lf 16443547845) (lf 16443547845)) (node (lf 3178809) (lf 792727003643379754) (lf 3178809) (lf 3178809)))) (node (node (node (lf 2617319431) (lf 3342703) (lf 1062940778772791334) (lf 2617319431)) (node (lf 33538393350157) (lf 136351656640566) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249052440094292082700) (lf 864793387331960878) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 15906513073) (lf 8560036922513145774088) (lf 15906513073) (lf 15906513073))) (node (node (lf 927828394254614662) (lf 17047249022) (lf 130849266171960) (lf 927828394254614662)) (node (lf 11289920815357025861650) (lf 7084387477402337886232) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 2023623) (lf 1004396184519131144) (lf 2023623) (lf 2023623)) (node (lf 2056379) (lf 6567779557548658819084) (lf 2056379) (lf 2056379))) (node (node (lf 10478164998020038606860) (lf 954857689941966892) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 105015911276699) (lf 1117002666804314140) (lf 105015911276699) (lf 105015911276699)) (node (lf 2089183) (lf 1062965520469164052) (lf 2089183) (lf 2089183)) (node (lf 3408153) (lf 7010510423617259749390) (lf 3408153) (lf 3408153))) (node (node (lf 22542605918217) (lf 116558433779736) (lf 22542605918217) (lf 22542605918217)) (node (lf 4362575921) (lf 9371783751342576058408) (lf 4362575921) (lf 4362575921)) (node (lf 15503777959) (lf 116010422599730) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 129753110380600) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9740205152083657170948) (lf 3473791) (lf 8560090984400371990570) (lf 9740205152083657170948)) (node (lf 130304007577741) (lf 123158724870216) (lf 130304007577741) (lf 130304007577741)) (node (lf 8191291231262545068174) (lf 7822284278442500816950) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724918087124272316500) (lf 936823494652919816) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1237015) (lf 107212987154460) (lf 1237015) (lf 1237015)) (node (lf 16375906452) (lf 9150539907251877609496) (lf 16375906452) (lf 16375906452)) (node (lf 14564368585) (lf 1004380791624548364) (lf 14564368585) (lf 14564368585)) (node (lf 8523833407) (lf 6567806579146423091212) (lf 8523833407) (lf 8523833407))) (node (node (lf 106113677910169) (lf 837769597188259894) (lf 106113677910169) (lf 106113677910169)) (node (lf 1423172670715281436) (lf 6862963501421172195358) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942147) (lf 116009483075620) (lf 942147) (lf 942147)) (node (lf 3178789) (lf 765699907515662356) (lf 3178789) (lf 3178789))) (node (node (lf 57727649128457) (lf 17046683676) (lf 57727649128457) (lf 57727649128457)) (node (lf 1026937276696404162) (lf 819749693805674540) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15638241449) (lf 122608297689148) (lf 15638241449) (lf 15638241449)) (node (lf 3539273) (lf 6494019616045590200356) (lf 3539273) (lf 3539273)))))) (node (node (node (node (node (lf 90117) (lf 3539277) (lf 7674611236765148987428) (lf 90117)) (node (lf 97318121824393) (lf 102265185058846) (lf 97318121824393) (lf 97318121824393)) (node (lf 1630279) (lf 1008900880973807660) (lf 1630279) (lf 1630279)) (node (lf 136904835670185) (lf 129756532932668) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 110511187370117) (lf 3244417) (lf 1044928579018096682) (lf 110511187370117)) (node (lf 1062944631225090188) (lf 136353267253326) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465225) (lf 9371846809433940754486) (lf 5436465225) (lf 5436465225)) (node (lf 16443662549) (lf 936823494652952584) (lf 16443662549) (lf 16443662549))) (node (node (lf 3691241495) (lf 107214866432028) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680295) (lf 756691601501437980) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272217) (lf 950352989259120652) (lf 15101272217) (lf 15101272217)) (node (lf 140204310388927) (lf 7674611223571009454092) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 123156108132504) (lf 1008906383028650038) (lf 123156108132504) (lf 123156108132504)) (node (lf 35738356244511) (lf 9371720695450234617886) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925351) (lf 1044957720103157796) (lf 1925351) (lf 1925351)) (node (lf 3326245) (lf 738671706776043540) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1597579) (lf 3391835) (lf 882795691481989156) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 136350717116456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99135754527527676485877768) (lf 9371783753541599313964) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1941613) (lf 6272523563778688778248) (lf 1941613) (lf 1941613))) (node (node (lf 10403045515) (lf 1335342) (lf 801737494722134064) (lf 10403045515)) (node (lf 61027123585067) (lf 7084261376612771282968) (lf 61027123585067) (lf 61027123585067)) (node (lf 64327135043605) (lf 8265096210403906191418) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 639588116658765836) (lf 16712130791) (lf 16712130791))) (node (node (lf 10330573028832560988168) (lf 900827138461597726) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1107989974220062870) (lf 819749693805658140) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056413) (lf 1004392886386851854) (lf 2056413) (lf 2056413)) (node (lf 3219847) (lf 76969840934924) (lf 3219847) (lf 3219847))) (node (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 69823216672799) (lf 9150449838557864919070) (lf 69823216672799) (lf 69823216672799)) (node (lf 7315693605) (lf 1062965521677123622) (lf 7315693605) (lf 7315693605)) (node (lf 3244337) (lf 792723705108496420) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10000343173) (lf 3228009) (lf 801731996895559718) (lf 10000343173)) (node (lf 26941055131661) (lf 13825065006) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772278987) (lf 8265096202707324796972) (lf 15772278987) (lf 15772278987)) (node (lf 16040911055) (lf 87970057519112) (lf 16040911055) (lf 16040911055))) (node (node (lf 11543879812) (lf 14228414548) (lf 855781789896474674) (lf 11543879812)) (node (lf 1369129474381430824) (lf 7822194189957278826520) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1777875) (lf 9150593983432754987092) (lf 1777875) (lf 1777875)) (node (lf 1121531563521933528) (lf 792721504743063564) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3959676955) (lf 94568939110444) (lf 3959676955) (lf 3959676955)) (node (lf 34638710399027) (lf 954863182198259740) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241820701) (lf 950349691261059092) (lf 6241820701) (lf 6241820701)) (node (lf 3326221) (lf 8560172032700990390284) (lf 3326221) (lf 3326221))) (node (node (lf 100616656707719) (lf 1144050657881211000) (lf 100616656707719) (lf 100616656707719)) (node (lf 1144019871287656606) (lf 1008898681950552104) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7047274535) (lf 1044957720505810986) (lf 7047274535) (lf 7047274535)) (node (lf 3326265) (lf 1044928582776586282) (lf 3326265) (lf 3326265)))) (node (node (node (lf 11208302727) (lf 3277173) (lf 6567833617236861780010) (lf 11208302727)) (node (lf 59926403915789) (lf 116560715481146) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 1008911876090232878) (lf 61028331806735) (lf 61028331806735)) (node (lf 130857723101360) (lf 7231889363602151653384) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1220629) (lf 107212584632344) (lf 936856480001851452) (lf 1220629)) (node (lf 133603213631667) (lf 7379562404179991855128) (lf 133603213631667) (lf 133603213631667)) (node (lf 6510288981) (lf 116007604027400) (lf 6510288981) (lf 6510288981)) (node (lf 16846250171) (lf 8560027917512914272268) (lf 16846250171) (lf 16846250171))) (node (node (lf 10551960982613777399822) (lf 1116999921515298860) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1126004372998078634) (lf 1117015860944044060) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 123709622460577) (lf 122606956314666) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391773) (lf 8707655914397899292686) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174537) (lf 11274616860) (lf 31338833174537) (lf 31338833174537)) (node (lf 12953567392) (lf 9150449844055423057960) (lf 12953567392) (lf 12953567392)) (node (lf 13282196222757368004648) (lf 14160461880) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3522881) (lf 127554087092284) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 792723698129174564) (lf 77978150488493595035746308)) (node (lf 128104984289445) (lf 123155906297886) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 7084369473998944649260) (lf 15503794375) (lf 15503794375)) (node (lf 7315742763) (lf 134154579509308) (lf 7315742763) (lf 7315742763))) (node (node (lf 900812293645844612) (lf 10201096216) (lf 882798990016872490) (lf 900812293645844612)) (node (lf 26941189349391) (lf 139652204838996) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573321) (lf 9150539923744552026166) (lf 123709085573321) (lf 123709085573321)) (node (lf 2040053) (lf 7674701293364533772296) (lf 2040053) (lf 2040053))) (node (node (lf 12282175639) (lf 116559171977244) (lf 12282175639) (lf 12282175639)) (node (lf 93696104703966975552176150) (lf 1144001175226662940) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9150593986187708924056) (lf 122604942196748) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 1148553160883421374) (lf 9002776796880513089548) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 303139) (lf 1144014371850010678) (lf 303139) (lf 303139)) (node (lf 69823350956087) (lf 1008893184392413214) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925315) (lf 1071979317867429924) (lf 1925315) (lf 1925315)) (node (lf 3260711) (lf 765693304271880212) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1089541) (lf 3375457) (lf 1071946878650122276) (lf 1089541)) (node (lf 90068884532267569981440010) (lf 102266124582956) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912455598217) (lf 8265006130714777223212) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941733) (lf 7010393326728413020168) (lf 1941733) (lf 1941733))) (node (node (lf 13624500363) (lf 12214362166) (lf 1062946276330897456) (lf 13624500363)) (node (lf 61026049777679) (lf 6862945483724127797272) (lf 61026049777679) (lf 61026049777679)) (node (lf 134704470204565) (lf 9372062984415078187066) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783975) (lf 8781289767206029213708) (lf 17114783975) (lf 17114783975))) (node (node (lf 119307817394325) (lf 1116982328389730334) (lf 119307817394325) (lf 119307817394325)) (node (lf 31339772715033) (lf 1144008871808172060) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 1004396184921784334) (lf 1728715) (lf 1728715)) (node (lf 3318163) (lf 1098955282677432332) (lf 3318163) (lf 3318163))) (node (node (lf 11342749829) (lf 1116999922857476160) (lf 11342749829) (lf 11342749829)) (node (lf 140200686117051) (lf 9150512888952648220702) (lf 140200686117051) (lf 140200686117051)) (node (lf 15906709733) (lf 950356289807319082) (lf 15906709733) (lf 15906709733)) (node (lf 3162419) (lf 1062939682751217700) (lf 3162419) (lf 3162419)))) (node (node (node (lf 11074117765) (lf 3178861) (lf 855775192826708006) (lf 11074117765)) (node (lf 59926403964965) (lf 17046683694) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436432397) (lf 9371954890327439704108) (lf 5436432397) (lf 5436432397)) (node (lf 16040960209) (lf 6493992579054663139336) (lf 16040960209) (lf 16040960209))) (node (node (lf 9961448981879698046982) (lf 15033983072) (lf 8560145031993947045938) (lf 9961448981879698046982)) (node (lf 12953460909) (lf 837753097467314200) (lf 12953460909) (lf 12953460909)) (node (lf 1777815) (lf 1004380791356112904) (lf 1777815) (lf 1777815)) (node (lf 136905708339416) (lf 936836692819181580) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 12550627475) (lf 837764099630121004) (lf 12550627475) (lf 12550627475)) (node (lf 67624059232307) (lf 1008908577555300380) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810645) (lf 950357387842568212) (lf 1810645) (lf 1810645)) (node (lf 3178773) (lf 6493920524759159963662) (lf 3178773) (lf 3178773))) (node (node (lf 1035927981128999074) (lf 94568200896536) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356260913) (lf 7084369471799921393704) (lf 35738356260913) (lf 35738356260913)) (node (lf 16577798375) (lf 1071979318270083114) (lf 16577798375) (lf 16577798375)) (node (lf 3522875) (lf 96767761154096) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 3506553) (lf 7674638261661448142890) (lf 13356032135)) (node (lf 97318390292621) (lf 109964048269376) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929432590) (lf 1117015860944044078) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7852679219) (lf 792708304966385672) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182981046450943836164) (lf 878307490654584856) (lf 1044949469739221052) (lf 10182981046450943836164)) (node (lf 16443138197) (lf 7822320290746845429784) (lf 16443138197) (lf 16443138197)) (node (lf 6510288969) (lf 950373879711924232) (lf 6510288969) (lf 6510288969)) (node (lf 16779215084) (lf 6494001588452941152268) (lf 16779215084) (lf 16779215084))) (node (node (lf 105014166282383) (lf 102265520603182) (lf 105014166282383) (lf 105014166282383)) (node (lf 9224227823600260169882) (lf 6715371534432717832222) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843877) (lf 950350791846445092) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 855761998687174670) (lf 3522845) (lf 3522845))) (node (node (lf 26940786647049) (lf 12482723868) (lf 26940786647049) (lf 26940786647049)) (node (lf 1614019) (lf 9371846801737359360040) (lf 1614019) (lf 1614019)) (node (lf 13282196222757233557544) (lf 127557509644344) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3293509) (lf 1099005863165591656) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 801730897652367396) (lf 1335429)) (node (lf 1044931881915957412) (lf 11274666024) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 8486430125394151096454) (lf 9150404810258172526636) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 1071984268823871592) (lf 15906726091) (lf 15906726091))) (node (node (lf 1138699) (lf 1597468) (lf 1071950177185005610) (lf 1138699)) (node (lf 61026184060967) (lf 756688302966538264) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159329751240) (lf 7379562422871689527354) (lf 123159329751240) (lf 123159329751240)) (node (lf 2007269) (lf 8707800026287440527368) (lf 2007269) (lf 2007269))) (node (node (lf 12282224791) (lf 136350381572124) (lf 12282224791) (lf 12282224791)) (node (lf 135802505322675) (lf 864783491727163420) (lf 135802505322675) (lf 135802505322675)) (node (lf 1007699) (lf 950363984375562252) (lf 1007699) (lf 1007699)) (node (lf 8523620417) (lf 7231916387398939181068) (lf 8523620417) (lf 8523620417))) (node (node (lf 1351843) (lf 954870335869190202) (lf 1351843) (lf 1351843)) (node (lf 34638576148527) (lf 8264961087021922041886) (lf 34638576148527) (lf 34638576148527)) (node (lf 8929278100447367282850) (lf 116009617260582) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195179) (lf 9002776801278559600660) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630585349) (lf 3490145) (lf 6494019617145101828134) (lf 4630585349)) (node (lf 837764100167843978) (lf 116559775957036) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8560262142083443769540) (lf 7822320301741961707564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 639585917903945736) (lf 1957999) (lf 1957999))) (node (node (lf 1946263557) (lf 13087752250) (lf 936845484885508144) (lf 1946263557)) (node (lf 26941189365801) (lf 9150341748868272947224) (lf 26941189365801) (lf 26941189365801)) (node (lf 9002984002601856041108) (lf 9150512907644345892928) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2039929) (lf 6493920523659648335884) (lf 2039929) (lf 2039929))) (node (node (lf 972861642219094152) (lf 819747502097350696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 66524816023593) (lf 109955994992668) (lf 66524816023593) (lf 66524816023593)) (node (lf 1663131) (lf 122605076414478) (lf 1663131) (lf 1663131)) (node (lf 3178761) (lf 1044912086343712780) (lf 3178761) (lf 3178761))) (node (node (lf 8412490009117514285188) (lf 1144024269602144328) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 105015911309471) (lf 9371954882630858309662) (lf 105015911309471) (lf 105015911309471)) (node (lf 16443613413) (lf 122606955462698) (lf 16443613413) (lf 16443613413)) (node (lf 3408183) (lf 91270203015206) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221798021) (lf 3342701) (lf 882796790993616934) (lf 13221798021)) (node (lf 33538393350181) (lf 113261912113206) (lf 33538393350181) (lf 33538393350181)) (node (lf 7315529741) (lf 1008906378532012078) (lf 7315529741) (lf 7315529741)) (node (lf 16040730801) (lf 747672308692598792) (lf 16040730801) (lf 16040730801))) (node (node (lf 113259295359110) (lf 17046683683) (lf 114354578489400) (lf 113259295359110)) (node (lf 11289668611578869858322) (lf 8264961083723387158552) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1827015) (lf 1004392885984198664) (lf 1827015) (lf 1827015)) (node (lf 2089211) (lf 6125057699778824273932) (lf 2089211) (lf 2089211))) (node (node (lf 10478020865789331144716) (lf 900814494413422636) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 94905178124558541550665754) (lf 1008911876090232860) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778271) (lf 950367283447365652) (lf 778271) (lf 778271)) (node (lf 3293461) (lf 6494001589552452780046) (lf 3293461) (lf 3293461))) (node (node (lf 1384489) (lf 105563317338136) (lf 1384489) (lf 1384489)) (node (lf 4362592305) (lf 7084387486198430908456) (lf 4362592305) (lf 4362592305)) (node (lf 16040911047) (lf 122607358148656) (lf 16040911047) (lf 16040911047)) (node (lf 3277117) (lf 10737909816) (lf 3277117) (lf 3277117)))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 9002803834970951778346) (lf 9740205152082650513412)) (node (lf 130303739125901) (lf 136352327729216) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967695) (lf 8264979114614571089974) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056519836713138) (lf 801715504489578504) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295441557) (lf 1116982327987077144) (lf 1099005860212703292) (lf 14295441557)) (node (lf 16376021140) (lf 8265069170114444247064) (lf 16376021140) (lf 16376021140)) (node (lf 5973286937) (lf 1062965519663857672) (lf 5973286937) (lf 5973286937)) (node (lf 16376496348) (lf 8707610877302113878028) (lf 16376496348) (lf 16376496348))) (node (node (lf 8191210140627843104918) (lf 123158389325870) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221912093) (lf 9371702681051725103134) (lf 35738221912093) (lf 35738221912093)) (node (lf 876647) (lf 1004399484933111844) (lf 876647) (lf 876647)) (node (lf 3473695) (lf 1062927584633257998) (lf 3473695) (lf 3473695))) (node (node (lf 57727112224777) (lf 14227767324) (lf 57727112224777) (lf 57727112224777)) (node (lf 5704851525) (lf 9150593959243499175976) (lf 5704851525) (lf 5704851525)) (node (lf 136904835915977) (lf 130856849883192) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408201) (lf 747687701855387684) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1335431) (lf 3408215) (lf 1044925280483213348) (lf 1335431)) (node (lf 1044931881915941000) (lf 109962437656616) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 57729259970569) (lf 7600896322462261133356) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943787) (lf 5239505895649074839560) (lf 16040943787) (lf 16040943787))) (node (node (lf 9597722763) (lf 11275624488) (lf 8707718980185845383210) (lf 9597722763)) (node (lf 34637770743847) (lf 954846689523630104) (lf 34637770743847) (lf 34637770743847)) (node (lf 1728707) (lf 9371810782835944980538) (lf 1728707) (lf 1728707)) (node (lf 8121147447) (lf 720654015100207116) (lf 8121147447) (lf 8121147447))) (node (node (lf 31337759285257) (lf 878296495940796446) (lf 31337759285257) (lf 31337759285257)) (node (lf 855784546461073558) (lf 1008898681950502940) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 104576584825608356753915930) (lf 1071979316256817164) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 211114286383168) (lf 8781442889593360089100) (lf 211114286383168) (lf 211114286383168))) (node (node (lf 1351717) (lf 1116999922454822970) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 7822257243650597011486) (lf 69823216705583) (lf 69823216705583)) (node (lf 7047258181) (lf 1004407181648838694) (lf 7047258181) (lf 7047258181)) (node (lf 3522861) (lf 1062930883168141332) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483200005) (lf 3309923) (lf 792724797909237798) (lf 2483200005)) (node (lf 1053944578863022218) (lf 12214255662) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8560262142083443769480) (lf 7822347323339725979692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 13503516619794991923246) (lf 6272559592575707807752) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9463480452) (lf 13087801408) (lf 1098975073886765104) (lf 9463480452)) (node (lf 11215908654132681343016) (lf 6862963498122637312024) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 729111) (lf 9371954901322555981888) (lf 729111) (lf 729111)) (node (lf 8121032761) (lf 7231790286609372577804) (lf 8121032761) (lf 8121032761))) (node (node (lf 2080612379) (lf 878307491728326696) (lf 2080612379) (lf 2080612379)) (node (lf 11511308769138242404392) (lf 136347495284764) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510321749) (lf 1004407180038225934) (lf 6510321749) (lf 6510321749)) (node (lf 3195149) (lf 7231979437793722482700) (lf 3195149) (lf 3195149))) (node (node (lf 88859811120685952419553314) (lf 1144030866671910996) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 864796144299327646) (lf 7084324435803647606824) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443547813) (lf 1004407181917274154) (lf 16443547813) (lf 16443547813)) (node (lf 3211577) (lf 801734202898137130) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 1071947978161750054) (lf 2617368583)) (node (lf 59927477755949) (lf 139650191573046) (lf 59927477755949) (lf 59927477755949)) (node (lf 12249124497688330010636) (lf 1008908577555300398) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 15638077617) (lf 6494019600652427411464) (lf 15638077617) (lf 15638077617))) (node (node (lf 1543675923) (lf 734173610880778264) (lf 134148203708472) (lf 1543675923)) (node (lf 12550856883) (lf 7379535382582227583000) (lf 12550856883) (lf 12550856883)) (node (lf 1630359) (lf 950356287525617672) (lf 1630359) (lf 1630359)) (node (lf 17114816755) (lf 738667308461096972) (lf 17114816755) (lf 17114816755))) (node (node (lf 85837127663780156267462668) (lf 954870334929666092) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105015911211163) (lf 1008919572671741980) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826975) (lf 1071972719723921428) (lf 1826975) (lf 1826975)) (node (lf 3424537) (lf 8707610878401625505806) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241189) (lf 123155503644696) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362543153) (lf 7379562412976084877352) (lf 4362543153) (lf 4362543153)) (node (lf 9076870068535266164902) (lf 950373882530496562) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375425) (lf 134151156957240) (lf 3375425) (lf 3375425)))) (node (node (node (lf 92919001325703) (lf 3506559) (lf 8707664936990316838954) (lf 92919001325703)) (node (lf 130303739076749) (lf 136352864600136) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125297806) (lf 8265006136212335362102) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1675403390463279188) (lf 1044909887320424456) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 2080579607) (lf 92369915805724) (lf 2080579607) (lf 2080579607)) (node (lf 1499191) (lf 9371900836136794882072) (lf 1499191) (lf 1499191)) (node (lf 16711885013) (lf 116009215295500) (lf 16711885013) (lf 16711885013)) (node (lf 8523800687) (lf 765688906225369100) (lf 8523800687) (lf 8523800687))) (node (node (lf 123705863954585) (lf 878304194132918326) (lf 123705863954585) (lf 123705863954585)) (node (lf 1423172670715166748) (lf 7084324430306089467934) (lf 1423172670715166748) (lf 1423172670715166748)) (node (lf 106994141370981130044981282) (lf 122606552842276) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195173) (lf 87970862792724) (lf 3195173) (lf 3195173))) (node (node (lf 57728185999369) (lf 92369580261406) (lf 57728185999369) (lf 57728185999369)) (node (lf 954873085387358340) (lf 837764092583591980) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835899561) (lf 116011630624828) (lf 136904835899561) (lf 136904835899561)) (node (lf 3375437) (lf 6567806592340562624548) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 90119) (lf 3359055) (lf 8560054952304818077732) (lf 90119)) (node (lf 128104984289447) (lf 105563719991326) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302198343) (lf 1116987273641312300) (lf 5302198343) (lf 5302198343)) (node (lf 9150634525732254580904) (lf 129757338239036) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 110512261243017) (lf 3277185) (lf 1062942977796014122) (lf 110512261243017)) (node (lf 1062946280693858444) (lf 139651802185806) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 6510223439) (lf 7822347328837284118582) (lf 6510223439) (lf 6510223439)) (node (lf 2007283) (lf 1044909887320457224) (lf 2007283) (lf 2007283))) (node (node (lf 10268893331) (lf 105564055535644) (lf 10268893331) (lf 10268893331)) (node (lf 93694038668630720082395158) (lf 819741997224149020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16711885001) (lf 950356287794053132) (lf 16711885001) (lf 16711885001)) (node (lf 1148555360443678942) (lf 8560054939110678544396) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1008911880453079192) (lf 1008913531129298998) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 69823350956091) (lf 819741997224280094) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990887) (lf 1062965521542905892) (lf 1990887) (lf 1990887)) (node (lf 3162407) (lf 6494001592850987663380) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1335443) (lf 3440987) (lf 936838887815741476) (lf 1335443)) (node (lf 90068884532267570048622626) (lf 139649252048936) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 114912455614601) (lf 7379562415175108132908) (lf 114912455614601) (lf 114912455614601)) (node (lf 1639370194860933164) (lf 6493884492663606050824) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11476787339) (lf 548910) (lf 96761050234928) (lf 11476787339)) (node (lf 61026049810447) (lf 8264852997332330070040) (lf 61026049810447) (lf 61026049810447)) (node (lf 102762974726248130400632900) (lf 9150539925943575281722) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130743) (lf 639588116927201292) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330573028832560971784) (lf 954870333990141982) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558569) (lf 837764092583575580) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810587) (lf 950350790370050062) (lf 1810587) (lf 1810587)) (node (lf 3227907) (lf 855760899175546892) (lf 3227907) (lf 3227907))) (node (node (lf 10773348923200854310916) (lf 1008911880586788928) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823216607263) (lf 9371810767442782191646) (lf 69823216607263) (lf 69823216607263)) (node (lf 7852564549) (lf 1071972720931880998) (lf 7852564549) (lf 7852564549)) (node (lf 3260721) (lf 90170691354660) (lf 3260721) (lf 3260721)))) (node (node (node (lf 11074084997) (lf 3260777) (lf 801731997163995174) (lf 11074084997)) (node (lf 59926672416811) (lf 14227767342) (lf 59926672416811) (lf 59926672416811)) (node (lf 13893197963) (lf 9150539918246993887276) (lf 13893197963) (lf 13893197963)) (node (lf 17114718415) (lf 936836692550746120) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171471) (lf 14228676692) (lf 1044932977064640562) (lf 1171471)) (node (lf 1369129474381414440) (lf 8264916047727113371672) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1827033) (lf 9371954912317672259668) (lf 1827033) (lf 1827033)) (node (lf 136905708437736) (lf 87970325921804) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10671579283) (lf 107213926809644) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399019) (lf 1008906378532012060) (lf 34638710399019) (lf 34638710399019)) (node (lf 761885) (lf 950350790772703252) (lf 761885) (lf 761885)) (node (lf 3162383) (lf 9002893890470824935436) (lf 3162383) (lf 3162383))) (node (node (lf 127005875314855) (lf 10200776728) (lf 127005875314855) (lf 127005875314855)) (node (lf 1144019321196298398) (lf 1116985074618056744) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7449927719) (lf 1062965521945559082) (lf 7449927719) (lf 7449927719)) (node (lf 3359035) (lf 1062942981286101034) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3252619) (lf 792726996664057898) (lf 13355786375)) (node (lf 59927477723149) (lf 123157785346106) (lf 59927477723149) (lf 59927477723149)) (node (lf 100949364644900102929465414) (lf 1116998268757737518) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130857454665904) (lf 7674611221371986198536) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 46731190542357) (lf 878301993096364056) (lf 1044942872669356092) (lf 46731190542357)) (node (lf 8929061901273685835922) (lf 7822284261949826400280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5973385289) (lf 122604673794056) (lf 5973385289) (lf 5973385289)) (node (lf 16846332141) (lf 8707601870102859120652) (lf 16846332141) (lf 16846332141))) (node (node (lf 10551960982613777367054) (lf 1144008874291871788) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1126004372998078618) (lf 1144037459110920220) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1013431976714764496) (lf 14966587448) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440925) (lf 801718803024461838) (lf 3440925) (lf 3440925))) (node (node (lf 57728185999399) (lf 11543085084) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953452704) (lf 9371810772940340330536) (lf 12953452704) (lf 12953452704)) (node (lf 13282128667113555558440) (lf 14965768248) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3547567) (lf 129753110380604) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 792723698397610020) (lf 1106053)) (node (lf 128104447385737) (lf 136350046027806) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 7379517379178834346028) (lf 13490512007) (lf 13490512007)) (node (lf 7449960491) (lf 1004417078864248894) (lf 7449960491) (lf 7449960491))) (node (node (lf 7379454317793297612932) (lf 13087473688) (lf 936842186350624810) (lf 7379454317793297612932)) (node (lf 61026184060971) (lf 136354475212896) (lf 61026184060971) (lf 61026184060971)) (node (lf 14027448521) (lf 9371900852629469298742) (lf 14027448521) (lf 14027448521)) (node (lf 16712114405) (lf 8781505937789120135176) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546515) (lf 116561319460892) (lf 10671546515) (lf 10671546515)) (node (lf 93696104730989123407757334) (lf 92362064068636) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 761931) (lf 76971384471564) (lf 761931) (lf 761931)) (node (lf 9408965512754617893054) (lf 6567833600744187363340) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 319523) (lf 1144021519950659638) (lf 319523) (lf 319523)) (node (lf 35738356146207) (lf 1144001175226794014) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925283) (lf 950352991003951142) (lf 1925283) (lf 1925283)) (node (lf 3309863) (lf 765693304540315668) (lf 3309863) (lf 3309863)))) (node (node (node (lf 872488965) (lf 3408225) (lf 8707718976887310499876) (lf 872488965)) (node (lf 102815948431499) (lf 105564659515436) (lf 102815948431499) (lf 102815948431499)) (node (lf 128106595131529) (lf 9150449846254446313516) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 7231754255613330292744) (lf 15906676909) (lf 15906676909))) (node (node (lf 7453250302387237781643) (lf 13087719478) (lf 1098975073886732336) (lf 7453250302387237781643)) (node (lf 61027123585039) (lf 7084306412609045069848) (lf 61027123585039) (lf 61027123585039)) (node (lf 9003002018649834406084) (lf 7822320312737077985344) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783927) (lf 720657313635139596) (lf 17114783927) (lf 17114783927))) (node (node (lf 119307817394313) (lf 1144003926154002462) (lf 119307817394313) (lf 119307817394313)) (node (lf 66524279136297) (lf 100059182383132) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056403) (lf 792711605313208334) (lf 2056403) (lf 2056403)) (node (lf 3326211) (lf 855760899175579660) (lf 3326211) (lf 3326211))) (node (node (lf 15369314469) (lf 1144021520621748288) (lf 15369314469) (lf 15369314469)) (node (lf 106115691372703) (lf 8265096195010743402526) (lf 106115691372703) (lf 106115691372703)) (node (lf 16443580645) (lf 1004399485335765034) (lf 16443580645) (lf 16443580645)) (node (lf 3195187) (lf 765703206855852070) (lf 3195187) (lf 3195187)))) (node (node (node (lf 13221601413) (lf 3195245) (lf 1044926379994841126) (lf 13221601413)) (node (lf 33538124898317) (lf 102266795671606) (lf 33538124898317) (lf 33538124898317)) (node (lf 5033730061) (lf 9372062976718496792620) (lf 5033730061) (lf 5033730061)) (node (lf 16040960177) (lf 738665109706276872) (lf 16040960177) (lf 16040960177))) (node (node (lf 9961593097067773902854) (lf 16644333688) (lf 8707718984583891894322) (lf 9961593097067773902854)) (node (lf 12953460905) (lf 1008889885857529880) (lf 12953460905) (lf 12953460905)) (node (lf 1728711) (lf 950340894362599432) (lf 1728711) (lf 1728711)) (node (lf 136905574121688) (lf 1044923083876270092) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 12550627467) (lf 878304193461829676) (lf 12550627467) (lf 12550627467)) (node (lf 34638576115755) (lf 1116994970222805020) (lf 34638576115755) (lf 34638576115755)) (node (lf 794719) (lf 116008409301012) (lf 794719) (lf 794719)) (node (lf 3195157) (lf 87970460139534) (lf 3195157) (lf 3195157))) (node (node (lf 1035920284480454790) (lf 10200924184) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 4362592317) (lf 8264961092519480180776) (lf 4362592317) (lf 4362592317)) (node (lf 15638257863) (lf 1098994318964588586) (lf 15638257863) (lf 15638257863)) (node (lf 3178813) (lf 855780696961564720) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1122313) (lf 3539321) (lf 8560081977201117233194) (lf 1122313)) (node (lf 130304007577771) (lf 113262583201856) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644899552838074382) (lf 1144037459110920238) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577896691) (lf 792708305234821128) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981046451145187332) (lf 954870333587488792) (lf 1062963868517138492) (lf 10182981046451145187332)) (node (lf 16443023509) (lf 8265042148516679974936) (lf 16443023509) (lf 16443023509)) (node (lf 8120967257) (lf 1004417075240370184) (lf 8120967257) (lf 8120967257)) (node (lf 16779215068) (lf 747674507715854348) (lf 16779215068) (lf 16779215068))) (node (node (lf 105014032031887) (lf 107214866432046) (lf 105014032031887) (lf 105014032031887)) (node (lf 35738222026797) (lf 6862945487022662680606) (lf 35738222026797) (lf 35738222026797)) (node (lf 876645) (lf 1004393987374891044) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 882783596854083598) (lf 3359007) (lf 3359007))) (node (node (lf 57727649128485) (lf 12885426204) (lf 57727649128485) (lf 57727649128485)) (node (lf 1630403) (lf 8265096200508301541416) (lf 1630403) (lf 1630403)) (node (lf 16712016103) (lf 127558314950712) (lf 16712016103) (lf 16712016103)) (node (lf 3342661) (lf 6272640672762163413028) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 7010564478907416199204) (lf 1597573)) (node (lf 8560081976655523119240) (lf 100066832859176) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1646665) (lf 9371765739143089799212) (lf 1646665) (lf 1646665)) (node (lf 15906726059) (lf 1071984269629177960) (lf 15906726059) (lf 15906726059))) (node (node (lf 1006739467) (lf 10940039198) (lf 1098971775351881770) (lf 1006739467)) (node (lf 34637904994319) (lf 774702701744455704) (lf 34637904994319) (lf 34637904994319)) (node (lf 696403) (lf 7822284280641524072506) (lf 696403) (lf 696403)) (node (lf 2007253) (lf 8781587002582412951560) (lf 2007253) (lf 2007253))) (node (node (lf 12282159239) (lf 136352529055772) (lf 12282159239) (lf 12282159239)) (node (lf 100617327796375) (lf 900812289282998300) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007691) (lf 1004407179904008204) (lf 1007691) (lf 1007691)) (node (lf 8120967233) (lf 7674638245168773726220) (lf 8120967233) (lf 8120967233))) (node (node (lf 1368227) (lf 1008908582051905594) (lf 1368227) (lf 1368227)) (node (lf 34638576148511) (lf 9150404802561591132190) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876069) (lf 122606687027238) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 792714902036152340) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 765703200144965670) (lf 1409392645)) (node (lf 1053944578930204834) (lf 123156845821996) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7969930299079227113608) (lf 8265042159511796252716) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826438324303) (lf 7010402333927667777544) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 3020136461) (lf 12885426211) (lf 1044931877553012784) (lf 3020136461)) (node (lf 35737416622125) (lf 9371702677753190219800) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 8265096213702441074752) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131113) (lf 666609714423037964) (lf 8121131113) (lf 8121131113))) (node (node (lf 972865490711134344) (lf 878301994170105896) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 66524816023577) (lf 113254932529180) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056347) (lf 116008006680590) (lf 2056347) (lf 2056347)) (node (lf 3227913) (lf 1062926485121630220) (lf 3227913) (lf 3227913))) (node (node (lf 1368103) (lf 1117005968225271886) (lf 1368103) (lf 1368103)) (node (lf 140200551866551) (lf 9372062969021915398174) (lf 140200551866551) (lf 140200551866551)) (node (lf 15906676933) (lf 116009885728810) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 1044926383753330726) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1105927) (lf 3162479) (lf 936839987327369254) (lf 1105927)) (node (lf 26941055082509) (lf 116560447045686) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315431437) (lf 1116992771199516718) (lf 7315431437) (lf 7315431437)) (node (lf 15906709713) (lf 747672308961034248) (lf 15906709713) (lf 15906709713))) (node (node (lf 113260302033034) (lf 17046986878) (lf 127550328635448) (lf 113260302033034)) (node (lf 11289920815357227327522) (lf 9150404799263056248856) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 2023647) (lf 950350789967396872) (lf 2023647) (lf 2023647)) (node (lf 2056435) (lf 6272631652368769122316) (lf 2056435) (lf 2056435))) (node (node (lf 10478164980977407000588) (lf 900827139401121836) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 94905178124558541550600218) (lf 1116998268757737500) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 950373880517230612) (lf 1843423) (lf 1843423)) (node (lf 3326229) (lf 747675607227482126) (lf 3326229) (lf 3326229))) (node (node (lf 26940786663461) (lf 109961363914776) (lf 26940786663461) (lf 26940786663461)) (node (lf 35738222010417) (lf 8264979106917989695528) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040911015) (lf 1062972119417978928) (lf 16040911015) (lf 16040911015)) (node (lf 3309885) (lf 104464342564920) (lf 3309885) (lf 3309885)))) (node (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 801734196187250730) (lf 79791760605869319544422404)) (node (lf 97318390243469) (lf 139650862661696) (lf 97318390243469) (lf 97318390243469)) (node (lf 131405532717199) (lf 9150422830154240180278) (lf 131405532717199) (lf 131405532717199)) (node (lf 2007157) (lf 7674647250169005228040) (lf 2007157) (lf 2007157))) (node (node (lf 14295408773) (lf 1116999920173121560) (lf 1071986461069115452) (lf 14295408773)) (node (lf 134152365310100) (lf 9150512885654113337368) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120901657) (lf 1071972718918615048) (lf 8120901657) (lf 8120901657)) (node (lf 2089087) (lf 8781397853597086302220) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 136350381572142) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11658630518499585654812) (lf 774706000413687838) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 942183) (lf 116009483042852) (lf 942183) (lf 942183)) (node (lf 3490079) (lf 1071934784022216718) (lf 3490079) (lf 3490079))) (node (node (lf 31339370061833) (lf 15033171996) (lf 31339370061833) (lf 31339370061833)) (node (lf 5704818693) (lf 9371954888128416448552) (lf 5704818693) (lf 5704818693)) (node (lf 16712016101) (lf 134154579509304) (lf 16712016101) (lf 16712016101)) (node (lf 3424585) (lf 747687702123823140) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1597575) (lf 3424599) (lf 1062939679261130788) (lf 1597575)) (node (lf 1400875) (lf 113260972589096) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 7822257251347178405932) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846250155) (lf 5460866824533992112136) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 13087604776) (lf 9002866885365735079978) (lf 10403029131)) (node (lf 25841409253391) (lf 1008889885857382424) (lf 25841409253391) (lf 25841409253391)) (node (lf 1990867) (lf 8265042167208377647162) (lf 1990867) (lf 1990867)) (node (lf 8523800631) (lf 6051171644292049518604) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330428896601853558792) (lf 89620801241118) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1107989974220161190) (lf 1116985074618007580) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827037) (lf 950340894765252622) (lf 1827037) (lf 1827037)) (node (lf 3162371) (lf 9002803818478277361676) (lf 3162371) (lf 3162371))) (node (node (lf 10773096719422698307588) (lf 1144016570873266234) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 69823216705567) (lf 8264979101420431556638) (lf 69823216705567) (lf 69823216705567)) (node (lf 7047258149) (lf 950367284655325222) (lf 7047258149) (lf 7047258149)) (node (lf 3457327) (lf 8781505944386189901844) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4630683653) (lf 3342691) (lf 8560081975002093977638) (lf 4630683653)) (node (lf 1417261) (lf 12482723886) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443753096) (lf 8265069181109560524844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 17114718443) (lf 7674512142180183867400) (lf 17114718443) (lf 17114718443))) (node (node (lf 94567463469188) (lf 13422362691) (lf 7674728336952530599984) (lf 94567463469188)) (node (lf 11215908654132681343016) (lf 7084324427007554584600) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 581655) (lf 9371873840927309676616) (lf 581655) (lf 581655)) (node (lf 8120901689) (lf 738678309214519308) (lf 8120901689) (lf 8120901689))) (node (node (lf 1946378259) (lf 900827139132686376) (lf 1946378259) (lf 1946378259)) (node (lf 11511308769138242404376) (lf 139646432821276) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 794717) (lf 1044951121556996110) (lf 794717) (lf 794717)) (node (lf 3244301) (lf 8560145011103226118156) (lf 3244301) (lf 3244301))) (node (node (lf 88859811084653856798556166) (lf 1117015865977405536) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1144019871287689398) (lf 819747494782418984) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 15369543845) (lf 950367284923760682) (lf 15369543845) (lf 15369543845)) (node (lf 3227961) (lf 93469226237994) (lf 3227961) (lf 3227961)))) (node (node (node (lf 4765048839) (lf 3178869) (lf 1098969576328626214) (lf 4765048839)) (node (lf 59926672416781) (lf 105565599039546) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124504285802479628) (lf 1116994970222805038) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 130857723298000) (lf 6567806576947399835656) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 3422724115) (lf 878288798956634136) (lf 1044939574134423612) (lf 3422724115)) (node (lf 12282388627) (lf 8264979098121896673304) (lf 12282388627) (lf 12282388627)) (node (lf 2023575) (lf 950357387037261832) (lf 2023575) (lf 2023575)) (node (lf 17114816747) (lf 738667308729532428) (lf 17114816747) (lf 17114816747))) (node (node (lf 10478164998020038557708) (lf 1008900885470511148) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 138001528610987) (lf 1117005965339246620) (lf 138001528610987) (lf 138001528610987)) (node (lf 1843297) (lf 1098994317488193556) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 6494019603950962294798) (lf 3490073) (lf 3490073))) (node (node (lf 31339370061863) (lf 136349643374616) (lf 31339370061863) (lf 31339370061863)) (node (lf 11806208975238779568176) (lf 7600923341861002149928) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1908841) (lf 1044951123972915250) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 104464342564924) (lf 3408193) (lf 3408193)))) (node (node (node (lf 110511187370119) (lf 3539327) (lf 93462515351594) (lf 110511187370119)) (node (lf 792728653582860428) (lf 139651399532616) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8781650092566125265038) (lf 9150449851752004452406) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1675405039932047444) (lf 1098953083654176776) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 3691192343) (lf 100066497314844) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930803) (lf 9150593950447406153752) (lf 34638441930803) (lf 34638441930803)) (node (lf 14564368537) (lf 122606285062156) (lf 14564368537) (lf 14564368537)) (node (lf 8523735103) (lf 765688906493804556) (lf 8523735103) (lf 8523735103))) (node (node (lf 123708011454623) (lf 878307492667850806) (lf 123708011454623) (lf 123708011454623)) (node (lf 1564735) (lf 7379472335485979164702) (lf 1564735) (lf 1564735)) (node (lf 1892581) (lf 950363985986175012) (lf 1892581) (lf 1892581)) (node (lf 3227941) (lf 87970862825492) (lf 3227941) (lf 3227941))) (node (node (lf 97318121824421) (lf 94568603549726) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026930679425286276) (lf 864785690750468140) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016073) (lf 116012436029500) (lf 16712016073) (lf 16712016073)) (node (lf 3391821) (lf 765702100364902436) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155655) (lf 3408207) (lf 8707628904894762926116) (lf 155655)) (node (lf 128104447402121) (lf 109961766567966) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217785703672605851654) (lf 1144008871808188460) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925227) (lf 130856044576828) (lf 1925227) (lf 1925227))) (node (node (lf 756688309476966532) (lf 3342721) (lf 1098971775351849002) (lf 756688309476966532)) (node (lf 26941189349415) (lf 123159530176596) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412361) (lf 9371873831031705026614) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114405) (lf 1062924286098374664) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671562903) (lf 107215269134364) (lf 10671562903) (lf 10671562903)) (node (lf 93696104730989123407855654) (lf 1008893184392282140) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564270233) (lf 1004399483322499084) (lf 14564270233) (lf 14564270233)) (node (lf 1148555360443547838) (lf 8707628891700623392780) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123158188531870) (lf 1116992774085738550) (lf 123158188531870) (lf 123158188531870)) (node (lf 35738356211759) (lf 837756396002197534) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892547) (lf 1062972118612672548) (lf 1892547) (lf 1892547)) (node (lf 3211559) (lf 747678906030800916) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1597587) (lf 3539291) (lf 1044925280483246116) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 11543101484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013061) (lf 7600923344060025405484) (lf 119311039013061) (lf 119311039013061)) (node (lf 1941739) (lf 630578718380752904) (lf 1941739) (lf 1941739))) (node (node (lf 13624270987) (lf 1597486) (lf 855780690384846896) (lf 13624270987)) (node (lf 34637770711055) (lf 9150296712871999160344) (lf 34637770711055) (lf 34637770711055)) (node (lf 102762089264516544363790356) (lf 9150593969139103825978) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17114783987) (lf 7010402336126691033100) (lf 17114783987) (lf 17114783987))) (node (node (lf 88520954929289) (lf 1008895937332641822) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737953558553) (lf 1008900880973791260) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 1004393985898496014) (lf 2056415) (lf 2056415)) (node (lf 3252619) (lf 1044912086343680012) (lf 3252619) (lf 3252619))) (node (node (lf 11611218085) (lf 1008913531800387648) (lf 11611218085) (lf 11611218085)) (node (lf 106115691405495) (lf 9150485867354883948574) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852564517) (lf 1071979318001647654) (lf 7852564517) (lf 7852564517)) (node (lf 3309873) (lf 90170691387428) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 8560090982201348735014) (lf 13221568645)) (node (lf 33538124898341) (lf 15033172014) (lf 33538124898341) (lf 33538124898341)) (node (lf 1053955576127045770) (lf 9371900847131911159852) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1144045712696983758) (lf 1062937482117349384) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43432789794823) (lf 15033720928) (lf 1062947375842558002) (lf 43432789794823)) (node (lf 106114751766697) (lf 9150359763266782461976) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777863) (lf 9372063005305799114848) (lf 1777863) (lf 1777863)) (node (lf 136905708437720) (lf 87970325954572) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10671579275) (lf 819749701120606252) (lf 10671579275) (lf 10671579275)) (node (lf 33539064487979) (lf 1144014369366392860) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305045) (lf 950352989795991572) (lf 15101305045) (lf 15101305045)) (node (lf 3293455) (lf 8707908114877520871436) (lf 3293455) (lf 3293455))) (node (node (lf 127005875298439) (lf 86871619387416) (lf 127005875298439) (lf 127005875298439)) (node (lf 1581121) (lf 1144006672784932904) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1062972119015325738) (lf 6912794663) (lf 6912794663)) (node (lf 3391803) (lf 1098971778305130538) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208351879) (lf 3408249) (lf 792726996932493354) (lf 11208351879)) (node (lf 90673421238059478307651596) (lf 136351925076026) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100948774286038799349235726) (lf 1144019866924613678) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 129757943038128) (lf 8781415865796572561416) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10182728842672787832836) (lf 878304192119652376) (lf 1062957271447273532) (lf 10182728842672787832836)) (node (lf 12013838485) (lf 8265006119719660945432) (lf 12013838485) (lf 12013838485)) (node (lf 8120901717) (lf 950363984107126792) (lf 8120901717) (lf 8120901717)) (node (lf 16443613405) (lf 8781388846397831544844) (lf 16443613405) (lf 16443613405))) (node (node (lf 86441664369572064459407374) (lf 1144021519279570988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1126004372998013082) (lf 1144050653250650140) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1013431976714764448) (lf 14161281084) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473693) (lf 7010564466812788293646) (lf 3473693) (lf 3473693))) (node (node (lf 57727112241161) (lf 376860) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 8265042157312772997160) (lf 565315) (lf 565315)) (node (lf 108807751456828358694338600) (lf 116011227922488) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3195205) (lf 130852622024764) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 8560081973902582349860) (lf 1138821)) (node (lf 128104984289417) (lf 139648580960286) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503843527) (lf 7822239236948668891180) (lf 15503843527) (lf 15503843527)) (node (lf 16040960235) (lf 1071972722542493758) (lf 16040960235) (lf 16040960235))) (node (node (lf 900812294652502150) (lf 1335324) (lf 1044928579018129450) (lf 900812294652502150)) (node (lf 34637904994343) (lf 139653010145376) (lf 34637904994343) (lf 34637904994343)) (node (lf 15101206735) (lf 9150593966940080570422) (lf 15101206735) (lf 15101206735)) (node (lf 16712114389) (lf 7674728314962298044424) (lf 16712114389) (lf 16712114389))) (node (node (lf 12282159251) (lf 123156241842204) (lf 12282159251) (lf 12282159251)) (node (lf 93696104730988573316399126) (lf 819747494782369820) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1007709) (lf 116007872462860) (lf 1007709) (lf 1007709)) (node (lf 8523817057) (lf 792710503989641228) (lf 8523817057) (lf 8523817057))) (node (node (lf 352291) (lf 864793393975787578) (lf 352291) (lf 352291)) (node (lf 69823350956079) (lf 6863008537417445982238) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990851) (lf 1004396186532397094) (lf 1990851) (lf 1990851)) (node (lf 3326247) (lf 7010528441314304147476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1409359877) (lf 3440993) (lf 8707908128071660404772) (lf 1409359877)) (node (lf 129205167038635) (lf 109962706092076) (lf 129205167038635) (lf 129205167038635)) (node (lf 119311039013001) (lf 9371810775139363586092) (lf 119311039013001) (lf 119311039013001)) (node (lf 1941677) (lf 7674476113383164837896) (lf 1941677) (lf 1941677))) (node (node (lf 1155085) (lf 12483584058) (lf 855780690384879664) (lf 1155085)) (node (lf 91277957943850287122169870) (lf 7822176175558769311768) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117540287063797563540) (lf 9150485886046581620800) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577781943) (lf 6124985642184786214924) (lf 16577781943) (lf 16577781943))) (node (node (lf 720660063086346376) (lf 1144021518340046878) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 66524279136281) (lf 102258474074140) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728667) (lf 950357387439915022) (lf 1728667) (lf 1728667)) (node (lf 3350935) (lf 882782497342455820) (lf 3350935) (lf 3350935))) (node (node (lf 11611185285) (lf 927851487487967304) (lf 11611185285) (lf 11611185285)) (node (lf 140200686117047) (lf 9371900839435329765406) (lf 140200686117047) (lf 140200686117047)) (node (lf 15638241477) (lf 950357389318963242) (lf 15638241477) (lf 15638241477)) (node (lf 3227955) (lf 792724804620124198) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11074183301) (lf 3244397) (lf 1071947978161717286) (lf 11074183301)) (node (lf 59927477723179) (lf 105565330604086) (lf 59927477723179) (lf 59927477723179)) (node (lf 7315529797) (lf 837769590141796398) (lf 7315529797) (lf 7315529797)) (node (lf 16040927441) (lf 7674584199774221926408) (lf 16040927441) (lf 16040927441))) (node (node (lf 9961593105863866925062) (lf 16643981379) (lf 104457765879864) (lf 9961593105863866925062)) (node (lf 105564995944616) (lf 1116976278525034520) (lf 105564995944616) (lf 105564995944616)) (node (lf 2023635) (lf 116009215262728) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 1062937482385784844) (lf 2056315) (lf 2056315))) (node (node (lf 837756402512576650) (lf 864785697394393132) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94902964506261946789871642) (lf 1144016568389681180) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 778319) (lf 116008409333780) (lf 778319) (lf 778319)) (node (lf 3227925) (lf 87970460172302) (lf 3227925) (lf 3227925))) (node (node (lf 8486322021408760414342) (lf 100065759117336) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 35738356228145) (lf 9150404808059149271080) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638257831) (lf 116010288349232) (lf 15638257831) (lf 15638257831)) (node (lf 3195197) (lf 97867272749106) (lf 3195197) (lf 3195197)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 8707655929791062081578) (lf 40134926082057)) (node (lf 95119232770189) (lf 116561118134336) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858300559) (lf 1144050653250650158) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662515) (lf 7674638242969750470664) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268876947) (lf 1008895936929988632) (lf 1062977062656868412) (lf 10268876947)) (node (lf 11946721428) (lf 9150485864056349065240) (lf 11946721428) (lf 11946721428)) (node (lf 6510288921) (lf 1044951121154342920) (lf 6510288921) (lf 6510288921)) (node (lf 16779149532) (lf 747674507984289804) (lf 16779149532) (lf 16779149532))) (node (node (lf 105014031999119) (lf 105564055535662) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738222026781) (lf 7084306415907579953182) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 950352990869733412) (lf 942181) (lf 942181)) (node (lf 3408159) (lf 936826793187835918) (lf 3408159) (lf 3408159))) (node (node (lf 31338833158153) (lf 13422362652) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663171) (lf 9150539916047970631720) (lf 1663171) (lf 1663171)) (node (lf 15638257865) (lf 129756532932664) (lf 15638257865) (lf 15638257865)) (node (lf 3342663) (lf 6494001601647080685604) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1138823) (lf 3539285) (lf 8707664933691781955620) (lf 1138823)) (node (lf 1044928033423917192) (lf 102265856147496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 57729796874309) (lf 7084387488397454164012) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846282987) (lf 1099005866588143720) (lf 16846282987) (lf 16846282987))) (node (node (lf 2885787659) (lf 10603749406) (lf 7231979454286396899370) (lf 2885787659)) (node (lf 61027123601455) (lf 819738698689249304) (lf 61027123601455) (lf 61027123601455)) (node (lf 680003) (lf 8265006138411358617658) (lf 680003) (lf 680003)) (node (lf 2023543) (lf 9002947931467330224136) (lf 2023543) (lf 2023543))) (node (node (lf 1253401) (lf 139651063988252) (lf 1253401) (lf 1253401)) (node (lf 105015642742935) (lf 927833887449874460) (lf 105015642742935) (lf 105015642742935)) (node (lf 614427) (lf 1044951121422778380) (lf 614427) (lf 614427)) (node (lf 211114689232960) (lf 8560081960708442816524) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 1400995) (lf 1008913531397734458) (lf 1400995) (lf 1400995)) (node (lf 69823216705591) (lf 9371765731446508404766) (lf 69823216705591) (lf 69823216705591)) (node (lf 7315726437) (lf 116009617293350) (lf 7315726437) (lf 7315726437)) (node (lf 3309867) (lf 792714902304587796) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2483134469) (lf 3539297) (lf 7010528451209908797478) (lf 2483134469)) (node (lf 1053936882281627786) (lf 136350985551916) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8560226109437932765320) (lf 9150485875051465343020) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826438094895) (lf 7674485120582419595272) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 9887652997285959254020) (lf 12886237248) (lf 1062946276330930224) (lf 9887652997285959254020)) (node (lf 35737416622121) (lf 774702701878804504) (lf 35737416622121) (lf 35737416622121)) (node (lf 729159) (lf 9371900858127027437632) (lf 729159) (lf 729159)) (node (lf 8121131065) (lf 666609714691473420) (lf 8121131065) (lf 8121131065))) (node (node (lf 972865490711117960) (lf 837761900606865448) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 66524279021593) (lf 116553870065692) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956932425629850) (lf 122605076447246) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3293449) (lf 1071933684510588940) (lf 3293449) (lf 3293449))) (node (node (lf 30239724216359) (lf 1008922877850550356) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551866527) (lf 774711497971826728) (lf 140200551866527) (lf 140200551866527)) (node (lf 15906676901) (lf 122606955495466) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 1062940782262845478) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1044926379994873894) (lf 1006706695)) (node (lf 59926672416805) (lf 123157516910646) (lf 59926672416805) (lf 59926672416805)) (node (lf 12249124504285802479684) (lf 1144014369366392878) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 15906709681) (lf 7674593206973476683784) (lf 15906709681) (lf 15906709681))) (node (node (lf 113260302033030) (lf 17046683715) (lf 129749620326456) (lf 113260302033030)) (node (lf 11289920813158002606098) (lf 9371765728147973521432) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1826967) (lf 950352988990685192) (lf 1826967) (lf 1826967)) (node (lf 2056427) (lf 6493992581253686394892) (lf 2056427) (lf 2056427))) (node (node (lf 10478164998020038606868) (lf 927848737165393964) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 105015911276715) (lf 1144019866924613660) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827023) (lf 1044951121959649300) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 747675607495917582) (lf 3375385) (lf 3375385))) (node (node (lf 31338833174565) (lf 113259898847256) (lf 31338833174565) (lf 31338833174565)) (node (lf 4362575929) (lf 9150422822457658785832) (lf 4362575929) (lf 4362575929)) (node (lf 16577781927) (lf 116010422566962) (lf 16577781927) (lf 16577781927)) (node (lf 3326269) (lf 127554087092280) (lf 3326269) (lf 3326269)))) (node (node (node (lf 9740205152083657170950) (lf 3383707) (lf 7010564482205951082538) (lf 9740205152083657170950)) (node (lf 130304007577765) (lf 116561655005256) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297862) (lf 9371783759039157452854) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1675405039932162148) (lf 74770817679368) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 954846693886673028) (lf 1144021517937393688) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 134152365310100) (lf 8265096191712208519192) (lf 134152365310100) (lf 134152365310100)) (node (lf 15101272277) (lf 1071979315988381704) (lf 15101272277) (lf 15101272277)) (node (lf 8523833455) (lf 6494019602851450667020) (lf 8523833455) (lf 8523833455))) (node (node (lf 8191210140077751713934) (lf 139648916504622) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1423172670715281452) (lf 6715389548831227346974) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 942187) (lf 122606552809508) (lf 942187) (lf 942187)) (node (lf 3522847) (lf 8781713106670514438158) (lf 3522847) (lf 3522847))) (node (node (lf 57728186064937) (lf 16643981340) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 9372062974519473537064) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 116011227922492) (lf 15638241481) (lf 15638241481)) (node (lf 3457353) (lf 8560036937906308562980) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204363) (lf 3539287) (lf 1098968476816965668) (lf 1204363)) (node (lf 32438747504683) (lf 116559507521576) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877828) (lf 8264979109117012951084) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15772246187) (lf 720652915320127496) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 11544059948) (lf 8781532978078582079530) (lf 11476770955)) (node (lf 61026049810471) (lf 1116976278524887064) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728659) (lf 9371846811632964010042) (lf 1728659) (lf 1728659)) (node (lf 16712130803) (lf 6124958620587021942796) (lf 16712130803) (lf 16712130803))) (node (node (lf 10330573011789929414664) (lf 878304192522305566) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1107989974220161174) (lf 1144006672784883740) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810643) (lf 122606285078542) (lf 1810643) (lf 1810643)) (node (lf 3187075) (lf 801717703512834060) (lf 3187075) (lf 3187075))) (node (node (lf 10773348923201055662114) (lf 1144021520219095098) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 34638307647519) (lf 9150422816960100646942) (lf 34638307647519) (lf 34638307647519)) (node (lf 7852630117) (lf 1044951123167608870) (lf 7852630117) (lf 7852630117)) (node (lf 3178801) (lf 747687708834709540) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630814725) (lf 3178857) (lf 8707655927592038826022) (lf 4630814725)) (node (lf 26941055131685) (lf 12885426222) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663051) (lf 9150512896649229615148) (lf 1663051) (lf 1663051)) (node (lf 16040943823) (lf 765699906710355976) (lf 16040943823) (lf 16040943823))) (node (node (lf 11543879818) (lf 13423370312) (lf 9003056039848619868208) (lf 11543879818)) (node (lf 1369121227842879528) (lf 7379472332187444281368) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 974871) (lf 9371900862525073948744) (lf 974871) (lf 974871)) (node (lf 113643491687329514818043960) (lf 747685508469276684) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1946378251) (lf 1008913530189774888) (lf 1946378251) (lf 1946378251)) (node (lf 11511308769138242289688) (lf 837769590141796380) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 6510321693) (lf 1044957718626762766) (lf 6510321693) (lf 6510321693)) (node (lf 3260685) (lf 8707718963693170966540) (lf 3260685) (lf 3260685))) (node (node (lf 88859811120682653817520134) (lf 1144037463741677664) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9371810785588751548574) (lf 837761893560336424) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1892455) (lf 950373881993625642) (lf 1892455) (lf 1892455)) (node (lf 3277113) (lf 93469226270762) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9597689991) (lf 3195253) (lf 8560172046994641551398) (lf 9597689991)) (node (lf 33538124849165) (lf 109963645616186) (lf 33538124849165) (lf 33538124849165)) (node (lf 12249124504285802430476) (lf 1144016568389681198) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 130857723297968) (lf 765686707470549000) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 12013707411) (lf 774708756306296856) (lf 1062953972912341052) (lf 12013707411)) (node (lf 16308953267) (lf 9150422813661565763608) (lf 16308953267) (lf 16308953267)) (node (lf 9076798002143725928598) (lf 116007603994632) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816699) (lf 7010501415318493364236) (lf 17114816699) (lf 17114816699))) (node (node (lf 1302559) (lf 1008913530458210348) (lf 1302559) (lf 1302559)) (node (lf 138001260109995) (lf 1008922871206674460) (lf 138001260109995) (lf 138001260109995)) (node (lf 12986944728738600517712) (lf 122606553661476) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 765690006005432334) (lf 3522841) (lf 3522841))) (node (node (lf 26940786663433) (lf 139648178307096) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115691323553) (lf 7822284270745919422504) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500509225) (lf 1062965522482430002) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440961) (lf 107762877497404) (lf 3440961) (lf 3440961)))) (node (node (node (lf 110512261111943) (lf 3178881) (lf 855777391849963562) (lf 110512261111943)) (node (lf 1062946280693907620) (lf 116562057658446) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8781650092016033906830) (lf 7822320307239519846454) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114419) (lf 855758700152324104) (lf 16712114419) (lf 16712114419))) (node (node (lf 2080563219) (lf 107214597963804) (lf 2080563219) (lf 2080563219)) (node (lf 31339772796967) (lf 9371954879332323426328) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 950349690724188172) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 7010528436916257636364) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123708011454617) (lf 954863187500105782) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356244535) (lf 8264916051025648255006) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925349) (lf 1004407181514620964) (lf 1925349) (lf 1925349)) (node (lf 3260709) (lf 882793497827508244) (lf 3260709) (lf 3260709))) (node (node (lf 92919941079177) (lf 10603577374) (lf 92919941079177) (lf 92919941079177)) (node (lf 8412670170696942895236) (lf 927836086473179180) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16712016041) (lf 127557509644348) (lf 16712016041) (lf 16712016041)) (node (lf 3440973) (lf 765702100633337892) (lf 3440973) (lf 3440973)))))))
set_option maxRecDepth 524288 in
private def p33671 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7f48a085b1086e457c73c8e910d7216542be914b1cca45d4747803d07ce064c0e581cd00aa019c71b809922da45bc74583111cea0374335800b0cf245a438e516d85f6454c71e85bb1d2e03ac0b781fd228216c421b915f1cf23a4435c859522ea0de4745831122d9452e0fe819322e606cc2be857f229545d60fe80eb0326063c0c88e651cea45cc0d9857d0afe072c16d8234a2e7003400781cd0b0608da8b8c1fd01d6064c1a0916f1cca08d4119857f001e06ca8b7c3451d050de6075816f03fa064c1bc800f002e06cc2be81cc86f30de402580baa2db39d433591310cf21eac8b4c86f10b944fe89f837686f338bc8a98e3d01d605bc0fe91411d1e45a474b84a30b4a39e474183c9228605441bc87d10e4e218433e86b90cae3a428b4c16f03fa454c71e80eb1cf2064c2dd81b3001e012c1748e2f1cea3a0c0a880dd06860bf41e482d30f561c7c3e6837504ca09347498e6522b7185411b416f82de3a0a898c0dd05a510f614d91311cc905be0b78e8b22b63a5c21e834322b30ba473a443d81d6395c0b791691cca454c71e916d1c5e05448b78e5701d639e40b78e8b0602456c74b85bb031a454c71e8193001e02940d98e3703a6082c174805b1d2239d421e80dd22b145be0c98e8b226208dc30a8e9304ca2c82898c2a9054e44c28b6ce5701d639e40b78e8b0602456c74b85bb031a454c71e81930096027c0d981d304160ba47488e750b86037416987ad0e461e1c0dd82a922d708dc30d8e94a2d303ac73c816f1d160f2472b830122b63a5c2dd818d22a638f40c9829b068a4594717804b0366074c10582e91d2239d42e180dd037645668ac82d2a2cb054404b824d06ea44fe1118579a2aa1f320b7d15b1d2e45947418e9302de3994127860b1cae06348a98e3d1cf20ba473a80dd05fe0d1c16987af0e4e1e5489f822882df456c74b91650b76395c0c691531c7a03ac73c819322d206cc0e9820b05d23a4473a80dd05fe05bc04980a5013e38dc717805b006a10f43c387230e421eb4005857905ad05be71e8e7501ba170c0c68ceb19da08dc119858b0c3e186c1a0835b1d2a0b4c3d687230f0e06ec21e82ab00aa38dc01480e109b605bc23b80d8a2d33a4c025805322cf453471751659d06456c74b85bb1cae454c71e80eb1cf2064c32b864d1d223a3474a81e50d7645947328615046e003c052809f036638dc71782cd02a20aac5985165a2b63a5c72b818d22a638f473c82e91cea037417f834705a60cec3d5886f0f71458e5fe82cd176d456e72b80eb0326456c748820b0b6245040d9804b0cae450a39cd1550e71456e73c86b90b3207942e1915b0bc545861f580530b7a0ff28afc4a109463a3c8aec3eb00a616f41ff515b9cf21ae42cc91531c7a2104391885f0cfa12842518e8f0ea70fac02985bd08011cae3958752a28738bc8a18e8ea2ab21bc3c8515381d6064c02791551d2616dc0d9820b05ce0bb47488e751d2e16648a951598f0e455e43887aca2ab013c0758e790326455471782e705da3a0c73a8e97032219ac2cf9153036615f42bf85b11d221ae433b885d0e3e1e143d591511cae455c16a8341068e399404f8238a2af0bec0e551518322079417f9150a2a719ac0c891531cf145560758e7905ce0bb473a8e97032219ac2cf914d2282454e0e981fd0416395c74882ff0d7219dc42e871f0f0a1eac8a8c43d229f001c16b514d88aa3a3a8a5c1cd228f005c11b514582d60602075d1451d1e16f413b8e931d0609d471782691cca06bc04b860b047a451c71e80eb1cea0ba4675914a8e8320a43a0514b87d60ff420084f92293152c25840eb806a05441f58097031e0d1c06e82290f221c7c3a580eb094210028a3c60b031e0b9c1768e791cea3a5c1a3859f0cd608a43c887950e3e1c9c3e6885d0f5e0ddc33b832905a9451613a8e2f04ee450e22a8e92a283064c02985bd036544fe04b8e2f04ea024c89ec04b017944ee1ef8e44a2730bfc73c5137909e44d6432877ca267187c055823890731c9c41c857aa26338dc74a912f814a44b630d8236a257063c02d829d037944a643b876c81af13043b888691039035606a801701ad2aa61998329066a2aa2746ce8307ae39e273ec0590b8606f2733c6bb0d6a39f271cc6430b2538d60528615047538c671a8e311c720a847334e31855a0a8c7184e359cc238d41528e8ca24f17543078646a24b15542b187050a6211da891c241068e2fea3fbc85b0fed448672b8e6f050e399288fc5550a02159a884c5572211447604f826b0171446e1ab82e50b1208ea1acc58904690c4e338819906260b941ab83590159446630e82368dc70da4370c6e30dc2164a086c10d02ee051c014511787aa0ce221ec5c3037d10de21e84c7086d186630c86170a6d445628381328bd721cc40845e98bd615ac2f45113902621a43b251118a7e05542af910f8ec621cc416510d88821162885c44508fd4426204847ca20f1b7c38451058db21bc2728ce511cd6079473851038c3608ea1b1c76d10ee1d5a09bc775106a21ea097c137099604ba1b0c3630a6a0d820a2c60b0c490436086814502ed44068808b4b06da2c9a880c36f06e6307a318c553027643ea314c6290c62164a87fc14902e543f60428438a1f70e24050c10302c1027604e80a10a6d43e60c782a3068a089287bc18b0341) (ReplayFast.packedGroup 6 0x395c732818f0e62000c0e985730aea089c3c987950e461c9c73c87870f5e0bfc8a781b8a2731e543c4912a8dd7000c0d3809306b203ac8908e65031e1cc473786eb0682088c3c8871f0f9a39e474183d506ed448e17391391ce91bae00180eb06b2448410c8e831cf20d647328731000603ac73791231cea0ba474b86b70bfe30121acc0eb1cde39e41ac866187aa3a0a1acd1770e6203ac73781930dd63a2c1ac8e570cc2005c0528e37144e28b414c8e950c36175411a83a703a119861ac8e57000608048bb80eb032608dc30a861b0cc10d663758e8b22ee39e40c9917d05fe39d41ab82330dd63a2c73c917d05fe39d41ab82fb22ee064c00f835905c945f68bb873101d639bc8be80a51c6e0a44513517d8dd63a2c8bb873101d639bc0c98233046e186c74a829317fa0e9c5fc516b80ce08dc2c181d08dd745dc39880eb1cde1bac0528e37052a289a375d16b0e3e1e143758e790006074c0758e6f0c2a186c74a8661052e080472b818d060217140dd516ba2ee1cc400181d301d639bc0c9879f22fa0af414b916aa2fb1cc400181d301d639bc0528e37052a0aea8bcc29705791bae3759177834e000a8b3c18d05fe0b528a1c86f0f3e0aea390c7210015214e43287d08f5705ac7224731847a03ac73781931d060964120825b1c5e3994749809f22b51bae0c982368cf717042f145958cf20b0a2b8c4f90961000e0758e6f0326000c11e85710366012c71782591d0515c6001823d01d639bc2db8e9304ba09147178e6500960b6604f80c0858321bc3d541cf8e621d7a001c0031cf103a637585230de5000e74181cf1d2e03ac73783d5000638bc16080e90ada15c42d28e8f228209c47328853012e089c3c8871f0f9a0b6471e82e70b290b667178e8302a20dea074c2c10b6e000c71780eb1cde3a0c1ea81cf1d2e16548a182d904e20b9c73288531c7a063c04b815106f61f343e8871f0e4e1e4443082270aee03a433d5143800638bc0758e6f1d060f540e78e9700a6013c7478e3d02a2128c1bd87d10e4e2184675c6b70cf916560e78e750b2a0b6402782f28b2b064416080eb1cde3a0c1ea82711cca214c2ca42c1800603ac7378e8307aa073c74b819319d633b4749859f228606c48b383eb00a60b04140840122c2128427c917705ce39d4335867b10c21c9c3e8837706820d0c8be8e8b1cae45e42b781cd06320c5c8c0c06b09bd0b068b3805307d603ac7378e8307aa073c74b8e93228606c42cf840122c2128427c917705ce39d4335867b10be1c8c3d082c0a2ef33ac8a451679d26000c8b3515f8d6e19da3f4c7e922b3215c4315143800645048a1400381d639bc74183d500960b641378e6510a6063c0018e3d05ce39d42cac3470b2a15e62bc83768007012c16c81cf1d2e06c400180e98942128c747800987d61002001c0eb1cde3a0c1ea804b05b209ec0e78e971d26167c1378e650c16063c42991590c4a212c427871f0e4e1e443a78861044e19f40018009066e03a28acc1cf1d2e3a4c2cf860b01d639bc3e7c625057a45fc42642d981d6064c0d985b10b6e199a0e7ce83039e45641378e2f05b2457c0758e6f05da0ba471e8e791cea054401a83d5032203741ba87cd0f9e1f4438f87230e4e1eac3d0874f22620af419580e6a2bf0d0416c80eb039e45641378e6f03264604052910304763a542c191831cae06342e282e91cf239d41ea81dd22ee457a8c1c0670399460671780eb1cde38dc04a82ed1c7a39e40a8803507aa02dc160873b8e7645fe43887a085b3073c0758e6f03260b641a0917d1cae45e40e6801700ce440c71b82991d2945f60758e6f03260a4c148917b9d2a38dc0529102a2f303ac73781930b06175411d8e95014a0a6471b517785f60bfc8bace570adf07240e580170b0608ea16cc1cf22b209bc71780eb1cde064c17682e91c7a39e473a8151006a0f540c880dd06ea1f343e787d10e3e1c8c39387ab10821d3c89882d901ce0bec17f856f0aea0cac1978e570bc645c60e5916d8b9e3a428acc1cf0b7603ac737819303660bb4174800f009638f473c8e751c5e05441ea819122b20dd43e6871f22e61eac72b82ff226145660c983410465073e2dd80eb1cde064c732818f10a6073c0d982ed05d2012c71e8e791cea3a0c71783d5068e45920e7c8531cca063c0758e6f032645b4741828122b2012c2ca87910f2a0bb4174871f0e4e38f473c8e750f3e1ebc1ea9131057a0bec17f81f71cae3a442e780bb002e073a8acd1591cc945b67328e8322da45661a39158a2db09ec7178e8310a639940c780eb1cde0bb471e8e7907aa4592429ce6501d639bc890828b10a6019c71b48539cca03ac737819322420a340e685d51d291cbe3978852a2bf457c15e516990de1e128afc7a303761e263938788907b15ec397883c8c23184430985368b2b08f407585951cdd454e7328e6f22420a241888e8a8e3b0af433cc78510de1e7a2cac595044a38bc305827b1d25165604b824304450de63c3816f90e21e4a075c0eb032605bc0fe914b1cca0de47458595036600340e483111cea19e41a38e828cf303ac0b7914b1cca07f41bc8e8b032616540d9800d039a175474a860d03920c4473a804b1c5e025c17d917522a638f489887af1d061c9c126879504510de60b7917522e20de22cad1531c7a16ec74b80eb02de)) (q (ReplayFast.packedGroup 6 0x168c01b81a50efa21943e8877b10e21eec0cc8e8d0d6e0ddc19f833d0682074c0eb82fb22e9161613c8e6505d6453213cc2c9047a3a0c73c80031c9e09e472b81d708021dec43887bb0f56045c2c2829f1d2a0f5c19f86bb0ca23a422c2c0031c9e39e40eb86611d1a44ec5e042799cf2000c7278e83047a06640c582790b0a07c474885cf22da462c71b8e8b01320a8489f45858f56045c11e84010ef21dec43788710f221eec67581990006393c0c587ad0396006403385850baa0b9471b8e950682026430682a5045509e60018e4f1d0608f40c581d308021de4437879104f217543988e951c6e38f630682a50132089a13cc7ab022e3a0c0e9823d1cf2000c72784010ef621c43dd8ceb0ef221bc3c882051d2206640c581d10032019c71b80990cd20d04114860b1d261aec13c466980060664172866f05f2399c3344ceb9cf20bec188833907923a2a3d5c1991c8a395c71e916d1d22019c8a28ceb1cca08f473c80031c9e3a0c39881d105f60c4474583c923211cc603387ad228a10043bc886f0f2216140e285d51d2a18343988e8b2326007c3d551938332000c727818b05ca0d0411480930f551eb68a284010ef221bc3c88199039a07242ea83110f5945b62e782052305451673c81990006393c0e981f122da073271ece451cae33ac7328e37228a0a841528e8b1d2a1754164918a84f308f473c84010efa21943e883d704f238bc1bd837702a20d043348e3ca28b33ac7328099047a000c727818b228a10043bc886f0f22089c305860d1d26193474a44018006393c0c58400a28b39e40018e4f1d06391472b8ceb1cca08f40c581d303e23a442e7918b1d1644fe1e48345227d39166758e65047a39e40018e4f03ae19847228e37224b016c14e818b224a06f42b58573033e45dc8c7512583161e143c3886f10e21de43c9819f0ada463a330c0031c9e075c11e818b1d160c0474181c110de1de4200c19f0cc206742d18e9708023a4a722d13b228a391287cc4c7099244923e9c8570fa519a606f81990006393c17286690cde3a5c2d390f90cc146460c5859d0d76067c19d877b10e21eea8c7c099053a089a8a7c29f0b8a453a8c6ce8d06ed462e0cc8311039546262a384b099d733ac8a6c26b1c5e3a0c71e8151047a09b474980031c9e062c2d180371d0606943be88650fa23a341bd4ceb847a09b4749826b1c5e0bac74b914d19d5446e0cc831105ca446c2c2801703a133ae06f80031c9e062c2d180371cf206943bf885710c603dc2508ceaa29b01448a65187a2be3a5a8c2c0a5046d45f62a586ec83831e143c881c08f571eac0685177a2aa1de28b7c00d01a11fae41487eaa2cf000c727825f1d05454e8b48778a287097c12382611c5e3994749809f0c2a450a0e0c29b068a08941118573000a07028a1c26b047110362068028a1f31dfc42b88630ced210e1f384a307ed1f3637a83bc8f5f06642c1858903a2006417247ad9d2a3a2c398c60d21f11c9e3bd8723a2fe0af238fc15106b103ae0cc80eb0d9b005c00f81d10b0a0b92075c1990d9a074400c806705ca38dc2c4828b01d51b362c185d504763a541468e64880316cc0018e4f005600fc01d8e8f1c7a0fac25584008cc3062c2d3819e8af318243124359812a02da110c77d10ca1f441bb40eb84763992001c003034e15e473c83591cca03ac737866104420a2438f8e8b22a63a0c1ea87228cc33a0c0758e6f1cf20f5433085790ae615b400182011d2239e439881d301d639bc15e87a30e4e1aec42185e28af3000c33082011d22450c2e08e951d061eb43d782e91d161f3418883410e3e15e2362c6c509921b328a1ce83000619841008e911cf21cc40e980eb1cde0f543d682e91d2e166435c87af1d160c4438f82bd0bc61e8c891c86510851f3633083110e3e000c73c82011d223a5c35c87310326175460281d100320b9433886c48e3f19841ac8e6501d639bc0c9871e8f5f0d6473280eb1cde0a248b785788f5b03ac7378e7907aa0d647328e75068e15e414487231d1515e60758e6f0af239e2391c003035a06ac330820106b2399439880eb1cde064c146828b1d2a38dc2ea806703a20c6439186670e62253433085d5000606b41008e911cf2064c30785930d76308434086c48e470e9c4a886e3029705340a580288e3f0a341458e951c6e1754375c06703a10f2e0c7834507964592330c35901d6448472b8e65031e1cc400181d31cf21ebc3308e7505fe06ec3c387230f261eb4741834722ce15dc112466181d639e4737866122ee1ebc375835901d6448472b8e650e62000c0e98e8303560b9c71e91231d26182c8a7871f0f9a46141bd5123800603ac10c86491d2a03ac7378359224239e400191230e62074c7328e570f5e18348a1914f831e1e143c881bd000a089a891c0eb07b639ba3d7c003034e000c0d58e832246000c0758e570ae639e41ac91211cca063c39881d31cde0f543d78227000a1c740dc47af81d639bc73c83d52246000c72b8359224239940c781d30f221e4c38f87230f721e1c19d81b9000a1ebc73a82e90d6e3a5a891c35901d644842b986eb1cca063c39891230e3e1e44113809722f9448e73c8e571d06448c71e86eb0f9a453c8c2c15122fb02e4717457987aa0d64732818f0e6215e4112514f81d639bc1ea873106f51ebe1ac80eb2242) (ReplayFast.packedGroup 6 0x3ec1cc9144a28f451c3b6519f8dba1b6c2c9519d893a1b6c339519b854a42e2386c5590dbe0edc3865199893212c28cbc1031d191f863f08bb702c512b624c84ac906720d4419519582820dbc0ab519382ae463643187588f0b04ec07d878502c1462e1b18120812303ec746408f811e003404851878da645fe2a486ec99d717d4675514f8d42156433f86870da6453a717c0e5092a38ba8bdc2db06c145d635091718ab21b4c383516785b60d928a7c705229b18f43208592a28f21dc41551458eda05828a1c55b075a44fe08981729ccf13a424a8e66a27720cc896c8350fc1449635291218a0a17f4365444d889a146a43ac87710e9446e35281131d2f0b6c18f4e958766044c87f4e93876a0f3a71bc5551c6d3a46204843a9d1b154c1c1814302c13a2e4088e7990e61fca737c8691025399e25481211ccb204443987589caf1b7c3508e4f8ab20eac3834e45902221cc3b74e378a02214a717c4a919db204c434876502ad33ae35085590bda164c36e863d0e09305e2ac86d30d422eee38286410c7a1b1c5dcc67f0d0e164a5dbc8350ee9218e439876290a715242b347cd8eda21dc3ed479382161ab418f4791827618c43c2c1570efb1db443b87608e63152c27d84b08e4f1a84347872389f61b1a375c4ef0abd068601f81a08d9b027c896458d8bb2175c26f43cf8dbe0d7e3568706852b166435a85e284f316342c18063039904363be8865109e1892075c6fd0c71030e07586cd04f239e40018e4f018639bc0f4810d22421dec43887a107b60af2086c35f1c6e03ac72b810d0d9a09e43bc886f10aa1e1473c80031c9e030c73781e90332062c14a80a51d1608ec88186071d2a0a4c2e286eb037618e41e382fb0f990d7e0758e57021a1b3413c877910de1e1473c80031c9e030c73781e90332062c148912500b639940de85c51d2a440c04f8e2f07b60d7a075c10d0d9a09e43bf885710c61de44378791018639bc73c81990006393c0c583cf1d160c4407587af0cd21c8c11d8e371cca026471e82271d2a15b42bb85d503a20064172866f230d1c8e033858504360722366c0c31cde000c72782531d050d7e73c80031c9e030c73781e906bd100630a809f04e608e21e7ce79018639bc1e780031c9e07a414a84011cc90a5673c80c31cde0f3c0018e4f03d20a54366809f1c5e0d7e12a835e8d9b043473c80031c9e030c73781e903321b32375c10d1cf2000c72780c31cde07a40cc80a50d9b08cc11e835e8cc345fc3bd4295821a030c7378199052e0a548bd410d9cf2000c72780c31cde0d040868e8b079e3a0c129822104f116162e786ea880308fc144835f8e4e09e218ac7230f2509e673c80031c9e030c73781e9080104361a083571cf2000c7278e83018639bc732823f07aa07a41af40c38006393c0618e2f006e0c540c5810d0682459c0ce877d10ca1f448c68e82821b06647418731062a10043bc886f0ef621c442087850d9a39944298e950ca216140cc8e830e620c54746810d04f2000c10b913b177516160cc8e830e620c54200877910de1dec43888410f0a1b3473288531d2a043418885850cc1214e0868791062a39e40cc80031c9e062c306914f1c7a395c71b83110b0a019c0e88e910b7e16743d5c6bb0bc51b3618a810d04f206640018e4f031608cc11a801f014a162430d82e5223638dc74a82fb1cae0aac02d81b88cd3066436646619d2217540e880190cd10c560868e790006393c0eb81f11cae1614748410d821a459c71780c384f202fe05f800f0185043608682db06290f26429877c862b0c541e481d3021a000c72787ab1c5e00dc33047ab8f560f240e9810d06823a2c13c8e790006393c0c5911d01723994049809b1c6e0a845fc822306021e5472b8865040a1df4748859d033d1eae18a83c903a604340158661878e0d040018e4f031606741108e8287930c541e3810d06821eac741835f8442100218ace8b04f239e40cc80031c9e0c541af8e830792302c5dd83010cc11eb628481328f5739e40cc80031c9e075c330c1f122e2395a1afc2db02190c560868e8b04f239e418a8e5706020b6c73c83d118150c560e982050006393c748859d062a3994086827905b60d0474581990006393c0c5835f03a2175474a860d054608943ca88650efa067a1afce8b1cf2019c71b82a117fa0f247414315821a3a2c13c8e79033233b41af8e8307920b6c60583011cae2ff41d08c2f03823a5438682ad0bae1eaa0e0c5d50c36451c0e8410d9d1609e473c8199000633b433081c1042e3a0c1e48731059a305c4a883451cca08d41198bfd0f5e005c00780a507320c540868b7a887b185411a41c183a6081472b8e83033209e421e8e790602000c727818b0e6210043bc886f0f0a07040dd8e650b8a3a5430d82348cc33a2c13c8e790332000c72787ad03ae07c43308e571d2239948b68e3705423a0c398834517f51eb6745827903321eb47328e830e620d145dc47ad9d1609e40cc80031c9e1eb41198235013e185471782631d251eb613c8199176e08cc11a843d002e160c0e68e568cc309e473c81990006198472747ab8dd638da330c1d7046a395c2c186608e63000c8a18e4e8cc308cc00b81cc8b0b066418885cf040a072a13cc2791cca08f41368e9304d638bc3d581170cc2161474b46618006393c0c58e791d06))) (q (q (ReplayFast.packedGroup 6 0x312e56391e71889303e2a18c0d81ca399a408c3630a92184c4084c0b90c61f72600c60f23a9204651b83630a92474c40884f1145d20461b185030a9215542b2881106c6123c51b83630a92474c0928a2d0aaa04ec2a9815f142228e45188a2f1d26101451482cf2412289c06a90fb0d36040c0648d2d01ad20465168711146d1f863f083dc897315540c0856686c7049436c8a11097220446058363158a0cc407d8c0123f61db2600c13b0aa618c40b08c11072230b46254363981612e41b184e309de3ebc5614363897220441b18c2d0e26259434582db05e20bcc02781b30b6e03a21b1ca11024a12e44088c0b02be061436c868b0e260d8c90085590d421c1455e84fb1802303c4ad8959181948066238faf8a96184a1b1c1251022302c389813b09722844345815f030a154c36c92110ab21a84900870506fa2af42828363064a43ec081876d10ee1d5c8e888df11c22adc606c2b7036e3eba1b1c553181a2ae4037833101f60d8c09152118276154c5648c15066203ec072918b21f5302e25c8509181625744af92038d1647c28ffc5090d8d302e25c8c0b102147ce3528c2b8d161b1a614c19305e1302e284868b0e261b1c350896712ca47c255ec6a10d8d253e4ad8959229d20464a78c2b09720494508868b0c2603a42a58c2909c647cc55e881106561b1460585ab05b62ff61788bfd05e512e65088125027628b425c8c490666154c3888c4b0ab23a4c6018c11071a06dc87d869b02061e4e3b891b106191ca600588290e510ed61da8792897347fc29f8125145a04ec2a986d91422480c62685591d26304c19290fb0712040c3b6877110ee21a441587b5180a06dc186869709721c142af8645090a30fa901c713145912c634a84b0a3ff1c5451651f58b56164a8d1c0fb0241456e1c68bf8985f192407440a18aa60e8c0504c2d8ab23a4a613c6d912a1309624a80e309512ff602781b29233154c1cf80a0905f10248d148118a9630a424a853f0276154c07d80e523fe1d643ad887310d21d8c408882f02aa129c22886ea824b246409289fc92a319d437641258a92184c092480590ee20123aec2cf0eba429a309c6d90d161bb2092c125029228443098333064a304c1d9880d8db2459a3d8c71114711d76901838f070e3052309ca11024a483c90482cf0c25027604e91dc8c27152450891d3011e10fe7358a2f00de272a1e7c19722b504962aa83cf185a1524280894f12a2052436c868b087e1ba208ec1250976047221fc6c70d8a133c351869f0b5614dc3098592879f05242a485550db228449078abd09ea0cdc3d8875d185e1c1c38483cf099213742678633181615940bb853701fa120423980c5087e47fc613875f0a9e11a43f2880c90d70e848f7475d8f62483c55e833709ea052436c836517fa21ac41a875d23fe03f48fa4bfd8d321524376867523a61afc2ef8c248f63483c55e833709ea0df41db83b3185e302c5fe869901fa06dc18687b110ee1d5c8ff520f8a9247662aa817b23b1483607e81b7240a0c348ed87daa41714642878156a4130adc513514989324522903c4bb09720c32902c2b7070e0f72901cbf90716301a8fec711189544be38a90418e2631327a9c4cb09ba1b1a5ddc6a30bda1b0a5bdd0331ea60a948204919a3fa15648978b7b16fe2eec0c28e9316ee2dec508891b1232156436c8b75056e06dc38a8b810d421c147d7d14f0c8203a40e5864d1f5d1e4e16d87929777246c48c85590db21c545c086a10a122eea897c6d9076e05241b28367033244bc51692051422304419285592406300a902ca2d0db20edc0a48365033244bc1b3871514221b649008c13064a15646029203870e06dc82581c1220d48062ac86a10e0d47fe090812301c603940378c29184a15c624c854b0d2a15c2897c6ad225e1c328feca3923fa28b28a4c689229147f63898a34a3f721dc3ab868b0dda152c62191f989d247428fbd05908a63bba258c4990a9612c28fac2db181547ce284868b23e5394681e81fb1ca147ce4a7895123e303a4363862b0c4e46aa398c68b0e6147be0db830ca3db1234884479d90b61e721b1c36302c144be36f83b5029247ac8978366a3d7156c089814902ed47a62a586f0863b03c4014431b8636137418e51e78a8603948f2c0fb1ccd478e3569170a393148c29283649d2b156c74a4813892a150c07291950eca21a440991c8a3c315548ec513f8a4a147489f47c7876a3a5a3d9c5590da61ab41d7870686a70c241a987b310e61f1a8efc49507e612928eec0410179476e43b87b0a3b3140c2b351d7880a206643b88190981475635386ab0b25474e2aa849109fe15923f1c7e50fc521e643c880b90b6202a8bec69522f947460728120a39f155442951cd81fa0cbc8e5c4950a860394090875910e620448e4c3f3094d471e31591c58d261ba287fc55b076e43fa258c0f30961470e16d82f2a383127429b51bf8d4a1b1a8dec5f52372164a8ddd1b90b261b54376444d8eda1dbc43b88730ec2203c4118155089a129a8dcc6270dae1ba28dbc55b075243fa398c4990e61462624c91888eef1f943bb51b58a6a1bb28d9c771061246c643487b4a35f20bc8d6c8690eb546ae35191a98d3e164a8d3c549234b1b64376486190ca21828d1c64508ed46862ac83b102e614d438351458a9a050c2af882b10ee) (ReplayFast.packedGroup 6 0x21c442f47e790e21f9a3a6c8710e991dee438877a903b21c4426480190b620023f7c8690fdd206e439881a8ffb21cc3fe47d990ee20723e2c8770f89101e3ec840690531f6444348278fb22162412c7d910911fb63ec87ec8e8f20a43a3473790521cda411c85711091efe42b87be8ea3215c3a8482190de21523a2c86f0e8915ee41d857a8a37209c28d481f904a146a40ec8210a35206e411851a8983207c26047ef903a1302396c81b0981101e3f7840680171cb400547258e4a002a885c5c3037f06340df5107820605862a98160a20713bc2afc54d0abd43ee2a990fa9a5b142469648538ab2214a2c2c1950b0938f60c78e3ca17b065c8c25041832a460a366c1970d9938d60cb8e349f5f065c88c4e938ab2441a73cc557221539d60cb910287f30fac1fc43ff87d60ffa339c49d0ce5038624f80e08367064c0d941d1832a0742119c197046515a62aa85688acf15542b345658aaa15920e6c1950399072e0ca81ca839306540e444b5893212d2257c499095d12ce24c84b2888f0fbc22343fb87d60fea1fec3eb07f911e62ab847888270fb4209423b832e08ea624c197046908e60cb8238846f065c11b447b8aae11ea23bc55708ed11f62ab847c88ff155c23f47058ab21c12384c5590e11310e0618e7485cb066417241718ab605c20b9c55b02e505d62ad81748e0f1564383470b8ab21c2a61ec3b323d530de353919c8803065c2004c2f832a45b260fc19722653076134914a98371b1c3628bbb0d3e46f236dc6dd0db619046758c1997721b120bbc55b02ed300e1be84868817102c26f46eb81fa13bc2a68123235e1baa55fc505157717f4361495b8082021a4acc3b9227d255634886832299254e369835e928b189c8ea48e18b961812379c62b0d261bca46fc3b302260c7a3f0c405221a108473c87fc8eeb042c099475f9d16107a3adc17b1d29121e2a980fb02c110fe2a180e52329108e36b86d50b25049651681251422108c3ad84c50992142427d85010a0a1f8421f86d30e0a19143af833111c22afc5618ab715821a2c15b84870d8a17d4328864f07e60fe485e475f88461d6c270850909f628b42808a11024a14143f0843f0da6132426287050ebe284427084fb0a0a142436984c9098a1c1429f836f0c7a19040a0877511be20423fac8690fe9129e24a80e5232a444c25348df8cea2ee44ac8e2f11bd204661786c48fc330d460f8c43158a1d8e03783310fc110fe21f83310e262b2221fc43f0e26254a3adc4230ec61d6a3bac8e112b625144aa47638d4230aa3aec62b232d1d6e3ad8faf08451d6e3ad8775145a2844211875d23e6272c5178a2909e601bc2a280fd0fc2048c5198759229221cc071876323291dd60928a2a8ebb0c9419891f315711d6e2118a2d14221d6c19291f314511d6e0928a2d08461d6c3ae476d8eea44b41ee475d94220f048f992090eb91d6e516812508461d6c90791f31422300c15b83bd0eb91d6e3898a38887f1c4c6114423945a04945088423098a13243ad86d30e0e0df421f84ff0a0e13e4749876d1d2614fc38a8ac718423114602836f01ca0adc8ca87f998160f7221fca11024a28b4211875b2426204421f8a108ebf191455d8c19183a306c03780e5080a047424183f30ebe10843f287f890231b4c26484c50e0a191431984e10a0613f461a8c49188630f42ef854f080a120c22083f308ca204420f475b8eb613fc3da476b8fca1daa3adc75b225e485c90a84f71d26254c3888ac7186e25146224953959230e4623894580de1f862a180e5023a46348ca475b8a061ed2211ca2d024a28442118e9323fa1fc482086d30eb61db660f9101189205043f0835f12891d6e82086d31d26153438a8ac7184213bc0a0836f0eb6254c5c083830ed91d6e1b786d306be304c90280fd0fbe21a43ad91d122fa311225cc549097147f65088a2d084610fe7498a11011e4824167843ea2b701bc5174945958a300c60883810d364832211ca2d024a2844211904122b6484c3f88c1f220205043f0833318911f863f88c1f16fe0e0c36985590fc225128cbc6270b251db69088c050eda0adc43b87db07b9456e907921aa0831ed43f8c54923a51ed63da904118911ed638a91fc884728bc90c8559145a0494508921b0a921594907848f13fa28dc09d855309020ccc2ef84f1243a1a5c356915b084628a487d876d10ee1f6c1ee836f1455108e5158a31145210148cb81030eda1dc443b88690fe21ed421181df0619456e1c4915aa43b1b4c2ac87050c9e194c90490a8a43728b49098a348fc3154c3228c03187a0adc06487e0a43328b43d88a36a42f30843888c22a42b47f462452138e2a28da908cb81180a30fc0648162a40b30146099201864a48128fdc6a123cf14246154faf8bfa312a696c6a50d95312e34586c492a7156432289458e0a1c2435683ba9287188c37744b189fa12c21afc55b07720d7a408c8050fe10d8e24a84a6824b0d8c2a48613142228b44088e93024a0d8c2a4855502be1b648e984b9099213dc69689430dda1bbc33a86850d26312c7d787050c92193485485df12aa254c8a649439d261b6415b86ed0cea1a143498faf0e0a250c4a2914c9f5f2b248f38c469a5b0d8c092815f0a92204425c8a11145a34b4749c33306622b1a696c36309ee15244088125145a1b6437686750e22)) (q (ReplayFast.packedGroup 6 0x48295ac6990d363232958c00f046d498e07d8b94a39b123c2b4427384e60f3a8d4c2c7050945961178592980705bc3d04b7d8812123421d444d889a28ca560c68b0a02306a1e5c4850795113622689ca92a3123c560444d945a498c0be89e5089a27f43f8854909d24b0c95a895122ca300a4a8c675234a28ac07d922d0ee21adc8d691f8889b1fc4274817d12a246a45be854901f64b2c33a91a5089a1adc8fc8757225248b40508c08889b13a422651a982fa27f42a4920912a24b2c33a86c50caa03a24a8c7f10a9213a40be91a912a22df65bb8b81239a2df24a8c0fb12a146a635992b0980746a4601516589d203942a180fb22b64592965c0e50a8613a4254880f2252028451452c987460e945fc5263a4c6272a963c525101b0e9c40652c58bda1b128d4c2cd14212eee2828abf177646a2954d14724f5498e4f28a2d2552498c51a92c5255d11362a880e50a8612545c08c2102761b44226922ca58b4a740c15263946a498c957c70f146d498e931868b14521b142ff8a11065647e43ab91db1452216451352a993ca28b495492af25871ecc51c52af81ca150c9578182a5830ec41f052af913e22849318a39255e399c1d891710cea495c07452a9945a060c9548a38a57f05541b184510abd4af628285fd08651b6e35087070db61c2a95dc5cf03a1300e09d80e50a8612a4407912918060f8295cc00f01114ade28091f2a56b04ec27480e50a8628dc95986750952203c8948487074a289a959c501237d4816272920492a303942a192af1472399c3698950a4ef152493b52b18a92227c4508a37147249de280927690af029442b52af94520cbc51b52ad874e0f82955c5ab01d14aa61d89174a54f0eb40a48c3d05b60d841b280a51f5d4a9630d8236a547150440d52a18a921b641d392710dde0f8494fc6590ac94a761d6929b8d160f84943d28701d14a6692b8662a52f45c438486a724ae453494ac69301d14a4e564870f158d4a463878c22a51f30143878c06a51b027c11b528b96521c3c5955289a3b61d5a4adc06312b54a1e32b86c4a50b495c941d14d0e094a0632683e0a4ff0fbc29b527d859a0f82618c645186149ee29d855ea4f3191423b52778da61a843828abd0d961bbc343867f0b9249aa93ac3f321c549ce2e485ad0b2549c626584c9074e3a5a937c149101949b62d9926b8c1e164a934cc1d06c1499e36f83648c07180c3655265875e467c383522d828648b2931c0fd1451028609d80a0a4c304ec0b0525f8826137a8fec4a523fa117a92ec541221a47f4252525b8c560ff292cc40908ed145628a845ca47b14ec271848907e648f292bc62b1289495622087d8a4a71a7c3395251809a0fea927c4dd026149362ff8c4aa49716e41ff52498a1217fc365524780ce0742001c4170bba106c0015245a28e157a921c6d324831a84382523f898e136c0994831901620c291dd23b095148f61b1923b8bd620b42af5239872a050c88352378a92489a91ac86302a948ce36c86eea35f46bc897523181fa0cbc8fc522f877205ca916c39d090d48ae26e8172a45317fc3625165a2ca12a2913c4ff0acd458e0e286af0bb522168b18884a44b1174911c8010ecd17ee36286030bf60ff2910c3b7243f1b7c383521d90161dca612c6751849486e732811ca4331aa416f8672a42f110c31f8476a42b20744204e8b829205da16ece8b0949043e08782dca42747543824619808202f400b808888eb186423a8446a3772eec8dd5211880a119a001c0030435483604d80c090e3045443852098a021592232c87908c948161f9836308ae47f640088148ebf15041f9875f06c5446627b91ce9cfb39f4344854b223139f63448e7c877b05c40a483bc85bb0b7407051eb8a9215a28e8d0f7237b1984162519d8882119a8cbce8b084146462ea81d0a31f12d48b082f886970d2c3ec51858da61c228c1c3f306c5214642885788af71ca42bd40c38186000c17851738d5a1c1a8b6c405226545ae2d783fca2cb399408f514b8a8e13dc2b251498c8a45163698704a27f2554382513388821192898c2e704020c82897c53f220544b616d831aa23313ec36284ad233217ec7175111895a466407a83fc9cfb180c3624e3989b21b2a717c05107f9221e2118704910b188c32f41ab835a06ac00447258e4a1cf243bc40908651bae19586ea90e7019426f4871821e00a2437c45708ca20143fd486b8c1e38e23c2c5530f0921a62a18e2e90cb07c48c8485f831e459242dc54d2221216634e886a879713bc8a240eb8b8203aa144c28907950c4e00f8312905f123441741a18b52068221ec195087915be0cb856e90af065c8b545798b2e15e242ac197087921360c6918e8383065c0e04849832244c241ac1e71cf91f960cb9172846b065411a41638aa6058a0dcc18d03710b5e0c882d685ab064416a42d383220b4a0dec18d037906ee0c681ba844f063c1134223831e088a114c18f045108960c782248457063c11543f787ce0fda0cfc18b033d06960c581a488cf153c23344a9892a12a2252c4950949059e2a9816682cb154c0b246ff8aa21bfa236c54f08d911ae2a7846a88cb153c23244698a9e11a20d1c18b034506760c5819c8f371f943cd47cb8fca1f2a3b4c8350ed11c9643287248e9f21943a7473590ca1cd23dec8650f791c8643887209077) (q (ReplayFast.packedGroup 6 0x49ee271927aa6db0b6c1b4536b8a4e14743775369904a1e3a9b3c48514394d961458c0398060aea9b1c5d520814d8601b819c96f31424365430787360e945bc4305860e12fc182535f85e212ac177535d806243da9adc06b00ce11e29acc61504da42f299dc09726754d5e01b90f6a6ab45841fe804704354d4e2159160a677183414682bf1807300c113467980b6170c14882bf0cf206f28fec097050e089a865c4dd0e0a1c1c2ea831703a1430e0209318a0f313ec2a586890959411e321840f08ed405621685af008e0ffa7fdc4e523f93fc625b84bd0abe451c0b04f218d36177c35f4ef39e22403413190b69db3312411d809f050925e602385af085a0ff24a5c26f227924c60db83a1209503063d986d322e21a9c4a589312006160401180270b16005499d86ef24fa0f8416580c1036608dc98682e51e4222824b5c98511e2244460689b6928313d42a180e50952205c0e79231115924de2a5800892631b4c38489310ca20f82498c931126e065c0c9801300420b1c05d827c926f065c0c98013004206644a580bd1db2227a499c013004202e2498c94b208e065c0cc8361032606544988ef31ff6404c80a8ff1053625e44b54931832e06641b087b3126624dc4989175128206644a586bb218524c61c989309de7411c0ca819903b63bca823c19703320d840ca9047218a432c83c8345053625aa9a8c5b50b7203a28b7d16f01754d3e9a7908f204e08fc85a534fa69e09041299004a69f403c123906ca69b4d348138f3304aa42d29a6d34d1e2e094c771534d84be0964807534b8c8a124c3335349865a06dc7765075859602fa801d33122e2495c94a4ed99db2400c83a825f1df1400e12382491e3d3b667fd9013049a3b62770cee1204a09247984ee1849a091c7704f03a11a3c0c12f9002a68f0be499ac0df05c94cc68b893238d4e1b4c8a68708a5034a049918efd04963b72991c25126454a0679a902904924242821d043049a097c80350439e0e091c772503781760a0a779c1f1208525e680a83451ff52536007801f01ed0066006801901ed252e369870925021b4c99982d122e21a9c38486ef01d24724349897912964ccc36986ef0f6645c4384894d01d20b448e4869326624cd481b4979a6661b4c37787b322e21c244a680e905a2472434980bf26624d047799327206e0d341a189792122098c1f081fd1ffd3bce99986d30dde1ecc8b88709129a03a416891c90d2602fc9988ef3266b49f44bc4ef39de63ba41278eeea06f4cd481b8343206925e635581ca929b1b4c99982d122e21a9c38487b3129a0c0c99d86ef01d2472434993310c7a25e41a1834d017e4d1c77e8193145202d447f91d4a68f02fc1a683431dfa42447ff826314514d160ed81e1201905a60b480a301a14d0e011801501814cc60cb861b266208e24a6d33305a21b4c38487b326761bbc8e49017017e4d049a18a2905fe433a4a5c94b129a45329a1ca2905fe28ac1a3907ea6834d049a1909b049a3cfa9a1c24f04ca3bfa9a0d0df21120944796533f8252021a99ec01b003a475299dc6d325021c2299cc045266f16dc0d95335868e0d34828533385960f82998c02323a948ee271923aa65f1aec791532d8d7641f284cd099069a0d0c8475099a1ba0d1c84c532b82f205ca954c4e325514ca60bf91cea64f02d44f553259d82091c75e532384c63ffa7cac0e51f294c864318152a63f443c0ac497992f225ec8a6407b80f600a280bc61b18913c8698f9017049609247905017a02e094476c531fa0f63fec1318ef8a48f004c00a91d482b7151405a815a82bb1754923415382a614440ae46918a9618ac34886e8a63b11a4286855ea6371c2438586ab233d2df63008b7ca633026c05d5317813e02ea98ac66708e6197a89fc6ef227e1bb2185c18d03220c2a22ec45d10594c4e1b08365029a08da91ad2350edd4c4631486eea61f05240c1530d8a4614941b3530b888a00a2984c3a108cb18dc202844108ca1bfa983c4230ddd44fe3699257227d4c1604d80d2a35f46bc8fc5303891a19143324e4f8dbe393a980c5e525ff20943c152fd8c0219920bac14902e9136e26584db08714bee3878aa0a5f30ea40ba52bf89c614fc3b7912910c617ac41592bea5ef179403992f58e6e211a979c04101754bc631786eea5df1b641b2526381fa498a8c5c0e509d204ec8c54aeb89ce13c4575522b81fa03ec58251a1a456159c26484cb234148ae2928523076248ac1d88706a5db15442a78a84a3af153c8eb47f58fea1ad420f4c0d8a8603f460652eb8276121a974c62f01d14b9e0648f60a3fb15041f991fca317040c8c59106a5cb18bc14252e398b61c3c62f52dda5ba4b94971906704be3bda972c23f04aa094c77e52e3848e092478852dda5ba403476b824d1ff14b7696e8ed504b23ffa970c23f04ae094c84852df848e092c85b52dd8486090476e5073a1763c741269072a5b74b6c96e83a507362e3a96ecb85073a313a96dd2d9072e0e8c5c352d9873e0e4c1d08ba0a3cb14ec8f252ab89da4aaa96bc62f04fd4b5607d918b090d4b4e0288008a5a3040c07e8aa6a557139c27a8af69987150425445cb8b9a172c26f4af995f213bc66145ad8792108a22ec7fd08b90f262d692aa86f7067c1e4837aa59f18bc05e52cd8ab615641e252cb8d321a6c52d52c381fa) (ReplayFast.packedGroup 6 0x14a62948b6d1b6e094c6b84b6d848237b2294cdd31ae6091c6d640bd801a005c05e44d79b42135c12982611ba9135e6b9825b1b0d0c1e02682df8b6a0022110cc9b192e1c3c64c41358a52149c09a822106fa0d9c5c682cd044214a4293813506fa0d9c5bb93992722065426a84d7063e0b7c1838b6d1702332c5c18db31ae207bc6e381f119b2370c13c85ab276d2e0e294852706fa0d9c5b682a11706018c0e685cf17f60d1451e4bfb9bca38040f88d7a9707334c5c1824719ca07bc6f24b839af6093c32b8d86970308842948527026a0df41b38b6d275a2ddc9cc84d509ae0c7c183851d16ea0ba45c08d9503652e06025804517022e0c5fd81fb1bca09346854bfb999209346724b839a3209347004b8199b2370c0fd8db296ef15642ad92db22ce32cc96c839918ed0d2e2ab855b001a003c06c4221844204d41a5936d07be155c2ad80d51a3d0d2e2ab855b01aa34ea110c34b026a4eb45bb822117020a946dd8d2b26d92e066e58e09053a0934123824f1b4e346c6c58e1903fa4f4a5bbc4d5098a30ac2aa937b14921c3c523434b826a4eb451380c50aae13542ac84c504420d2c1528d271b662ddc3658dc30d7630fc31b8c4c96ef173c1028b75039a28446b8806303de33621a5cdcb053a369c1a58b75040a362c67b8a1096eb173c0fe85b1036600340e6434b9be6155c26a855b098a385436586bb187e03245c042218c9a4daa09acd5f275a149c09a936b26b218543268c49262608dc1a08cf105c2005c0078023013e0d2c5ba8d7f1bf234ec7088d1504be2ddc1558d9b0392074c1104b778c9a38442ab8bff08c619647064b75a75a4dac3268615189204d4293931305c208dc00780230696027c9ac830716ea2ddc691825f19f12dde9b5864d275a185411b809f189204d4293931305c2003c011834b060e2dd45c182ad16ed2e0e68d825f1b150d2e2db834b041606ca5bac64d26b234dc7048b7516ef1bf49bd4b75855a0a9c70493751b310c1e9d685590ab60c1c5ba8c0725920e746788bfa860f4eb42ac855b19fa2e0c5bb8cf1060d33f69d68559074a0e641cf8c2319e23052659c5590ab6459c96c92db172d2dde2ac855b17062dd41d08b7689a718dc659434b8c2a065c26984d5183a16dc2ed859284e708cc624800f27a104d609a83df273d04d69b58273183a4eb409a8d5f10aa185411b8017013e07241d38d6484e7149c28e86ef275a04d41398615046e003c6b69337275a33f450842738a3a027c13993e0826b04d41668d68826b15642ad8135059a0d2a09ac203026a0c441ab92cc826b135c2628135275a149c177936b0c2a08dc007801f22fa03da9f0c5270ddd359667e8a2c9abf357c6b253df813e09ca9eec199032e0da26e3cdc71b6e092c7024dc7848e09846e353db8c42164a41ac18d10694f660318086a7af160c11b52ffa5fe178a9eac1970472162c0144ded847e35ea6d0ce051ba6095c6bd4d958b6e1bc26b6c657266e36546b68d8303ae36826b6c1e503e235b26cacd951bda076c6bb53d380964cda9e8c57f03654f3e0268008a79b027c11953cb8b624f2602581b29ad315642ad8c1d06970d2c1e14d5f878e4e7a67eccfd1abe097c6b44d078b9e072a680d3c71a0e34441298d00a78f4f1c6b982591af54f1e12a825f1ba54f163898bf2890f050c24353c38b620834670c0450365334e6698ce11aed4f063c0873700e1338667081f31bd94efe03993bd8e6e1e0299dc24326751c7e01a871ea77710c404553b98d0a164a9c0c9f713f2363e38789f49ac72d4c5aa870f16ad319e305822698bf0ac432f434b89aa135c191832106964db25d2cc6318ce1c3c6324b8d8ab2156c5c69381174a317a69fc5d5039534ce3a087d4821f03bc0874d2b87be358a67bc1d31be607c40f78e15276233da665c1d31a66348c0f881ef1a7e4ec46654d279a4e0aac14f8d2a9a4f349c1528d8ea733135426b8322a717019c0e45381a7022e369c58b8ca70315642ad8c5f17320e9464d4c5f8ab2156c633939919e2317c5c4838b1709317e1c883a318a12e362ac855b171a317c1c88b86971b15642ad8383070a2e328b3c5590ab64b6c5c6938118ad33c6294852722cd334e66981fb03de360a669ccf103e2334a9dbc5cf27394ed603181cca767018c0e453b180c64ebe2e781cca75b149c28e92f0844308849b053ab8e1e2c6a9bfc05700e12dae5b58b73073e2f425b5c3a507422daa5b6c55926fe2db41d2839917b12db62ac855b16e60e6c5b653a985d21bb29d3c2ff161d0f068a99384869715642ad835707810d261a4834aa74b13ac65653a38b4e19ac33b53a187220e2c1c28b8ea73f15542ad81869acb35a41eb8d64a73b073400e8592a7372c6c3898b1ea73315642ad8c5917120e746335397943228843898a24a72b01649be4ba587320e6c5d253938baa07329c8c5570ab603529c7c30103754e363bd87a1057d4e2e2ac855b071e0e341c08ba0a71301640df53878c1a089a980c59d0b824c040cf538580b60aac9be536d8ab2156c9b683c2a707018c0145381872a317a9bfc5590ab62efc5e3839d16d14df62e281bca6db4db41e0537b8ab2292a9bcc60d18054b6e2ac855b25b51f3e2b585730f9d4dde3878a48a6eb155c2ac93738c3617543235371814a39d29b6c5290a4e4db29b7c5ed1771))))) (q (q (q (ReplayFast.packedGroup 6 0x862a19c25d1db9119e418846690b30cac42c46eb80de1baa9fcc01d00460fb40688478a4df17d43624c71a7f249bc22b44db810a180426d45ef8bee17ba26dc50709b604ca3d4c7a9057d0e661cc8c708bdf17bc2c9527f893649faa18c12904314a8e0cc92a2a85f12c4537542d80fa445297ec53b09491f9e30084328f3b1f9c4204511859a4bf2157c163055e1e743b944698e0a1c1c319837d263a058c28885170abe20c423451c18b261b848e0542b8a22157a385c6ad075e1c2a881c8051056440a98ec7732252202c415931c986f30dc8a6542986e228b2a13c0e509514c8e3698691264550961b89402a847466425a84f922c14c8e9918706998706640c982ef05e2038c6614be597c21c3c5f2542184963efaa0fc329066a2b4a1a8c05106a150061c494008f1f209c3c7541d8902107a5d0c3911741506e1298f20a8331a54245541790a613248b8541583be4e52a09c199032e0d828f4c69523d1463e2a5918ea8230dcca014421880a120c210540f8e0a36ec8a651ef82060e7c8f7540d8b6a16cc256479382060e7c48c81b70f25502e02480f6a813017c014540798160562a02c0310345500e2a280b502b13f761ab8fdca8030e3462741a58b3a06929afc19926bd4ffe1168368952b2a540d38a92a7fb019c06853e387e64f8c8b644d9a1f2191424785210a4611dc26c8704a2db120c8b652238882488c22c519d890a46729f1d3e327f14fee1f993f989ce15042524b7d810a2df2205c6af08150cce199832917994fde13782d8a7eb16d41fc53b98da60eec38346938d264ee29f9c48f22954fc630f8446a1c7438c22a8f30a3134294135907c891713dc8c4440989fe10242458434881b0fb420653ef891e3102899c633226543e6322848f239a43e42b253ed8d5a1c129f5c44111fd4fa60d392e498a70e341c48c52a7cf1ca43c653e58da64bc29f1c80b10294f860e8840f0baa11fa9e7c5d504314ede2c3858f0d6248ba9d0c2110b0a086a9cfc05f01a14d7e0c9935e88570b1c1f241ab885610a40d5539d87f60fe48b080470b5e086a9ccc64b0e094e462208405103f1fbc40f537ba6a20fe29a3d34705e14dd60e481cb00d216329b6c0ab0475143630a823888bf064c0cb827c88b7116c286845ea6d74dac1ce839519214dae65483a318e5463e34a918ea353069c8d4516b885245aa237c46f0a6d4d2e16583e489971324265831ea67f017c043533795f60fcc578532b8b7609d49e4532986220b922dcc5b9279d4c9e356870a898b131429b4cc38cea330a981c64526054c7e36986ee8daf09fc36b8ed8a627087c83e530383424c0c29884430bee484a985c399090d4c063d98a8aa5bf0ebc1f052dba696197a96cc489197d4b262428a7e8a2b1bbc3118514a57b0eac1f052a980c6022a8c7d18f233149a61d382db07c20c6c93482eea31f13e48c752a383260bba93cc21f06a949be31186750de12e861c4838318ed24369d0890d1741493e006800f01a1487690e84668a2b143c28a523b8be217e48cf50cda0223844837509b834e084283dd07b213643341a390dea0f748ec848834320f548ee1a68345218d48be1f6849b09bd06ae0d5821a9e3b3c742518eb2a3fb15fc2c18604820b041407051b78986134409851a18992493a757ceaf1c3a077c7595183833206541905167a16242ec2518f969e8b42c4859844f216d24361c18f449217017c020808a91ff125495148fd9216243401442dd91fe23f4014407985ba107a03bc077000201e287ec2f905de19bc17250cb8a82460a7a2c37f070a2e5a7a1c19527393c860f693009e070cb4790467983c219e2515d32714551d7e272875e9dc3090c8fe4e1980864cfa70ac53b2475384611f92de95f34aac57c440787d2101a6d6c5591b590d462dc835092b7080c4ad4e0d820e4caa704c0692195252e04f894a95d713d45754df9814a08ca6f9c501157920be089922e887b0ecc93741a18ab220ba0c5c18b034109b6136843c9bdb09b442a4db3820e36ca255c4f70955375628193289b9705f48d04dc78a9248226e1c6d922f936ee1708c369b6f11f423d8411261536ce0bc91b688eb14dc05384748f8f1ab43e3486f888221ba6d6c49b07da142435084de9b4f435c7918da188aa43426cdc68b01d1362e27b85470959361e00a85811aff08240d94d7b8a6a1bba6b9c50b09bd35c67708f029adb0b342ff82189ad30b341f24d6583364a04130904286b70d6c29b4d3b8d764012695ced904fd349e28383eb07da180487e4d23a55a074268fc55909360fb4664c6ad1991346e36c8536938742c47b6828b211526be2408cfd090a12244d7445d8a7a1214220845d24f526ae4d587150e26270a4d5c9ab0e1e26b268cc48324e934567a286b51e85342e1f783ed24f133f61f583ed257933e629d931f24f533de4c68cd98a1247ca669c14110d1332e284849b07da1a94664c10b09bd32ce1d880c099374aa40b04c4d87d641e2615c1a7058e086a301c5050c052ffe3fc843e97f7142455e4b8d84161b124d9c9b307e626ea5c1c6e106c92e060d382f090ef123443b44ab8a8e12ba1a8c4ab07fd0d3e1a88519069d21a6274886896ef172430b859296db140c42944d7814a4a9226ad3ad09ae155451a93ad09ae13542ac84c514721c3c6158a3689af04d468084d727be) (ReplayFast.packedGroup 6 0x230c28943cb814227ca163c2c701b629bc9a58818858f43e45458a6301b629bc1e58a8702fa28241ce817f13b2121c3b891ad01f60b1c50f88c511863a5c544833709ea048c3f885ae858f298c87c8a8b0da2036c537881907962a1c46288c3058e10ac0be817f141227641ce84870eee21f474b8a89148a1a6437f86330c6e29fc317848f0cc510ae40c80db085629ba87cc3cb150e20642a493e490330f2c5438a6301b629bc46288c3146615246ea8e9713b22a2487c91cf13e605f41b88a0910322a2c3d986d314aa1bbc1978a4510aa4c4a87cc0db14de0f2c543854914c613fc53b90f9141205f4659944b0ad22a2c52a84810da2473453f9265148943e626488c3118a036c53783cb150e3a5c5448dd513b228cc53189f306e2206454587b3228a295480b832f2626291240cca3314c60dc40a180db14de0f2c5438dd513b248b440c876e9d2f140460bc5492239146e06d80c114dd0f2e87c8a8b01b629bc46288c30796146c54484ed1d2e295465980c114120df429e89f3020649845228771225246c441585170abe287c24492c9059a4c0c53b43cb93b243e454580db14de157453188c5118627cc29f83cb182e2a2474b8a5519660cbc0c183e51fa60b2c1b88a328797276487c8a8b01b629bc53184c9196645245048a7f0796291287cca63118a230c3878a890d1651c428991f10d8a28cc4f980bf0a0a17fc1b880b50b5e023c7144fcf82fa38da74bc0db14de1c3c9804c018e1e2a2a5fdc14106e249e2418d2570c9a4512289c5092405036e28980db150e231446187130e2a2a2c54486a1228a45248a7863314fe2afc2428a7709d645b428ac8310abd144e06d8a870a7e27ca06dc0db1516144c50485490fe243e453b8a7f0906145206dc5490a2628243888a8901b6447a232d1870a921b6437785b322e2300474941678aa61014064816708c9144e2aa8bfb151215243888a8b0da6144c531814908eb0edc90f870909ba133c23a8e8a8a272fec54487111516483c4ec89f30a920dbc0a0851327ca28ca746c6a51d2d2fee5fd8a631a1b15243094bfb93e60dbc90447cb80d6073228dcbfb118a230c8a7412181fa0cbc0904355a3aa4512157c0c9055d036e1e3854902be060428185650902123c28a8a7e818f0e0c22085450276154c3ec851b10361d843bb87cb100e05648ca93091d1a0d548b680350162036c0638e3d0e521e5a28ac44113e604ec2a989f328de298c1b785490a2a3f3c5194515847a02d428a80bf1a1951be4f985490db24bc451980bf06e602d468685149f9f4ba49f2868b1f9d48262a49209091e29fc220854f090251bc51994718c5e366aa37c9f3047a02d405f8d0d0a2a05043098a628a2b02d42a294030ec21d9c3ec88010d9e145240cc8632805144e3f88a7709e6152419a87111516254c87c8a4514aa29fc1c082b5043e03f434d854f080a0f743ed87c51032144c1aa4ac18a9223144618ac0a23b1a2c60d4fcf95161c445444f7b89a2130c0994f4d8d1a16ac3624e419fa639047e4824104b609647a64e419c823e94130824704be3d367ec8fbd27be3b12720ce411e9a3b140a882651ef63f6402785b7059a06ca7a6c04b28de06cc0fe8fb1241a44747a6829d1f7939067208f7b02a202fc7624e41809e0bb47ed946f03660b9c0fe820904163f3c7d88e411fae19ac41a85990f0e20ec35a8676a8df15fc2db8fd9049e09947de928d1d8950a61b79428a27344e4426546d8b9e41029edc49b093a14ac29693da8fd316943f445af93b2287c0378a7687ff16bc1ff47e98946210c3f4867ca8d70bec424440d885a10321e0c3c103450ef61de83c2a8d3005c007808aa8cf09c49e15281802e003c0435043a502410c132824f1da95196858902303aa414a338c66d0ce20bdaa31c0991c7a518606787470f2d517e2ce81a2a89b0bfca26545d83ae068aa2dc3910f094b0e19392c2881b16bc302407d8a0e1034014807d0869516602f9304a3c305fc8f0521ba436432a911c5450916362c07183f12446054a90ec0c9071a058c7f8921ca8af03740735455888611faa29c0a50475514610d821300c60742a27c3b70292487c74984dd09ae05daa26d16905824e242ba82d6a867088c1bc81ba9c2f37ac35b8e169de73bcca19538f83ba4e3a11cc61d0471512e1d683e2a4df1a8c34f8593177249baa24c6452485104623b847b08220342a23c0170399511601a8151016d510e02d82910379023603181ff01195106805901b03c23fca779d4411de6094c12a8f349de7510478c825f1de55106130826304ae3c42a19d44128663b5c1328ef2a867096ca195441a0223b9412c9028a4bf163492f51ef8d3a0c3243cc61d189114662a586d30dd1145e34d832d23dd12fe61686ad0476187438241678a32144c06b816688db05940b184bd097e145c28c846d10f21bfaa1fc6df0e0950f61ab8e74a85718cc9f1461f8c3e08da9b6c0e525a94c760728784a613050c1c18162974305940b184bb285511ae3b9931d101612dc235490d97422432781c4f11e054bf627192fca197139486547af8c3e4db2334c31106ae19a43d7823a88cb120c23252658d3a4c228e5c4e923951f8635692648d87120c3f045f38be61b0aa1dc4fb0d1246fa71cc4c71c7150e61c4838d18a950de36f924088d3032423454358112)) (q (ReplayFast.packedGroup 6 0x4db609d84e926d9258e4b3870f12c551be0e58d3f0d5645124b0d28b164d25764ae8960a847008c013814f24fd31068978481090a411c6204c3fa08e30fa92cc48d24b13046a118c10a5274a4c56254618cea461a98ec543263951368c692c2a5234a44610542398261c3c60a495d92ba1c3c4b2513b87ba44ec93d513f8a961b4c89f5421890a44ba4a7c689129d30d624184851869440e29e855e9a33440c8b644b98a0212e23c6c41527ea34623a3c057083601cc208d2f50bd105b614e805b2256032c3a3878c814705b4051841101a908ae04c82a508c6518411548358b86079402d829d1709209e0fe82ce8e9317042f2883f22d20a7c41a40cf8b8a118c067863b104e1d2241dc83b22bd50161a082e4a8031ae43f4c03d0fd14f16311823d017e3e82421c03d10854da606e944ca6af45a442e531385da03a2987c2fb05c93f6e08d8fbc9f433f6c7638ec1049e3b3a4f9cfa11f56093c7d346778b4e106c0f989f30efe1e0c8ac88250cee15d42f34fc59f8a0984a104fc59f8a091c7f25301817e3b1a97cc5c317092e367d68fdb171a3b0c11e85b71afe38fc1268e429aff01146bf4b8d971a3eb27f5ca7914d61c4c53e4fc38d6a4b527d6cfad1f42097c7df4fad849a09247d34b8d9d8608f45c687531fd61acc7d6824d1fb63f7c2db8fc3009e0bb40d98fe905ce074c0fe820b0b4a3f4497c8fb326264c027e1cfad049a01b47be92f9025e4c3a7ddc5e725ea01d27d6cb8d0ea63f049ab8fc70b4a3f6c2db8feb0d663b0c11e92f926d2013c0d982e703a607f41058fbb1f5a3f0c989c5c305fe106c9895369a5f23efc0368f79025e4da29abcfbf00da4f127f5c06d1fd63efc9ab8fc7278b0bb47bc812f25f24da60a8811b13894d5e7f58fbd1d863f6c7f586571f861ae496a4feb9fb60934761865725aa3fac7f15313a7124da42f3530f82364c2605a89c4971b1a545c64feb8d764be25c6cec3047a3fac7ed92d509f62e34259914100a617ea5c6c5b7009e2e340d94feb9d863fac11e804f1fb616dc0d9820b25f24c0435c8fc7049a3fa2980cfc3049a3f8a97ccfbd049a3f4a7f5c54b28453f6e7ed8fc5049a3f927edc26504a23efa7dccfb91fb61aec7f54fb98d6e1ad47eb4ec3a56a3ee476152d5816a27da964d2c91d8208fc75e52c984aa090c7d04fb99f7209641218fbe9f733b1c1208ec09d874ad47dc8ec3049a3f2a95ac23d017d4a568918794a4f30db493c5285a78a2fda938c06701a546668cc90caa4cb06240c381071d15462e1c483272315494e2a180e507060dbc3c2476d87060ca43b69238a43f026c967521b8daa4862904c373056a0f721b1c0e506c537ce3458df2a333203c402916ca25b150ca134e118a02151c8a5868f233212b407a8e10a23f1a546c5511d81c6506288dc017017543ce2a180e502a93e8e33a91a69d2f05f48e74e8d8a9614da708d16b0d8933263148d9a98b302040994c51874a058a627c25d1d0d30061cd86370da21bfa5dbc199032a0c6a5c7c2a90dfa2f1a5c4c1490dbe0edc1b3484d8aea06fa2b9d16922aa44ac2b9884c970f423c82b829d1ee12e160de93690bc52e0e317923295170edc8ba4a89891249ea543c33101ca01bc90d4a7f8d2a152ca0c8d8b01d203d42da91d307f91e763458d9b1e9a1e74226928707c929de926812494df0e241c18c7494c706640cb836a94ab041c0b84a33946629545c78381170929561bf8387170d29162ac8cc890e704244394a3387065002504ca091f45287e1288ff894133ee41248ec293e7169ca0249d998b22e241ca8c5086070d3414d8303189d11be0b6846e918b15242b248c38c8a490243ec3b3223520666168879202e1c1228ad16d09d614f428a47b78f6e4b8470890668f6f403481482451ffd1e7627d854b23751a5e17686968eef004417246f38d761adc879469787ca04bc16682cb19c11a3631592948c7f18fc92c46818d020b8492945af82d6035228dc7bf10890fde01785990836128c1fb879d0bcd121e2d1826326ad11960be92f888571b4c2a491870dde1bcc342928487970eac06042c788562a2416380db14de231446183cb13b213d4232837d074e0eac1d48a4514aa2a2c95a8a0901fa0cbc36c870f150e1fc42a48a770dde469497886f302ce189c3428a3314fe164c8e6840f10d6123c1ef84770cca11f44f980bf014e17c49cf80b50b5e389a232c0db14de0f8c16388c51186121c543851b08ca2a2a28dc3cb13b2036c5378487150e05f450480fb13e60b1c2158a890d32146c52a83a3065e02843b891b106120b448e483610db20d94377814d0c2a4bc411b451b81b629bc2438a8702fa28244f9813b08562a241e589d909ea0b1c93480e3148a0e9496a833724fa287a243c42b1512146c60043cb858e036c537842b151236cc5048487143e27cc09d83cb151630b47278a550d2e0cb43c98a448797036c53783cb0d1a0f8a1e5c487143e036c53782c71b6628242158a89074e0eac5228a551516145c3db8bb70795121e06d8a6f090e35a416380db14de0eac545868d88562a240bf870f150d121e06d927d14dd10ae16380db14de23144618ac108560e9c746810b225a1a9416d9271237e0f8c365868d261e173c5c1442b9896295421589d90bfa17fc2f68a45039616bc0478a1f036e0cac729442b918a) (q (ReplayFast.packedGroup 6 0x245c3509243135e18cc93d882b100a1a2c55f916d121124d61b7814110d2463433a8327066248a449a50f99d2e140462388931f8b22b407e8327231a0b1a661c49119f90e461c883411f8a330c2aa854928461b4c4dd9253122d330e6618fb524a62442661c091225220ac66188fd217f26bc8974cc382860e0c6614c5787d641e462b82c6a15b12148814fc591820e441f5892f0da641e42ac8925068223e4a11843f0a92218c494882d28410e4608b83c70e260e4425c89288723045c1e384b90e2624441c88fb485ef0bdc4af81a7127d26ee1f5907913753ed61f59079136d23f61f58015004e008c00e907911f90b7600a80270046007416e83b922e93e7e193918c9d2f0fac3478d8a89fb1b6427e4e0989f61a9491744b38d1e12ca27ec55b029249fa259c4fd096535ee1f5911e93e73f144f94cc381f6315e4d78c9a989b04ec95f80a0988f1a942ad8113245d311636c8c418a924bc261fc52d0a4e137a28ec51d0a3e172a61dc6090b46189489b935c9853185485e4c219db63bec1258f28980f14946bd4bfd8db22ff2602cca9070231b22d6c5ad0ddd2ff68e486ee978b152c8dc84ad07d6164a59bd0a90d6e42fa593cf2b158f1aec7a44a778d7642b2067c609019d290e1f083e5147705ac9cf435387520d4c51e483d96660fcc59b435386a6375441e4a31816a279a41ec35302fa446491b83ad07623a5c2a491cd09c228ec52589e7139a0b1c52092ed148603f4368869d028212542a1939086a7291c41e83a9076228f41a9895da6ee292a1a9c179139a0eb451d89e706a629fc9af907886a705e41d8837d1496050407e83c70da21a7434594710d1a48a42268a3514260dc4168832b06a520f61d483b1186a28c44ae8c35148e0eb41d88a77167620f459e4a7794921c3c62b83e5059a0b2c5e38c07065a39024aecc35075a0ec45238a7718ae2cf46378ad1065e0f947e982cb06e2257253bc3e5059a0b2c3878c5514ee301253fcc4d12ad29de5678bc516760cac7204a3598522ff2518d2e318b920f63878dd5167106360c685c5107928be72681df1fe9254610892bb043522861938329158d227e0eb90a88f631a1490d44b381e612ca3afc0c3113e30fc3888a2d1baa1d7ca398a2e8ebf227c51a87b101861d7c08b8b2712a11d7e3af889f146a030c2a48a31159222843888a769463227c51a80c30a0647842b28a2d0e224fba4a8c0c30a92030c3af91cd146122864a880c28ebf28d451c889f0e2230ec08b80c30a9229dc2408c2113ca1d7c442ca7f058d1d7e2a28441080a039445091990ebe481403786330c6e17744424c3b9396227c0618c3b187f28d451c4c3b8e2237545164c2181860fc488f8c1787e60b1a450c54309e6465c1b1489f946e030c28088a1113e305a608c48f1b8d0e462a180e50722516c1eb936c96570ee49934b2794fe113253bc0c3229611342b44a358186228444f842a945306540c9821293fb4db41eb931c92cf38244b2d18124bd258e0db8325207101e627283f30906101403c4723864e303229dc13b10d1030e51a87230a76030c3458d9b23fe3d34351869f0c4e22842c98961833230a24aec723147125261f990d0928f081c9d848599f6a07c47cf47b58d4617b4365479d81fa2162061c723018628b43da879d14ee2c9a3cec0c3145a1c8c38987b514ee2caa061c3c70f3a11346e183c70f3a11348be86d50d2a28d406182fb0d1a463c99a80f505e206cc91487230a751e7651a83e50e4630cc29dd2af1471030e1e38723018630444a389490f39030e51a853b13fa0f1c1d680c3089a0f8a061c72328764a4ca1d896309320eb45db81130ab61a548be868d231e0f8493e80e90a6a108c07a8a110cb205dc357933f0646163427c915b01861224517453b946a057c3918a290a762574623943b251e25846118183144d25863918ac912ca259c985912910561a348be928b0a623104211495d8a761c3c4b08c4512ba370c610495d8e464a4c4b1895d0e1e48b4894882b251644bc240868d22fa14c42118485187d2586a1d82c68a770f1c250844d144e1c8c61d929307ca4a3c6618675252214ec271872326161dbc2f5942712c1330e07486571f7228da61dc3c70942113461ac3e518671a2c9434a27874e0f8a4abc54b09f61a2460d472398661c8c2508957089a28b43d983e5059a2844a378a29144e06dc4e5832b1f61255e6198a2d0f6628a46198a2d196628d43918a2712ae19d434289fd0d1a47ec060837d0a76138c4f2894f02761204883876f0ee217ac8d884a901c64a8c4508a370912453428b8a2f0a2228424abc9e5146a1c8c6198a2d144e30d4271894f090230ec685848512ad30ee6198a2d146a1c8c51380c106fa30d409d91070ede17ac271894f01d2330c2429257229228c261accb313f930ce51a8715146e1a2c4088a350e2a490c51b4c31865e30324a7c53f0276491448c4723a8fa1c8c51a8c450e2a28b41e590f88e4728d435092430c66253c39191ff157a2b0c2828c33229230c461a8c3a90130c9ca3d47f58fea2022a3ec6d322f951ee07e918d887e46348fc54798c7a188228cc6950a311f86a278b88875f0ebc99386410fc151de82681ed207151d61ee87cd0c61346681d8f61053a419a361c3f30d8530d629e8d18986330d42448c30a8e748dc8e985470899) (ReplayFast.packedGroup 6 0x311c3f88139112631143af8373117e250c47642dd8a9215a446285030301050e06c81430e2a23fa0a1ccc3018603646168715122226144b98c5302761a6c87d83290f261dbc894893f0bd61f6c904895f0c5e4f94074854b0cea26dc4b593fb1a4e26c206dc4c92289030e06180db02860b7417b8997061a26440be8549244e12ec473430d85ba030c17b8143132e036406d830d1206239c6e58991066a35ec369835f132625ec257d46118190c36388899e85ef050c16e84af01b6036437c89a7087a2444478833508ca26dc0728015004e03dc27a898512d61a6c07e81210cea1d5c8d691db0fbe25cc1c3830d061248240db82d105ed1be606c814305ba12bc47880db08ca24444db80e5087a261419780fd02921b641d4836505a232cc4df869909ea04843ab91db06120e844b944af9c12036a256c4dd24410b7606d855b01b21acc08382dd095a12bc281875b276d12be25680db05ba36cc0a180d911fe269a256c0db05ba041c011801d076e034c74542dd81b6050c06189970a0605ec42980c3133e036416e871113210b762ad850302f61acc16e852523c1050e0a180da88d312b417684ae88cb152c27e4435a4ca05d20a1c0d90d66030c011801d0e2a10d44c889ab02920edc91084dd028510d623480d881b7036406d80c3123e24a421a892f07961c5449040db8186247c06c88c11f461fc449184f11af61fc4491848311f21b642a4892507e6497497880b51235036606d80c301b2119448f40d981b222ec37c8cc311a2395c46c46f99aca152406c88bb11a2359474b8ac1112635944688cc31182478444680e509d203ec2a1813b092a153c2208c270ede028493088ad256619d4a13880f0df21f62613c5eb184e12a2661c0c3116503664688d65256e0362623c55507de126c2a48d1a81b30364456496d8276058a236cc450ebd03666b288d101860364686896c81b300742c381d10046036c06c8389078e23042c780270192119417283bb1ece3d6417f8f6a88cb359468688d081b711b4465846511a214046238dad02f63a5c45680db111a224c19380fd1986472c45f4e098a9213f26d6ce3711a111966b288bb018622cc011801d01a611926b2c46d11950e0e275916d100a0e0a236c46d11a133de282843888db030c4598cf708da0ea494d446d99ee230424280c31166395c46c889908d7229c0648637074a11ac2364cf7918222ec67b8899090a14f42208893027648744534cf7818622cc54588d919371c4c45d4c5786fa49825e2c0c918a11f9e07292c288cb0524232414381a605da061c0c311a21f9c0a188ca90f744a41c147e791261f9c46084ed10f632cc3d98899114e22b4522c485129d26be34a92e890f71c3c46c42dd85ba0ec470644698e1e32cc46c41438fce37540a142dda28621ea0a1c88d02860b743f3846909770054013911901ee224c16383eb01ca3dfc1f988be85bb15541a088c102be35ec25d86cf0da6223416e82c6927b008c05d44ff836e0acc81944358e1e24a20a1c3eb002a0fb400e84ff0286124421a48ff8e2226fa27cc4f91067163c2c885870b0220ca43dc107276d1f9e45d80c310f6224c46e85550682152436987e72846254c6bd8fc51119237646e88d091fb18bc3af48ed8882120c2a29403016a489246ec71111b121ee45d80c311a21c5446548338d2a2f1221ac087086912ae25582ed1b151f9e2ac85490da6483ca11414387d60fb427f84910fcd030e0a188d901861c9c3d988dd002a009c07b8341004e163c172868b05e5030e06188ba8287030c0a188ba870720ac8564143914e050c419889882870e0c46588dd111a0e6c0a180fb18ad20ce46e86f50b0e162c32388c10c6e0e6c419855b111a00540138113075a382444982c701ee03947ce48338706232c46e888d118222b434e8c0110f620cc85f889291bb23741a080270b1e0bec172858128e249343458a3491cb1d7c471cd652085237666c88ac902749149304383818622ec6ea8383018622ec71b846982fa22621c1c8c10a920fac83c815f0aaa0d04a1186cf0da6223456082dd8882050c2a788ff0ede48b446c40c381860b74280838308d247cc472446987060b742aa8ccb11590e0e460838311320b742aa8143068243ec23486cf09771524a1144698882050c2a7876f11fe23f41b78545058e0fac25580e30f22224a16ec2dd11950e0e16e80c3111a232c0bd8e3685bb0b742348341070614241e3849b07da1c4c49786a1148a4ee21c1c2dd08d20e0c0a18713135e204c25d89ba9027326c07c81031b5a33da25dc3ed0936142452286a1078e0d049dc446981860b7446e88c107d626bc83c871311da23dc27186a10da611a447142dd8e260b744dd8917135e050493d882d10c650441c8d4710ebd0b76061888d023f041c6d640c3872243e42ad80c301f212ec07e82dd023e26146238e090a0a26dc40989b0926b0fcc253411f872243e406180fd05ba03e4389811f087e218c41689af24f5047e2ad89bb0d4248bc27d89531301030e08f88fd023e0e4487c8fb502820e4487c89af28e244bc061882d1213218ca08411f872243e4274890905f6311c28282dd06de0504434843f01ca150c8c686750eca218c2538331235a20b4362811f0bfe24fc49e841924f50b76488871305ba245a484c8c1072243e449a89110e26)))) (q (q (ReplayFast.packedGroup 6 0x36d472c819d07f61dfc8ac87d30f7e0f1c24e849f1b8215ac6de87ab1b9a1ae49d189b11b5d1eae24c85b88ad7001c6c680751b92230466b803103de36d472c819d0f021cdc6e2841b08aa113c6818dbf133e34a402b856a8b4f36d41eb80071b1a01d46e488c119ae17540ca849d0936133426784c309a6183c2c985ab0b6616d46e08dcd0d9236f421c86b9083632ba2b5cef5184d134e296851f0ddd0ffe17d8339022e046c426407580ea0ffc31980071b1a14b426784c30e0a134c9da85cf1b821b2c0f886bb17ed134e319852d099e1c1466b81ef14490ffe0038d8d03a6080c1028cd71b8200c41ff40758ad6169c6da80071b1a0f5c03a84d30b9e08149da8cd703de2f0431b8bdc89a7133c2618dc10d961aec2698c6480eb18cc29584cd00ea11fa2d3c6fd1b720f7c6b0456b8dfa36e21ffc59d0783517c2e087aa86f7105420d92511b7901ce01881e9033a1e0439b80071b1a3c840398dc926c634a2039c05700e50d4620d8be885a736f422a8dc480771aec1ed833e800f075c24c803b0f021cdc00385a90b46169c2ce8dbd1b8a37346e08307202a340c66b803700b201cc038841502360d446a3407598e23582003c37b1a0601d404d80071ac206e60b5916e80eb358401d81b905fe36bc24e82fb093e0b946da83410efe1f4c03a8dab07aa094c1bb407585a600ec03a8dbd007e001c0dc82ff1b5e127417d849f05ca36d41a0877f0fa60f7c1e08e6a85a700ec03a8dbd007e34a402d837b1a061e0439b82d319ad0f0611e8e9085a7075c70b8ee500e106e66da837b1a0600ec03a8dbd007e1dfc3df877922d2075c1eb8339022e394c6a392a30236335c74f8d2900b60f0488581b91b92370414882d286f735841ff819b06f6127c17c8043093239c21bdc19b03ae0ffc6da825f0ad636bc1758d4702a20f5c1bd456b836a14bc2968499093e133c26882d106420da42b58d470086179607b81291ac115ae24f80e321f90ffe01d80751b7a00fc3c0873703ae335c02c80730932305a1fdc2830ebd01d603a8d03006e075c1fd804700a2335c6a380591c2d0fee3c188250f021cdc24c83ff1b82170c2f2841507f50ffe24c901507fe335c20a805900e501d63c188250f021cdc0eb8499009a15ac6e0901507fe335c20a803100b201d477ac8e71dcb045c426ce531a8d15ae24c804d0b8617942f184150d72492c6e6403b8076075c24c884c800f075c24c80070f0e1dec2b5884d8b52168c6de8dc5060e340c9b0825f1b6915ae00387870ef600eea2e802b006200ec66b8d4705ab39ec6b040079b720c040eb8499000e0b043bc82d5221606fc6e0856b28ba00fc0188dbd202a335a16ac1d70932000402c945d28be335c2d48dc1202a36f2169c6511b55001e6da8db90602133c26881b50646075c297852d093a127c1b382e51b5e0d0c16982d5000e213274fc0410936127c74bc09b28113a461eb83769cd70b3c1078e6b1b8139ee24c849f1ce304a407b4e6b8b3a170c0eb945f0f571e0c41287aa9cb309841238dc49ca7126424f940a99cf354408d8ce69ca3353c08d8ce29a93335408d8d4499b7352408d8cda898b130c2624e1783b200c408d93c128b938362e293851c131e3c31d4dada6d21cca6bdc2411e6935966b28d7b1dee093c7884d7b84ca09448334d659e3241bc12690b69a4f349c12a825d0486401a693cd271dca08fc7834d27848a095c76a4d1b836e177c82f4d0b9c2e1aec6fa4cc3803a008c0684c7182d60f7c2d78c71091e061a645c4e523bd32162448a8c98ff141c0428e9098e305ac1ef8c4785ba061a613c031033a4ef403a489f8316227c87343798c1a0a7c9ca8379044d0d6e1ae835a982300b403940cf80b6033a460c2031181033e1558095019d2b0679b902b04c643d206fc0df01ed28ee78e8f1294134b2450449d98292499a4dbcc11018526c619d837705f650124cfc09b08e649c24c9c5970b8215e490a85e493030a94a31497f946627624bdc02d26fd048627a812092e7029451d40798a8201e236ec6dd28f10d8e274836290331ab440c488d848a223231fc4e92259110e221863e90871694421408d808a02324b5c5492399248e1f7892292bf09ec9e9494381564fc230fc0ab0c3d250668580c2927f41042c190bc925f150463849258dbe503a0d5c1ab2739248e9fc80c2923f4b340e880692301246e35185cf16f1204e29f88129207010490648ff9de623e6142875e91db0f4c8bc48e7823601d2460c06327250896306828d062a089244fc5a321ed2236145809918cd1e4e80d86b5203d1d6e3ad87931ca207dc0fa8e588f271d6c729903903f241323adc75b0f26077c0f08e7a8f271d6c73581e721511d6e0ee81e503c639c2386c75b0e1a51040ee81e5201d1d6e3ad947703d207c481e475b9fe63fbc0fb8ff68e1b07540ed889e8df3168c9ae45158a2a418414c8f5a8a2b0a4c1488f768977097425d829305223aaa25dcef505323a7a235ceeb1e360aac750430da07e43041558f6285ef07dc2f14143a1fe1374386413992fe26043898715191a322c8a792430d4218cc3228abf190a121428a8c7e81b303241c68162818704e445d80c31986230406c8485079611ac46c40d99196330c09c80d91126152445d8dd5234a35ec4468675058e4a844a0413999861b6446081430a92) (ReplayFast.packedGroup 6 0x3632017cdb5015a36ac6d883d505aa12641838dbd000e35bc4af827b0002351c26884c31b9a00bc25185a515ca00ec0994001800e35bc296851f2752000201dc1d305aa02b46d580071ade064c74f93c303fe34a46e08d8d0d720fec9ab867c805f36c416a852d0932147c0178dbd060e1bc2017cdcd0a5a147c37880071ade0b5408d8cd7022e09ec9e186191b821054a0040019a8e36bc1a8800103a636c41e382d5015a36ac0038d6f0326046c66b8e9f03fe08346948d8d1b820bfc1fd878b0f7e1aec19d400186a2074c0398d471b5e03746d883c7005e363417f83390f721eec8b482c10e9a0b5ca2b8575000206fa017c35103a601cc6d78d471b6202b46d580071ade07fc1008cd71b8200bca2b872b0f8200ea039c351000e35bc0d38d471b6a14b429783691b5e36c416a84d109861d7c1b8856b05fe36340ff820119ae04cc6e082d3023601cc56d456b800e35bc0d381d31b620f1c6da80ad1b56212416087b90676445c35d811b1b824f0c66b4351800e35bc16a852d0a3e257c37742d58ad60d440568dab1b6216d416a81dd2762363216ac351093216d480a8dbd1b6215ac6818db5000e35bc26784d105aa351c0a88b190946373417485e51b5d0b560038d6f06a2011416a45e5928e363419093a68b6b001c6b78351008a126424f85e5015a36ac6d88dc103ee15ac6818db5099e130c6a381510d961aec58e456b86a202b46d58db51a0609640038d6f099e130c0d381ff041a36c46e0856b1a8e05442da82e91b9a1b2435c8b288b6b36346d884cf09a236bc19082ff164515ae6e08d8d1b62001c6b784cf09a2130c17682e71b9a1b246d783210d720bfc6094351815a36ac6da8d0304b2001c6b7835107ef069c3af43519a06335c0568dab06a20f1c6da8259000e35bc26784c30ad60a046d881f50b6a0bb46e683f71b821b2435c8a2287ef02b46d581f507ed16d666b80ad1b5636c40fa8db51a0609640038d6f09a2130c6a3813302a2046c54a43f7815a36ac0038d6f032619241fb8dc91b1a0dec149871c87ef127424d83f68ad702b46d58a1103ea36c21a8cdb51a060d446a38151015a36ac12c80071ade064c24e849b1b620f545168281034e2c4c0fb81dd1b8236341fbc5cf0c510d460038d6f05fb14b4176851f0dd90b4e24c84cd09861d4c21c40ad800e35bc16982770a5a147c3788db1015a335c0038d6f05a609d4681802d1b6a08f426884c305da351c099815102362a5417481e303f636bc6c68dc128ae30bc3a88d290e7e1c7a169c0ad19ae001c6b784d109860bf41768d4706a24cac6da8d0302a236c4099811b05a62a4a1a8c0ad19ae001c6b782fd05da351c01781d303fa082c6c68db11b8201642e183511b7a106c473873322d206fc17f82e91b5d0d4602c80071ade0bb46a3802f0932457420a82e911ce36b46d742fd815a001c6b784991b9a0bf41a881d303fa082c6c68db11b82166435c87531b82170c66b8059000e35bc6de841b0bce20fc8b481bf05fe0b9c6d74351800e35bc0278dcd19ae133426784c3228206cc6de8db10b62370436484390d7207ec1a842fd9b6202b466b8d47005e001c6b7849909a2130c08d813305fa074c0fe820b1b1a370402c85c30b321ae41fb8dbd22ba10547dd42fd815a335c08d80071ade12648a08dbd09462abc169c1e303f636345ba8dc0815b001c6b78193041202b474f8d0305fa35fc8a085b705a50bf6056805f000e35bc0228209010e16d48db8c711b72351c0c98e9f1a0636c4297852d099e13446da836702a215ac1748daf063e0bf41a18b3e8ad7001c2b58d6e8b6b001c6b780ad00be082470c8d60815b001c6b7852d0a3e02b417685b51b2a35fa2dac0071ade02b4176856b8a5a147c13b86f0815b36c40038d6f008a08240c9852f0a56126c24c849f099e13446a3856b04ea09dc68180ad1b6a37140a8802900c636342d382e9064236bc17f8b0f03ca370480a84551b79169e296851f0de115ae6a38db1000e35bc1048499099e130c6bf93c3228215f42dd8dc11b7a373436484a30d722fbc0f293b51b190fee2e1944286f70a4ca0a40758b92169a039c49906f500fe28f84c3253d001e6d8819b000e36340ca8db500ea36ac1ea825303d201cc2e7803f0efe1dec3df87a1057615ac69482991b920fec2d3c49d093616ac935456b8b9e36d46d583d50932161482082fb040e0ce466b81170236351c6b08e5304fa11320cfc04100c6081c9dd403f80ea36ac0f48db504a606740cf803f0b463712039c0751b5636d4129819b00e60fee13f875e80e701cc6b0403f893200fc01b8dbd060e340a039c07319ae12641fd804705bd0fee0398cd700ea36ac6da82531b82066c6de83fb07ff09f43af43fb800e363403180751b5607a46da82530b3a067c3bf87bf008239ec6a383fb082a022408b803a87f701d46d581e91b6a094c2ce819f0f021fac0038d8d032a127424d941b108637246e685d524d901ce6e080751b5607a46da825303361264036821b142201cc13e841b060e36f203ac0071b1a065424e849b00ea37242ea88c119ae0fec30785930b5616cc2da8dc11b9a36f435c867687f7169c1e380071b1a01d46e488c119ae07bc0188db5033639640ce877f0f7e0fec2b5820507fe341a2b5c19b000e363403a8dc91182335c01881ef0b4e)) (q (ReplayFast.packedGroup 6 0xf641624039800e039c1218097043a0ac4057849d0936352c6ec8039288a1d043d380730c1e1d7c13e81b10326164c03a85d51bba364414381e1057d01ce6ed84531bbd00e60038243043a0ac4057864b045100be24c8752800f00bc0738243012e001c6f08dd91b220a3405691550f3e375c1ea81dd0579001e111802f0486025c10e849905d200ec0d381af031a001c6a68df11b2637d405687950f120dec66f803906a1001e0178223031a00ec0d380071ab636940a8828703ba2c32003c02f044606341ea82e90486025c10e8499051a02b48aa879f00e60b4c6d48d9f000e15aa169c243005e088c0c683d5012e077416a418d85d2090c04b821d0932365c7038e0b1bc607740c683791bfe338c00390151bf5088e121821d056202bc1ff402f81ce00bc6ec8223044e090c04b8e071bc635e4056917701d9089e1748e0a844700bc10e84990446089c6ff800705131d4c6fd42278cea0be2111c243012e06362cc8e071bc602b494a85c1031900be01783d51a9a0f546f88243012e0b4a017c0e70486025c01785cf0446356c6ab828d015a45543cf80731a99088e12180970512089c1a08345051a02b411191551bba1e7c0398dd6868b127424f8574844f05441218097044d00be29780e7043a14b4017834506820da416d885f051a0a2c0e880671a8115d66f093291c1d0d16121809704460b4c6f042238512090c04b849d093e0b9418882d31c1d00be0738243012e127424f8d4b1ab60a3405691550f3e088c172802f06220d146a8422381ce352c12182db0396074c15d402f812e090c6ad80ad22aa1e7c3ca9135051a039c6a5821d0932353407680731a86355c17482011aba00bc00390151aa5039e1218097043a14bc29682d101ce0d1c1b482231a9a0bbc1ea85751ab60a34056879522aa1e243cf81bb00e635146ab85cf04020b5c017457581ce0d1c29780af0a5a087416883690446353495182f30486025c15885750b7e17242ea8d571a8a07dc14382ff286515d60c7822985021d7a111c243012e087415880af02a22c9413e81a71622088c15b8227a88a34cc1ba42238486025c113822281cf039c0cd82d105dd063e24e849b24d9039e0738d7882df188c307822881cf378c1688243043a0ac4057849d09361344261819301ce05bc0c782f31c0e16ec2ea859305ae183c0998e5105022ada16bc1ff2769063e121828b1c0e34d49b181a703fe3dec72889ca82df05bc1438d9682df378c16884cf09a20c840738d9702de0bfc121821d056202bc1408bf882df0bfc0c9849d093616dc703860f0b2616fc0c7878722ae05bc770857705ae03746a740e79bc6090c04b828d015a1e543c480e70376365a2b5c7531b3906ee0ee82ff0b8a06ea0c7c1dd05fe06ea073c097048602b43cb86330ad615d40d881af031e173c073418f8326025c10e818f09324f6c16f8d4f1bf600d406e83e70e5201540e645758ad6090c50881f703ea37fc9e18ce28ad7074c99d43518ea637a217ec1e11b0108a624e849b032a17540e68593035a0bd42d98d84844b17542c9418d83ee1ae42f140ed806e07a40ce40e784860a3404b80ad22aa1e7c1ed8dff00e707dc15e402f87aa13442618133005e33d4666828d10bd00be12181f51556089408d8d5a800f001c017807301ce115467940e7815e000412182b1050228440fa84551bdd01ce00081a70077090c3af402f8002090c00385a507ce025c0c9849909a2130c03a803b03a608040d38073005e038c25181331586046c6a48cf5199e0a1c2e280ad089a1e541938789037500be10081d30002090c04b802f0c1a02b43cc80e7199a3354173818d0cd63372073c243012e039a017c1a704020004297852d099e13446ad8e071b4a44c417383691bc20d1c01740e786f20b541ea8d9680e7337c6f883791b2500ee0c980750002090c00385a507ce025c2d8818f093a126c07380731a9a37c402782e70c1a02b40d9803b1bad01ce00380010486064c03a80e7012e03b403982e71a9e356c1ea82d480e7001c0c980750002039c12180ed142216941f380970a5e14b41b4822907aa01ca114c5b10326127424d84cf09a20b547038de1068e19ac11486070b26173c1908da505fe2f22114c2d5031e08a460193650f2a0a1c6a088391b4a16fc82042d5851a4de2076c1930b62127424d81f503ba333466a804f0b9e18a40d940e78cea128c26184d101c604cc121809709320bcc073815105122c6454d80ed1be20b4e05682278e725112076c49903ea339c0ee832b19aa0c445a140e78986134409984991bc6338c72881f5155d00e625180390002025c0a880e70fda210c20a94450e7a1d3c0768117011d039e04b87430eaa1e641ac80ed015a350408b933e815b0a349c34007800e18bc9e14073832601d413b823d0b4a0f9c0c7849d0936353c6e88e0705ce0a343068dd9044e00ee3358795107216fc31440078cea169a000c0071ade0bf4000402f85fe3022000c52d0a3e1bbc16a80071ade257c13d80011b6a02b46d584cf09a236c41ea802f05d236bc01d93c303fe37046c6832105fe1a2c35d8c7c8077351c0038d6f005e0ba46d780dd0a5a14bc1b4800105aa09ec6da80ad1b5636c41ea8a2d09320c1c6de803d12be074c26884c319ae04cc08d8ad906e21a2c0738ae90e961aec9b48dc10402) (q (ReplayFast.packedGroup 6 0x974701416f9a9a37c46f18d3102a2096414c8b2081cf069c0398039000e000426684cf09a2130c07685db22c607fc09980e70362378a073c2b10932039c12c86bb1bfd039e35980e7145a11341f240e7866a228455c40b7852606ea039c51f00e614b43774073805e001c00080ed04e217c432a8a11228209646fd84511bf900be0038001016e00bc073807303aa07746ba402f80e607540ee8d7500e607746f7802f08aa37a205bc07303ba09746f7823d00e6077c0ea81dd03a635d499c8cde80e701cc05b82591b2d02de05b84990ea601cc0b78da308aa36720b7c0b7000e0004073c2710ebd02de0398d6b03d2364a03ac197093a126c03a4073816e039c2e7816f00e636020b7c1e903da37aa073c0b703a64ed40738cd103ea35d2073c1e903d6337a06ec297166102de07382d7016e338c05b81f51bc502de003800101ce03b405b81d3032e0374a23816f19e600bc22a8ce882df126c24f80452705037607681d303ea07e42d3815104b200d41748dd71bd6064406e946d005e34c46f4809500ae0d641f3872481db065c24e849b0c2a16dc2c940e78b9e039c0fa81f91bd5039e2e780e719de07dc66f40e7800e0004022849b093e065c0318029014a173c0738d3d03ee34c2073c5cf016e00e40768e1301ce37fa076c0b7007207dc6f88de301cf0a640a889e6816f02dc2e78d5703ee353205bc007000202dc16b8ccd03ea353205bc197093a126c24c8d4303da07ac6ab8ccd0b9e40540c680758c2a47d201cc0750072353203ac0391bc602dc0a883d901ce001c00081970562135c0579371050a01d401c8037047a0d040b780ed031e0dd40cd87d0831f075417e40ed81da35ac0ce877f0fa60f641ba416f8baa063c17c40ed83a64d8c0df40b781da05440b781b501ce001c00082b1015e088c14280b68447065c03a82f9031e17540dfcd6b03da367a0dac25901ce00dc01c8d3106b21cf40cdd13526c235d20b7c03901ce00dc12c80070002065c0b7819a836309643af419b84b20ac40578d2106b21cf43c4819b1b0206be0f083fa833701d447c416f9a620754148938d033903b601c8de281cf00e46f1803901ce379c6a68007000209640a889e5032e186c0d78deb093a126c0d381b10b2617546c981e1051e2c32073c0070002065c30d81af007237ac6a6849d0936378c12c815101ce069c0d885930baa364c0f089e281cf186c0cb849d0936135c80b8b211a620d5c14882f31b2616ec1124039800e000430d8197099e134401c819b01ce08f412c825d09ae06bc0769017046e0d5c00b80931a9e380c69a8dff1bb205bc01a81f7032203746cb83210522016c1fd82ff12d24f9a076c007000200e4073823d0a5e14b407682e906ca405a0d7c49d093617242d8859281db133c26880070002039c11e825901da06d419182b109860f6c3638e0b1bee0f8435b830118f903b61798d97202e0b6c0e040e78072001c000861b032e127424d80e70baa164c0d681b10b7634fc8e1901681cf00e400380010c36065c24e849b01ce164c0d681b10b62088c50840e78b92088c073834101da365c11483d50fa61e9416240ed81ce17242df80390ebe088c0038001032e126c24f8271034e06bc116802900aa03b402f82270512353c6ab8d59199a0f542cb802d058a1e8c89187890e6a178c0df832f00e10a2624c81511c06115414442278986134409984cf161a2a4c1478ce706ae0c8458782ff1a96046c66e40ed86820b5416f822702a21f443ea8b0d0f121d0414781bf01da0bec1ab82d281cf17241118039000e000426784d126e2405c0d382bb05aa0b7c0a88b0d052234f407382e906420b4a16fcd350cf237fa16acd1d0cf2355a169cb0f161a0bfc1488d2e8577088c6cb8d451a4a0f5401a815106b21cec162422383ba07dc6cf40ed9bee354438f8d388073001c000861b032e0ac405780b7047a0be41428039031e16fc2ea82130e1a088c177800700020d0416d8357057603b46bc8d431ad635f40a88301161d0aee3bc877f22d21f4c11482bb1bee089c6a842bb851e4e3a114cd971a8a089e1ea815106e9088e15880070002065c30d82f9007202dc0578285031e175438682130b7e08f401b849f26e243f417d822301da1de43c091690e82089ca2183591b2e05446a242279a6a34f41ea8864844735e46a18d211ad605441488b0c834b005c73a418d9ab211546a940b7800e000430d819705620bbc17c901705b6070401c818d0077095412c8d788073127424d9272800f02bc01c8007043a0ac405b803a831b084c3868a1081cf130c26786c903ee2c7435c8d0a816f192c1404037806e00d46a140ad8932133426180b680e707dc6ba4039807206640038073015a01d46aa8499099a130c2288d53016f0b7c9fa8047087502b60578243043a0ac411440738486087415880af00e608a204bc311232101ce01c8007015e090c10e82b100e605441ff819900ea37fc307849d093616dc11385931bc6166435c85bf0baa07dc2f18d97104a0a1c3d44073833201d430780350486025c24e849b016e1cf489a912300e637fc0d28d790b6e089c2c98de30b321ae42df82f680e7025c01a8243016e1d043d380af0ebe066403a860f043a0ac424e849b04fa06c42c985d500e637ac6cf83d503ba0a1c15d407380e607840fb8d9280e7) (ReplayFast.packedGroup 6 0x30a5c2c32515612dc60cc8013004a064c17ac0f705e92daea1b864501861b7c350868b0c261a3429293dd12492da676c80dc96870c941ee4b299d861d7a592cb7117162e741c083c707762e4c19281b71bce4dd482547e9883a1fa238ed2090ebd036638e80d88dbb45148ea822f0db92c8e0c484ac8efb500c3be8630964315143ca8b0f0ebe02bc9f44b0f82820dbc0ac4435876e10d2584cc0b02a52be61b9875e95d3060491344758db2152423a413982723222561c1d520492aee284868b1b36312c951881123e2195412d4ab981c6445255bc1a723522abe98b827e955b05e4a254aab89d6253a554d0470d252a6e4a883a5801a446a0b3c699074a059a54ac13b02822e6a537c26b017d287e298853306c9284634588112485279629085310dd9276604f80bb001a01044a849cb875a0f82039c07324f126c61939208827304e463c4081810208424cfc713175d25fe23f80c292d3060c1f1496581f60e34930495989a23a2a1a8d1ab0a42148c8238bb906a2164a4a3d1ab224124c60c18c34895b12b487f44758292156c23a48f998821d7a473c17b12b24762450c8a111ce409c1328ee291cf09841318f3291433d1c817825f21dd21964a1835a862f0c5c18c896488d34584234401b8026006c28485050111217e0ed904890b33adc7cd82511f1921365dc80e8909341f414e8f6890870b4c3af48399772306a358c6b125091fb63f687150e2631ba3f6cc6d0e2231aa169c2d3210a3084124901c8fd72f945f146b18e2a1c445fa4355986e0d52336c7030cda1ac21fdc2910b2a0fea3f4c0590b864bda3ead09305323d7a3e9ceb31c4a046c78747d18db20da23a3c0330e8d1f062c381d08f7742c4789824d20d11ee635a87e88f6f397c849837b20691eae7148f3706f63bba3d4c24d20d6114483447a786e22f5212dc3ed07de11dc061424f8f6e1e9c127824104b6401a127d011049e3fe23d3c7b725c2098486645e58bca1d7a3d2c7a50f4e3c3c12d8f288f4f099412c90aa8f4b4294791825d21ad100604f8401047308e43774797a6d62e4c5ce839717651e560a094248f031b6443c475588ee135c30f84788ea34ac40d9474d81f618fc40783e12252315a3a5c54119151d0e32086928e831b5c978473f90aa21e4377473d8cc6172433346838a961b5434186ec84571834115473ba5f62a7a39cc013004a03dc951472ba28e25b2392cca5169a18fc56f471f86e2334a38ec76f0e03153c9f546f18912204a364c68b25891ae683986771e72090c84a467784b2090478546198be2108a2f3c531208e108a2f2cd650bca179c1218d7a8bcf179484882591e0d179612d825d048a3bf22dac291206916ce55a870f1565169e24c8e8c8aef14243da8bb924de47fa27fd46f09fd15d6195893085fb349c17e456b92f21b1225ac54b0969134e085813309920c7a17ec2fd09a6098c50f44d39dae092c77b44cd8b96181224fd4030917443c85644738e1e2ce2226c70f169510ee3878b0887ff29941fbc70f14d10f661ec88591f610f661ec8fd703ae3ea21ecc1db03ca3e921eac0db239d0f0e19b936c873f3f4c72181fb1fc50e660a4836686eb0dd45de8bbf072e2f1a1bac37507360e4c5e8437597920e845ec402f96d600bc5de4109821250b21acc5310e0211fa1a8c2e10ce50a268a78288868b180463f42fd9a4e404483782491e310bdea0383dc85bf29bc5ca837f173d053611b861f1892053429b42d58796312214bca3312fe0a5c1c9839f17310a5e1cc8b90844b0894554829685a7308412882631ff90aee84386b521050a5e198832515a90a2628286a1157509f66c58e2f091508b61db89d88453017c2398227814a034a112c225155a2aa45594225844a2f2c1978be2844b0c9c5548bce844716740f990f6837f2be495584e309d22bf20ddce7f1cbe0d3473941b58cea21a201cc0391ca906c61f680c31986191423f419d82d63da20cdc05b0b860a445c241918b9e0c8201cc03920ad063e14e82a520b5063681d82ab217105be13e80e7a5ba1d7a06ec27f0f6e1d7a039c7c50fb500ee73681e7216900e60f98ff4806f14248df4035899e134418f402f978e0e8c5b44007806a00ec15880af11f200e429684cf0e0a00bc01a8037007601cc0ce877b0f421de41608007000203741e383d907a6353c7038df71ace039c0768d3481cf38d40b5834106ae0f0ca358dd881bb00bc01d8035006e01cc8de819c80e700ec01a875f007236240398d43006e00bc0038001056202bc1428d7902a2063c69080e701ba02945218c2a81cf0f640738b131ad64e2c9348e3481bb35e415882ef042635d433483d501ba35f2076c299057d01ce1588035007601cc05788f880e700d401c8d43005e001c00080750b9e35ac6bc815100e6039e6c48293161901ce2f88074807700ec01ac039000e000426684cf098601cc0738035034e064412c818d1c0e03b42ed8c2903fe05bc69a8f7b1ca20a643da8ace83230fdc01ac039005e01cc0738007000200d4508827118bd00d626684cf047a09640c691411a9e37fc2db80ed1bf600d40d985db008a24fc67187471a69039e0398039000e000426684cf01ce064411e818d0b6e03b40d987e50bb506460038001005e039c508827109a5039e0d380e7031a1d7a0c7c29906b21cec15f418d84b2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f409f86a501ca150c1e3868b28e248a455f9101024a266c3b28e6f016a432c64e8be702820e14198830b85720bda0abc5fd0a0a21da09fc3c70d1651c49149101024a04fc6398bcd070a10fc19882b90ff104fe3f38809071646b447b8bd4827b32a40a0836f101221a464886750d4a1d8a02ec2df06a2017438988ef11e212841e3868b28e248a4562868d01d22ac41b98627057246ac55f8aed26f60fcc16790b080bb0b7c4c28350801713a407285510a86125439180fd0fce0c9c34e838b068a300c3ab8759039e13041f385a507ea476c43a8863061247bc1858157241619ac02e85c7027e04f437f800b0af618d4203498582921b641e3868b28e210f491480e90d1a4f7409286270e260dcc07280b502a61d948d68e6f0fce432c4c28bbb190123de3ef890888bb03f43f38327180646bc3ac845126410d460a486d909420f1c3459471087a48a434680e927ba0494313837306a223dc8d580b5157e4dec99b80bf1e5d0d461e394710d1648a4092837301d2189c311868d0c26150c07284e9133226c42af8481016a11740a98765235a1f9c4c68351190d26c60728373105a218c4cdc0b502a526664df8c9123560d1455f8cc093130e3c1c28c5a8ec72afc9148762930f0c9c1928ab486431f2c1904629881618a24b2c3f319050f364fe83cd0276150c0ab8765235a13a43c283d1234525161c5838514991a0636c86809267069c5c0892b984a0bba3e5c4df0b1a1f2a438ca5b0c62283a3b1cca915fe33043b18bf4822b0454438814b27fd249667690ca91cf1a742a880a1103b040c06b47e789d21f9a1a2c0fd064e472a16fc2df078e0d1408586ad230620742818d1f11ce1ec45b68c4711e71b4c38285492506192c8e2481d85be0d141da86ad1422150c3698a8d14ce05041af9149141a29245418441090a48721a2c34514222334468842a868b28441e3834511e6207427186d30dba0eec492898713124a5a492c6d30e1206c494b8645125625d452289b48dbb14d436981b127ca18bc34685211266453436e490985722d0a479c75f068a0dcc1e380b5030e4c02392c13b0c621c76484876e8a6b1a146dd434585be28441a2881d11e618bc29a88f528de1c741b78a668e3b284438e8a4914ce05042a18a5914461c940db913b05ee114c82c48f58c5e069c16488f48a6b18bc1588535034e23d696b92e51a56027c05d8583001a074404048f3876e504c41bcc17105f2e648c2481d94222a32245c81d0c490d1616f8a110a861d7c1b98a8d09c61f8438e848b105e050496a8cf905ee12041b987250912127c53d8345150520be5088a668e4b29641928a228e3b2fe463a838718b914d652482b71445122e52482b5146d0f5e0788c5885bf284424588f311ea0b7c35683d70da615243d891c72505122e27482df07ae28441e3854309161c742a491e315d20df429a931d173e24d45d3453587ae2844250836f230e2e7c33a85351c8a1c9238ecc2d05bd14d6929896518b9122e4a982df87ae284416f88f511e610aa16fc3d70a6a1c74508926305be122c98e882e8e3b14d41eb8a110e3a2e5462a89650ede17ac8c386750c7d1c761938fa3181914d6508853514b203f4193918d14cd14d623a83d6891728441b78c75064e12ba1ebca1113ba14d41eb8a11094206fc245871c905f2e547cf8b9e8e3b28440d8871d172a50e44fe471d9422462c1938c0d125619d441880e88a6b28441e385350e3a277229ac6ad07721c1c29a8189105d1c76508899b14220f1c1eb8b23184e0ac425081bf0a8630dc1be871d18ea05041b784a72276114417b471d81ca12840df80fd181a4b0c8c68675235a317497487df13621d7a1ebca110a860f5c38e8afd154e04ec49286ad159e452457a883708824872492ca110e3a0f5c5538afd094206fc56a92d10712204c41bc8f311ea12142448af526062bba38ec3d7142212840df871d09171ab4616883722e20df44fe8b9f229210fc2458baa906f329c9298bb08e3b0f5c508871d106e0b7c4fe8b95064e266241bc3d7142206c441b837d13fa24ac5ca8327181a19d434680e9128a249241bc3c7030a302c604471d9826323a1ebca11094206fc2a183d715fa23d4479895315aa2b3c38e83b715be0dbc615914524ae198c240855f105a20dc43187e3164248045594c2b94222b7c1b7814111e623d457e84a1037e191431e864115ea1a4c24f8c21a5d21d7a38ec6d3142223cc47a929687af28441eb837d076e0ee438e899b864e296238eca11184e266463a8c5502820dbc21f886910c619d43ee92e90e39266650880fd185646348d791490c8a26644cd848125310f5e4a98c21186e0f5c1ed83d1215d30de5088c270da6461432280c31856261c94b4c2b942203f48c691af090a3282613cca71012323a610c6df02922f9453186450186305e36f92968f8f044c3e34c13a3162ec2605c3db07a23f32604cfc907a63f52601c54323f239941b1422780be089a5fcc38106fe31525f7cf7d1fbe128c7f4435986b21c125f4cf612336419a5f2c3b71d2506360c68f6097b314843104bcf9e963e2414e8f8486d70edc0a4836a9797166c0cd4bc9a1ae2ef6868844f21a524ce60393dc85fb065c0c9812512660bf25d7cfd307b63f2a5c2cb8515a506c61f781b097371b142f685f519d6467c90c4b998c8a) (ReplayFast.packedGroup 6 0x8f47204327931230120b6c1e326d1026604c816c814714cc0514153a08a3d9415590c8822b118c1558e0c81b31c44005c0d900160b1a07ac103236618c206cc3270fe2370c06c805114b229ec5338545096250644ee80e309e651348ca40d980160b1c2598153064e13dc2588833093215242aa8051078e03641b78af90d2a50643d880f50a4a362c4e08cab05b6045488240d98966054c258832700a20f1ca0c80e30a4a2ed42a28b0101b231ba292c6951b16506407a85490a322ba492d44b382a6254c0288a90822b496c36c81150c51054e193911d09660c9c9f987f100a22a0c5248a7b0a8a18dc8b6880710c6054c8ca80b508da299a259c9af15f111960a486df076e298c2329322887f110425943f58dbe0edc531883680e705040399208864f014419383f50e262a421fac00b00a20b1c193869525d21d7c6e18cc7194e0e14368843f0fd90efe35691450da61a444aa921922990e266e182c6864f002ca3e82c682af20c432c894082730fb41f7897e824b436483e82a51ed10146005815700a103661c6878480a3014409c84fb23e60e2406c853f20f20fac39880e3078e51c492683f5024a0dcc3c88713064d0e2606c872714fe1c4c49640d989620e241e381851cfa370c1fa80d926d60efc7ea4389a0f20fac49389568273002c02883c70d1651c4926812502721a948f98cd9157e0f345b884e1152a1514a08876110c644a441683890a4a157c38992d88a4b2eb457b809119450e26345944901862e6a09cc3c728e24934092838907ea267c09d94110ec244a4318813887eb1a845b593b887130dcc5d68c8917da0e241fa44e9871251d2259c48324211176347845c81b303645c2445d9ea6117223ccbb924510146005805102af38441634051801601443898fb5058e231c4ab411d9ed20aac86c40518016047416384b100a21c9c83c83eb02ad0146393805119511176347845c823b002c198811c88bb03cc259856b0f5904765458cc5151604742038afa823b1514545811c866311941984325816a2c2490441578e62038c34484fb0a7e47cc192814106de46543b291ad064e0dfc0ab84ef25850c9e344854b09f6262c60d43258d12152c27d899d183504764dc89bb087a1a2c9268c8d0d1a03a45f88627064a46ac55f8cbe80a3151439880e3232a218c3ee8765235a1d848ed836f20f2014434484fb15fe47cc64892c306fe0c9c90383dd023a077c2fd8bf486631b640a493dd0ab6152c0a484990e6241e4028868909f61a04882925b0c2250348d585f30b250c9624486ea85bf11e406140d9864e0cc45e6400b89d20c9400583c705ba123c292845d05be28345248a6715061b4406c4525864a0f1c274800b05ba15246228af90ebe02fc96a8524887f10fc5fd454f8a862492274c3250a9e483c00583250fe22774274800b0a8629ec49a8a668a9f0c949078325001631143af92d513ba0c946228af901ca054c3b28e6f1f4618fa063c36f0a86125425c80c70ec21e52292c6d90dde196478883db1e4513063178c4105921b5a25cc54f24a9129e29291b4894312342218aa8893f24ac178445d827605045cf443f8f921da43ca43f187e642c2192c2df0e26002c54642df85be002c54842b98a0e2df2005c3f1078e002c28487b50d1651c4625924d0649002e1f88cd905720f1c005924d28e20494392871314ad002e005843f07e20ae49268d5f0a121c4c592443f880e0fc215cc2df00160fc42038509078e1a2ca388c4b249a1b248f985fd121a0ae4192cdc70a92123c32a865b2372030c17e883885730f1c9269471024a0dcc8f982b90276500c3b08863225220b43188c911512320a15cc3c7249a51c4092837323e62ecc5d48b9716e60c9415c84892275101e36c868b23ce312c30985f5102203a429286270caa4f7412d91aa87eb18c43e6890887e3002c1e384b9030a0f1ca38924d024a30cc1b98bae879b1a2ca3882db0d1a28d209fc0e50799002e16f813f00150d461318ec6827f150c1a8850923e60f1c1f8924d28e20494907813e87e3312c34586d90292204407493dd0caa096c289413f928a1c4c1b98a5714ca28840a08325027d0d461e3924d28e214248f98c4b1a0e0b3c5128a5b149601dc4b1430b85921d7a13fc27f06ae24ca03bca39056a292a02ec5e925ea01da005c2df00ba002c68692b71b8e123c4ef89cf13a2275c4a2814106de1b443809471249a1f743af89091391002e02e92b705be002c185434586a220241a28a5e86a313a42a18a51126a2932005c7f128e2493457c800b06a10c2e95b87f106150e2e2fe887686a329445438a148617296c1a28a7c827b03942a1813d016a054c3b291ad1cde1f9c4b28362827b30541a28c3880bb0b7c02e830b0e260c2c09e8add0da20e1456e814128e22b14a0887610f8a49e4566430b827a2b8457f814106de1a2c18586a5157e2bc4244947119f202d4564430b86de05042a18ad706fe055ea38922915922ad44c3813f816a0c2a09ec13d0e2604f409f811302ae0dbc1b994711845055e35284e901ca150c25083c70d1651c48f992290f622afc26381250d92460c36285f502ae050421f84a710c626cc41685930abe120490b923d093e32f20abd23d193d04fe1c884e90a860dcc09f81411012129c1f883f3093e320c0ab8c86827f039422e8c76827b)) (q (ReplayFast.packedGroup 6 0x5041b7807705fa3244317851925d206d416342fd81ea02044048225935e0b1a040c0f500160cd403b87150e220894369917d058e04fc9748675181a31cc0408b92844b002c388871501ea0cd403b8ca919224ba45c186750a96070e60682c6835b06247d940f58be6002c38882fd01ea0dbc1128077035a0ed453241ad85fa03d41b781ad00ee070c07a82fd06e606b4157c6dd0ebd03d607a82fd0d5a1b4c112810b27da1ec48c1868d0b8d04f684790dd0536415a07ac311044a01dc62984b10016295c163869b065218c409e80f509ce150c3b782af07ba0b442f589330ebd0c460d680771415070e4cb8995078e0eec80141ad80161c440d6407b834e18bc164828525ae027c0d3807b0622070c18e82ee835b17cc0d64147828e05da169c1bd0f1e18e2133c37f070e316a0d6c2fd04ce06b44a982d285ef4cbc79942d380ee01ce1ee8373001602d45238a5714ca0fd4194814100e6143c17b41ad85fa0edc3e3807704ce0f74112800b066606b452b832908e906b61db86df0f8e08f438384c9078e01dc21a810707ae483400581ad065202020d6c3b70dbe1c1c353814914c608f45f2944f0c9a171c0d682d286670edc3e3807700160ccc11e83c7059e0f7423ad0a707eb291c1c38a5687bb0ad452342678be6099a03dc1a700f6426a133c26712a60bf20ced0cf033a3f4a1afd3e30fea45b2133c35f044a01dc17e8a570ebe01dc31788f509624ba4a378a4700ee099c1b78a6484cf01dc13383870cea1514005832907ba1f7443185eb14ca28841638b0f036e139c252845520b10c160db830487e31a4c074435f82920fd417ec077151d020664889830c6901ee040807a855f291c133c2b71441089600587110be601dc57f807704ce2a94369813b044a2b1417e8acd0d5a30b49f682b5071a452456e863315e6087c157426780161c4403b835f0be6099c1f8807715a6002ca0f807715ba2b341bf8459a4121f74431879484cf01dc2f9826687e308943af435f8be6254c57f42fd844a01dc5628ad3159a2a941b982b502790896005871100160bf41af83f10e2a1b4c03b88ef11e22b7411293ed0c8218f434992e8844b0dbc03b83c702be0614005805115a618c43b6876f0562218c590822487e301dc005871515fd0d7e2f982fd00ee057c36e8afe85fb01dc005871515fe2a9417e807700161c5456e836f12a62b4c34d941f159a18bc36988ef00a247a4974868d037e19d434285c706be197c2ee86bf10ce21b443187e316424804558435f878e0b240c4822485fb002c38a8077154a099e57f83c7164508961128fd280ef002c3888076818f123c16e407780ee099c0af85490aaa031c369942306be1ab49f6826702be0f1c16e86d30a920bf21afc26702be0f1c16e848109ee0b1c2a487f109b24f943af8af902760d7c3be8a5286bf150c09d9403016a11043b0876722522004318845907e62942063c4f7058e002c273849500ee099c09d815f0a920f1c46988d714d21fc41b7925305ba29f44ef8481091e140c5428441080a031c2a783f30d9e038c1af877500da10843f987fd0bd624ba1afc55302be002c9658871103a296a17ed3990c8218f417e413d80160ca427440778db2099c0af854909ee002c1e3813d058e0d7c61687f1188a0b743778a7d26f62be403b865907e10d7e1948a5b115a22a4215413d89ee0b1c09e8c2d0fe231149bd8a7d15f2252209ec13d0a061b64133813b02be15242aa8c45118a1bbc3af80bf091e192c32c8565018645148c2842b099e21940c992dc827b0f1c133815f03021b642a491cf0ad21bbc2648c45273204f403b847484cf036413343458d261d7437442678c26130c36985490aaa099c90794230a0623141a286ad02161ec48c188f2868b099c90783c727721aac28186d30a921554a1188c507761c2431e864b05fb193c32986e927ca1a4c51482fc84cf0d7c133814106de13dc16383c70c51099e1af836f09ee0b1c2a1800b09ce1fc41a284d90fe21b4c2a489cd13aa275c9f2875f07e6120c98482b5043e443492e88030cea1e6c374862304cd0d7e27b82c70da6002c4e88a03066a0d7c2578a4c8c53136406186d30a92254c9f682dd0c8218f432586e90cea21a446d86928c2718a426184f7058e19b457c8077001629a4525861313bd19b626184f7058e4ba433a8a6913be0dbc66944c38986311433644c38986140c9078629118a1b642a48c4509b206c457c80d508561bbc0ca8197123a196468c4629a41e283a261cc45027a11d657c86d90a920f1c21e86ef03020b7432c8fca827b31143af8549078e04f423a818105ba505c42983d50986155426c865310ca3b0a09ec629188a2be43af84f70fe24dec05f80b5027a4cdc797466d8ebe01dc15a89ff114618d61db88368c5313dc163461387020cd45ff44f7896213da2b2c71d10e1151e8b2836689ef13dc2a3800b27e615942408613066a1a54974875f15f24c2491189d68c2713dc2a391d30d2a370c23491b922224ba4624862b017e210a13ec69504f917ee12d8db68ba317443364225878e08921b5c6df06d5088e018822286c7150c1b145f5809a45aa221c48d088517ce38a800a80a31acc02845c78c8218f432280c30b251696921863d0c8251240618bb88af716ec34b456b814a290a292c1e70e9111be2ab846e8967) (ReplayFast.packedGroup 6 0x12c4a580bf0176419c11e809306f1147622a8f10898726ac4df89a70e2226f2169c5c505a50cce199865e87bb02941ee44af9e6e0a4c7774469898e13242ed8886886b02949fe406180c2021c09383e487b710c41b981390116023c1f2806500c204b40bf849328aa11fc295887323561332199c05109860ccc1068663008a4f0c2d8843106e64eb4045806500c2366c218808f0c0a0f6c28184cd0a3a343c2b38129000d0f6e249847f0a4214c437743d787ae416c1488f7486670ccc1ed84290cc50f6e2a384c30ac90cce028916107b6151c26183e5095e198c19984930a0215846d389e313de11a40fa8435058d0cce26182810a8e0f6c1f085ed066651b468381cd074e01ac3d7847e895f45842d886050b9e0cce4f18333095d16165118a250e1e28822b8d05d20a6128c7c345698ea610a48a543db8a8e014426183db0cc514664fb89ed0e2a27d21edc3db085214621edd1610a9e369c0fa83db143115962a789e3066707d46d34325a6621c14199943f0649151e2ff85468a9f38a474384551d01151e02885b10986064c33186010be245846d385470a9e123c2a480c3260d153e24089f713ea1af429e870f0abe27e441583cb0f6632cc89489eb13d248e44f045478986014430091610a33369c1ed89ec85030a042f2450f989e38a227bcbb9235613a636584c70bb5133e045808f0a1221ca261c05100964fdc05d809b07ea279a0fcc1f903be415a257ce55094b077473b448b83ea412223ac41b132502de7448e771caa02dc739445988b23a140fa90d488b307e40fb8e76886b0fcc74043f58faa0a341458f7480a323fc16c83f5201a014473681ef21490ff60ee901887eb0e3c1fa41eb83d639340fc902683d707b40f58e8487eb01441fa8e4d03ea40621fac05103d607a473b410d945e07ac0ea8e5480a323fc028810d05b239b21eec16b27f90e3e47f82d980820e3a086c05101ba23fc04f810d25e63a22086c05101ba23fc04f82d9047a02ec0158041009a3934743889f0c12168c08642d98ebe0b6402082579c9a095c74343d785260a647ab43d38b82171482b43bf8bea067c7408e3303160a643bd87a1057a0f6c73b43b5882a0ff2028c65f11fe0144331428f889e42c2028c051051e02fa15fc5c51c124e52147c0590bea037411e80ed201a42e4018889f0ef245a49c2937d1ec20aa485781b91f9503b611e83b5051e03b47ba902b05220afc0188661113d03b61bd878722d21dec3cf86f901da3d421dad0f520520dec0189153113d0a3e11e828f204640ac2d0860906f6122c3c3428f847a0374018889f0ef21dec8b487a106f60a3c87081b91fcd0a3e1e9828f05790e261c48ff48767046ca2b405180a202fa1c4d03b04ae4162028c23d00a20e241d9903b1fea416482d8f570df2198407643b38b9e0734006838fa62e03721c4c23d01ba51b481d8ff520b2416c37c877b0f4223b48288fb30373027c0dc405180da08442f8823d0bea037404f805105c70b8c8069023205640647a8803301da015c3d1873500e2046c7c1804901750b8e11e8389047a062c3c1872f0b5203741c783b30c0e189417190b6876703a404f819701760054349438f9eea30ec7b943898062439c86890b10b460f6c8e842e383161dec3d085a9006203b48e883db21b101462fc85ff0be208f406e809f00ce161498280d1097e123c028822f139602ec02482ef05c619a486f90e118764082028c1971db20ecc02883e10b2626ac488438790aa1b640a6438584d2186c3a843818c360dfe135928c86e7017c045436fa2fa1d4a1acc42922c10d462db82771afd0cd659a848316650cce322835885c70b8c1998381071e2d3a199cb2f070a2cf2193c549263d0c9630e9452863b29040378a1286230214249430993e203244f342e396622d241cd8b5684cf0fcc53d42259d5a3b242518ed0836b4f147f241859e464064124907c827f3f941a88fa681eb40ac79b82492125024622a90e4810328640378a6a80ef1b842a340518d520b8c46f400b8be603d402880fb027602040c2800b0da61ab43af870706fa1c74930400b80a204ec04080f5001601dc388875f027e32a438e8090830b04fc03b80f5022e0f1c028815f030a002c19a8a3307763f5209fc0f500a204fc1c440518be60894028808101ea002c19a807716fe24a44938b8b06e61c445d98c2d077e2e74163838103690896028808101ea002c19a80770e2a1d7c5c58b9306e6099c1c38dc3058e06d6072832480e7429412a901880a3020407a800b066a01dc02887150e221d7c039843d12a608943f6407381021d7c005871500ee06d4039426781021d7c005871500ee0c441848267070231ca184c0f500160cd403b92090fb61f743ef91db10c646b4184879518e50c2636980f5001613d419a869b01fa48c49618309058e038c168854b0d221a542b884b523720fac1fe801306a90c46040875f00161c4438a80f5066a01dc112c32708b232a20dac08101ea01dc0288dc3058e03943f087ed01021d7c1b9800b0e221c5407a833500ee32441c38324810317cc07a8081027e0892040c0810f6206d403b800b124e1c445d980d98d1a1b4c06c42fd9fce0a7c7df41b58be6020421e895301ea01dc005871125d232a433a869506de050443482c681b3171c9f6408180161c5407a808101b2))) (q (q (ReplayFast.packedGroup 6 0x62e0c38fa0807329bc01c932b01d100e683a82cf031617dc31986510ca618f43228641007225044268021002602ea01cc94127ca03a42a586750b7200e402080bb00421a4a01cc039086e1aac00585468bef366c0c586510e4a1ac20c5d0751b360b3c11e85f70cba1f549f280e90a9616e40c58749031e1a94005872517811f5631487d50d6117de167865b04b620d441b85f727ca1b4c8a285210c4247549238021017520de8a283c911c120d63d78628906310c4a3448078baa34fc40381cc903b246c408c6cb0a0a023a404c8c10e164eca403c017185a39d2401d0c71e3e098c80947cd9ca2378a3b1c04125510c0e72f8e551cfe0c0c739424ba0fa435c12590188b5316a4741429b9cbe0a6c73f47258e4a1f3486a81d7204d16a681281d920a915e687a90590552437a292c6bb10690c7618e89cc88eb1d8c744418b807211d40c590e721d230ec740418b8072062c2d487830e5e15e440190ef08361492401c707028a424a3f5c7eb1c992006877908f04a23cca3fcc84920911fd6460865103dd1fb676e81db1e651fa601687e88b3b165c2ce90288fd7092c72f47e7a24215dc04747cd8f9a1c9230cc3c90c311f7684782a321b915e67438e890af23a1223ad0292056409c7268475204507be0f790271c9a07ec80c41ef8fba07bc0f88e848fc72f045e3871317851f7e4bb89710e2625ba3eed0d503e639da3edd0f1211e0a947b845278a4e14b44ad93b3276a018c045810b085e102a3eac0390e92063a3e6c1e503b64062358c6b10fd5182e3058eee8f9342f492793d08f8f4104927857d0365072e0e581c90afa00340d947579e6e3bbc14f8efc8e9f1d3c3ab868f20b11ebe0c787a18e3a0bf663882fc8dc3147487686e11e691e6e8738f2f04a2422a3abc74f0a9e079c87784551e6515be82c8eef08aa414a117c56f0392072c117943f0afa4cf201cc75700711e5687882ab1ee11e463c2878f87be04fa3c3cf731d4a098c7a84785a042437c3bec2631e591dee0e481cb002e4f5a36bc60b0dae098c87a82ab1ee51c16382943f10f11c2674988790e111db6638813e8ed3198482c4767a04e092c84747578eae076c0f38e4c8a4b43d4877902921223a1c82c859d0a491d962ce81f325fe088a3b1ce5f1c7a38ca3acce5f1d120a947194757a04e3a140ec90568e9f439474081e720a50bf617e8fb28e3b1d3c38e905b0536424a3a7d08921c20a7c828474992161234a2c4725a0ae3fd40f890488e474e2c59593fc8e3b0aa415190348e0f182431285790b46409a380c47f19ee124a370c45121cd1b5e81582ab1ea1198677782631fe9182e79b82ab1d490a0e14188e48b6b40941318f308a3b438c229844f1e5d118e61785cf276a3dcc743805708c626020c7c18f20b640d41528f56831f14740c7829f1ee9147684982ab1ebd0ade846824b204900f637085490dde1b6407482b7216e1af401e87f10cc242d4333848f01861a442dd9161084642c42df85d5207614742da860a8a3b147485b460b8096252c05f80bb20ce08f404d860b22723d82330c03d056e1b842a486ef0daa42dc35e864f07922ddc85983eb051d16d685281e503f640ec2da8e6c8c07180c24680c32355185e7b0903b1a32016c97c45e583b239b2298d0b503ca429226fd0a520760bfc85142b78dc20adc6e385490dde1b4c01e86170fe2123c2f242b78dc214c43f884df056e3754047845913c5137e37085310cce123c2a486ef0da600f433084df0dae0a040258ab7017d1b5e2a486d68cc3037447f9373013e4bcc10a44df8dc214c433385490dde1b4c24786d9007a185c34886470baa137c14085f30cc22cc2370c0e90d161b8237cd39b16251ba648b8713120d1b8607486bd007a4e0431e86450c82030c34946dd8752060a36bc6ef2466137e0d38878824f04b409384de8d9b358c36687150e262d9a366cb630e222d9235ec193032e0372355cb1d16261c5458d438387062d72352cb3b16621c5459c4639834e02fa298c03d0b9203a432786390a6218f41e589410d22064c3494531879200f42e480e90a621a2c35246a7832e186c42646a58c0a1fc49c04473967611cc59e4697963a19b69d58b1e8a630f2401e85c90bfe19b40cb88930a624e02336c0dd0502080402593190cd918e615b85ff0c721b4c37785490a311a4606e861b16d11a3e22a8eee856f27b44f382b713c51a264e58d2d030517ce02585f30176026c2b3466d8ace279a330cb3b0e222cf231cc9f713f21c444f64631948608620f6c1ed03aa078481341ed9fea07b482b46298fda2e9230ed055089e414a309c23d189117e630d8d3f288e4ab411d45f384de1b322f2c647092614043da45db903207022acc6450186190431e85590b8e47548cf849d12cd171606a922126e116d62ea82d68acf159c7af82871ead159e14585b48acb084c2ea94508a8f2f7c5ed8be327c62f721d9c04527b10d6622a845321620d648594333a47e060a028c2ab13cd00f6199865f0cc642dc028803d1e220ecc22a842921610ece8b0837988aa42c201ec333214a0de432f8663216e42e4028894b279617d4833823d21621684074814505da0ba4425884f1f2e428c8aa874f007a38f41d98f61218639b2298c549260d0de619980510cbe18048b090b1040240ec1068e6d03a642e485b851d0127) (ReplayFast.packedGroup 6 0x1d7c05f85b51582182408a878700c3018402c804d01271db43c240619c9a098c714402b8ace3462014cd9b005200ac32f80610c8a18f432080c3012501860308584834742dc81d90b5214a3d84833816d8b2e1492049c6bd07e100ae015816d0b9210343278029071e068c04986e083471724206864f1e8905b601580290cc610c441b802b0052198c03086bd0d620f24418816d008a4f0c9d683da82db4bcc47f41459ba637441ba402b9b3600aa083d3150b5d00ae0148061005600f435e80e9020e161431e8cb30c8206c43494107801624ec358863d0e8500ae01580290cbd00ae6cd802900c200ac083864f20aa172435e83c90c0a288444e858526064d9a083cd9b0056416c0148e5500c203a408382ed20923e1c08d85851392451441b84dd2229041e82c838918763fd2015cd9b005503b68a286b080570184014803d001600ac50c85851442288c1f092df076219142768a1513f6284c5228a1c812701842f98a128057024c01585b100c200a435e803d0016198c076828114320f841f2810702d616bc661848d08e223841928584820f0f5c50940ed812600ac9e5826f0096018405d809b0ace284a049c0291cda42dc01580610126193c859826900964f2c13793191a32284a049d0b9012603867888359216d013630486fd05520b4a015c02900c2041c0158e8701c20f8447f80dd013e02fc98b80ed009250f4177402b8052018408380e107c200a403080e101ba23fc98b802b009a051405f80ed0c363b641d5858481db23fc02680ec828b393412b8e810b4643dc3c1872f0c4a113c3048e830c9e3a22083c0dd11fe39b485280e107c203a485b900d0b4600f40059317006200440248f970236068c3bc877f02da1efc85183390cde0d5c98740e1820a00f201dc03b03c2077c7424065a076122c72a406183ae0a3c17e8e55008a36646cb80292076416435e904903ee415c2d893c3047a018435985fd011e022c267845d003a1b048d5901520ba181c2cf8625109e21848af867d0cd615c4173904480c303a401481d7051e0bf472a9049207607dc82b8065008a018417682e9278640ec82c86bd180e1a54070901520a61684347823d008a09bc49e9035028a212c8aa888d1d2e3d5a032c02920b20194083873d081a1872032c5b1008a36646cb802906e610c4047808b11c23ecc032812685fb00a4147848b20750a3e0eb802905fa0a3c0f4830303c2077402283e51bc6379486a85fd011e133c22e81290d820b1c80a83859f32436c25190d0860737446e981e9008a0f9485281e5216a17f404784cf08ba04a436082c7202a459a147c2fd03ae00a41fe828f070a07840ee90d50502011403085b127864eb41f083e51e46435c6f1856b1ed20a441a98183025a13342168da0851f0bf41fe802903ae0a3c0f081dd21aa00a40228061279616c413793ad07c20f9486b8de320fa0a1c1a98183025a172c266840d08622ef2147c531216e4294181873d2166103414743fd805207a217ecd9b03ae00a40f482fd06e60ff40f081dd21aa01142d893c308624eb4047808b11c201946f181271fa50ff60f4838586e614c46e88dd3008a16c4218808f011623840328375824e3f2a1b9c73d0cce103437042fd8052075c0f482fd06e607840ee90d5020f4f2c13781070b710dce17e81e9214a0c0e02281e5216a20c405d42fd83d21cf4333840d1e8a07745e4426988a63c420f4c1e903be12920f4ce6d03c642920ebc02903ae40ec7fa81e92091075e01481d707fa40320ebc1d703aa42920f3c10d0bca40320ecc0591821041e022864f08620dcc0c740cf8d2a1d4a01cc2a9054e2b0426b87868053366c0748029059600e408391410b7635fc0ec80cf0cb61d3c2c241d981d216ec0d980150d0a064c1e5931f0da6171c13985210c42484a067c03900520b2c08380e90b7635fc1748c070ebe033c328838510021f447d083df06364d04181837503f6079c82440cf820e00a416580e90b7635fc17491410ebe00e40678bfd063609cc9a0830306ea15bc0f18da6819f00e401482cb020e1d7c1ef8fa104e60ea43e48fb31fca3b1c7f38f4f019e3f82083c02905961d7c01c82830ed2041c329865b15821e3c3c2870905522e3c23980b50fd9041e01482cb00721d7c083878f0181041e01c828300520b2c3709351020e4a9480b800f126e48ca083c03900520b2c3af8769158207645c78790805300a40838269059d041e0748029032e0bf4083854705fb0bf4328872485fb00e40ec865b0e49076632e86e112f216a48fb82fd03b240a42298edc85fb3a1c2298e28805300e41418029027b064c0748547020f1694355810580162862014c6a500720a0c0c980e9180e16e42dd82ed027a011499f805f05d2041404586850fa200a42e39145230a31c48d040298a0e1a2c34a828303261b34261800b0052088405384a101aa041c0988c710e3a41ec32987530a3904f601c828301d216ec2dc86a5032620d417e86510ca62504998813d107331c47d942fd85fa461241ac0e90d161f523fcc64310991f56366800b053729cc53a870f14e104f63ea8c710536079c09e47d59fc6079c72146a580720a0c0c980e90b7616e40c78651170e1fe4342868b0d76171c2fbc6cd001629ca2dcc0e9032616e42d286a5001628fa2dcc0e90d1618a22a3cd9b0d61)) (q (ReplayFast.packedGroup 6 0x68c02d90568133001482c8039207600f4005802903a6026447f8eef04ba069482b90490d76016e16287a3224617a420a805a834b416477788ff23ee115402d90550852414a04cc1a5000a416401c803d001600a40e9809903b2252c0fb81ac8133026401c81d7005106b681d9035048a3d5c0158315111906960028039007a002c0d1905720921aec53941a3807200a40d1820d071d068e01c80290432001482c80390052026447f8eef0c02016e22a916120a5016649b86ee800b00a401c86bd00b600141408059034623fc022820d0d8a16ec1f2868907c200f4333865f0902186c30181a5030649248d588a7115a232c44c8aab117d06960bc83a9034a02220d1c05b005235b402c419b86a627fa02cc039000a0a0402c865f0cce00a40cd82290431066e02c80390cce001447f805b0052074c10c9353035a066c1f083e5022a0a441a980e10306021496d41159ee611547b640e19492291c3878a4a80b300e4002805900b623fc01483e507c205ac062860106fa083401e916101c204541498209007a002c01481d300c243d422a90e8822b29245238a4113fe151424484ed0229038607088fe822b1cac2af40598052180401c800511fe083401e800b03a6458408a81a3058a1e8c3c4805907ae0a443278f731eda113c7b74059800a00a401c88ff0c02458401e800b0dc2193c10680588347068c1488f7304ba3a920d1c2c30f461e240d182098c9e1b8208ad0b71cda3d847a2864f092642e423082ab022907de04d8630800b026401c803d001600a40e981d7000a076601c80290132084c0ebc20d05b106f627586f0816f14dc1ad80a91ce9001605f894b218608f40024099805200e484d80be80c312bc2ca809880b3074c07482e9016e01641bd806121e9068e04c850f04ba0dec87a40999c520dec79b405b8072014c01480990346016a0dac00b14e2274c16380e51c29068e47f81b5245216ec32f82810c3600f400586bd034622ec8d541a3a242068a0dac1b50ccd066e7998f351d4a4cbc2cb819a836b23fc01e800b26a602420d7cf331d4a4cbc5e5409194e6369c35d90ef01223cca0d6d0b706f23c4202dc0390132016a0d1c2810cbe186c333803d00161af424988bb0ff104761f98a6a813300e4029802911fe069c014803900a623fc1068601007a074c3af80990c9e02d42498f111e6a38a479b8461095e045630482be813323fc01e800b0d7a22ec30c836f0dc101863e781bc800b00ac0d182bd0f461e7c3c4915500c215cc7b98f7118ce170c00281bc80c3423c0d78f5e80b70864014405380a618e4014405380720e3c0148211007300a4166803920b2045482b85970052074c164875f05a61984777820904a2395482490350d76016c0298f5709ae416c1e985e3108a1efc19f83d110724142029c74720a6014c2de83b500b9016e08b81ac809b09d489e4039822a00a416482d3013200e48778f35009a135c1348060809b380c70282c90c3e0b340e98f73009a082474390d70d76095c3a382ab054e439c87a90df00a616f480b893706b5013616481d3036a435a01cc0290592026416982cd022a074c02d84d71bf200e4104811d00b207642e18597009a00b40eb86bb0bc620fc42391690e6e4e2418082ff00e2045c0c48fdd1fa1075e02c81d718e23f4a026c5970b863cdc791932f009a178c17e883f05fe45a488541d980b243c402690dd02a731c47f1411d89ae38a474480610552024e1078e7e80c328c43af403989ae1d7c0e988a1158201842ce85c30ebe135c56090bd0c0e02940e9805f03be034c35d84610bc620fc410863b0072024a02dc09905a600a416682c9022a074c0fb8209023a194c80b805b00b2095c0a985c30b2e08b435d85e3107e211c8b4873727120c0417f82fd005a076420e8071022e06247f042fd9e3e0d5c796422d9e461fa486941539ee2435415390dd1fc60d5c0c390c5045a30f417f8a57149e1c4c52d405b9d0a38cc73b85c30b2e016c35d82570bc60a9c41f8e7f22d20d5c88582ff1ce50476014811505a602640fb8209059a074c17e82570f2a170c2cb811d0d76178c41f916927120bfc0a982e901d10bf67428e331cee3a242cb805b0d760aac97c41f785921d7c0e988a103be06d63af878700b616742e186bb25f2178c01c86d7107e1e1480b916906ae442c17f880281330b4c01482c90ebe0b3408a81d305062004104809921223a1c79a90d700b21aec0da90f50ca643b420e8411182106d614f825681330264169802905921d7c08a88010b860a0c10481d30b2e0c0c2f1883f22d205b49c4818b06024d046388fa083170bf4791416d9c52094472f409980520b243af82cd05a6062c0af81151002170c0e9816d212202647b9416d80520b4c141820905921d7c08a8801059a074c2cb816d00b20c0c97c818f0ca607dc20e81b504c60172181c6bb265e0bf6128907c82db3a1472f8e3302da39da08ac029022a082c164875f017e1da208ac029022a0c2a134c2690af1033604a8189030e045c0af80cd12f5045601482d3022a3cd416685ff016a1462169c029051f4ad4185426998e23f9208ac1150051033606687450e65098e08b818884af28fc00589e6841f31c472141f79ede0a7484641e1847a0b520efd01904c63c8a0ebd0d9009a433a08ac20f0416074c164865b0ca2) (q (ReplayFast.packedGroup 6 0xbb43d64077a6260422024ca57151e0284505402980620374023800500520f941f083dd0cbe074c06e88ff013e198c2fa85cf009202fa014c0310cbe001401488fe80d70ab4857405980d639b2023c005008e016432280c30c7a17540ca83f080d73d8485290b1216a1aec3a3404da3562de2023c031000a197c02388ff040216c40268059806200f40058d9b0535014e1008431008a4aa2024c23d05c6067c7368e4d077e3a22023c047013e0014018865f0cc6067c4a5804900a6016425f93a080b30014018865f00a6011c4a58663033e01240ca813924764fb454d405380920014018865f07920136a3681390b9e06548cf93ed1a0d0126023894b013e087400280310cbe198c0cf80af0902173c01e800b032a0f2402685ff0c0202fc26180e9180e4eb42d680bb0cea147c29085390a96124c0248053086a4e84238862900b206240dc877509a61384168866f00ee08840a081590ec2218c3e2882d069e157c1cd8cba80b3044c0b9812f063235ca029c47f247e06d2026c0310cbe00a400240478062197c06e803980960014100911b275d00c602380050072307416482cd0ebe00c41c081c109ae405c61e80588063011c0028203040a074c01c8c1d009a40a487790d71d0e43d4018859d078101360028039008e0b240268819040a1d7c1668c1d00d622840ef86bb0bee34b4029406b851e011a026c04705921d7c16680050072307402687050bae074400b80bd04662f9402cc187027d013602382c90072001442b861f0406081404581d1001a005c03580bd046608dc7d7857f009a197402c8700811700e4002804705921d7c1668c1d0afa160c2eb837f046a08dc007804d2492014e0c4813e809b011c0028205059a1b3436c80590121011e02380050072307402683810fea1754460880726e64d8c32980cf1e6a0734743846105963dcc9ad805500d2014c29980cd02e1013604582cb0099022e02390f5000a00e460e90291c063814167823d04d604f4877865d0b820764743809900c64ed413c85d90bae014c089808b0f96003c217823b011e049c74a4053830e3f92023c0050072307402682cb008e1fd42ea88070d62073400e86a6808f0134023806d00a600e404984bf002e068a049c06d007209ac165813d000a30740494053807209ac165813d000a30741178092808f00e4026826b059604f40028099008e10d48208583087a514a023c04d007209ac09e823d000a307402393b500a5011e02682cb007209ac09e80990cba00142c185d90bae071c0a9808b001e011c11d8c3d030e3b1c22a8fde8117022c043842f021630fc37793ad0a3e102a0a9c04d007209ac09e823d000a3074029ce291c9a3a240a980530f05054e01c804d04d604f40028c1d03de121a04cc005007230749c593b3039208bc6728e8919c638cc034937501320ab473f83bd031214240f786b0827b00140ca85cf185e196c9d78139001a0f242d689370dc1033e2ea9447254901360028039059e1dec603804d039a005c4068232809b301c2c1880d046900e60269091000a00e4141813d02a60b2c0674153800a00e414181fd02a617541114153800a00e414181fd03960134848813d0cba43d43af91410f3643bc79a82cf04121c2c743841b02a63dcc03390410f8e15f41d681b32682003c15186fd01a612346344153854a28c209ec1fd0ca2196c87a90ed16ea08f4231404d827a00e4141804d05961944067c0e91b36146406780918016024209ec00500720a0c0fe804d0baa073400e800d032a07dc0d9405d9afe15f416b404d800a05b401c828303fa017402682cb03160314036813d0b72054c0fd90d920fa0a8c1cf819d030d054e87881530fb9062e141813d0b721f6c0fd8124809b01740028039050607f432e804d00c60ecc022808b05ae4ecc283810b084a175c61f8135034901360b6803905060b2c0c5804d0b71062e3ac85b882db00e43af800505060174104816d100207f410781cb0316088e0e6800d0d1a06ca0c5c2fb078e1d7c14191410f36106c2cb857d0b7e06cc027885903160c0c08d833d0a361782107c039000a209c1414209832a361c6bf857d03ef15fc1f8405d800a30bc09c8039050616c42e7819501d216b42118bd90d2500e605f82c90072424405f8275205208f4002805d0ca21754460865321de073474390ed00aa088c01881f3083a4efa02ec2cb04ea40a411e8e031c0a001487a805d21de19742e081d91d0e256c3b193b52766042c217858c83b307cc3b286b30d6203b40ebc6ad28dd017632d846321d900e683a803880830e940e840398082194c00288c10072075c0e981fd05921d7c3b387eb04960adc20e86bb00ba098c4f941d7808200140d6c5d5074a073202dcd2d12360742026ce5f00b63a22020c28f00721974002804101361d24391804d012707bc2a3405b8546024a020c0390cba0ac400282cf04ea016c4ad8763276a4ecc0208527021610bc9d681a58dde147c2c6405b800a016c1d281a3800a07240e686af2289016e1d2823d00b607342df8099034643c4815876503e61acc35841a3847a068c7b88f5103e630ea0d1c23d054a3ffc84787650d76462204cc1ef0fc5016e23a8e890f32014e3978706807300141028029874a4eba002c0990d66001482c8039207600f4005802903a6014c47f8eef04ba) (ReplayFast.packedGroup 6 0x1f42003c005009a068c022810d027a02fc00d864d0b6e06cc1f283e103a6064c1e3864b0c92183c01c81ab046e01dc0558c490db20ea41ab836f033a060ca1882f30dce1a4c2e885d3028a001c05b8d991c020fec69b41ab800a006c02681a3008a0434326802b01c10136002801b0c9a1d7c05f92dd0c92011c0d18213000a18ac0cb86490c1e161402683ce835319343248212834b423c1218f328347001400d864d0c9200ec10c8c4b0b09063e5ed8beb0e262f9a09ec0050036192462587d4810b002c4d24065847e422a01cc3ed07de0b7a00dc005003600e40cb81150c5e008c1e740618c2a0e1a01cc039031e018409e81a30036001413885b70c2a065c11b802300ca006c00282710432074c4a5866526a60f941f08973033a1d7c04286dd10a90216002861507c208dc011821907ca25cc0cb8085286212c424982c725aa39e420786930de60e120d1c01b000a018413887d5021a067e00783ce833b3c4477781af1e5d063e002865904b6006c03085b7007218540cb813d059a1f548d584e908f104f6002801b00c209c4029c5b700a501c600b92b880c300e4030821300e1022e1fd8ea480e300e40308047000a18bc3af862b003618540cb8071011604f411b804d80460134940413d800a01541e3818e8117018401c80470b0901c601c8061008e4e5a030c0050c5600e400d8615032e196412d806100cb13dc3624061a6b218bc3af861500c20b341bf808b027a182a030c7250b09014e30a87508073001401c801b04e2014ca33806100ca01c2030c005003600e402982710caa096c4a5819d078e519c3af819f03a6018405a9380833f01942c2419d833a17fc3ea419d84e216ac30a81970366003c28687d50bda1a042c940538036001401c82710b56185410587508073001431780050caa096c32b819d0072006c30a819700a617c4300856b046e005c007801f0bf6104c00286150cae08dc00780170ebe4f7c68081970b56164c03a83e5011204a43388126813f0f8403bc3a71891014e002865504b600e400d8615032e067c2bb80050cae01dc4bc86550b0a519404f845100a5067e30a9281046d06763ea80390036001430a81970b56195412d91ab0bfe001430a81970fcd027e7888eef03aa3b7203bc09f23b901066bc8dd104aa343a01cc0050c5e00e403b804100e31d7c00d8071078e17fc05f818f80c2026605a89e280e317f400286550bfe065c53f807101324fd45ef927517b501de32b80048073001432b8211000a195c02085848037001400d803900ee011408640778072312c002801b033a00e432b8d6d12be195412d83c70326189c53f862f021a4dbc3a982c70ebe013c8b3816d00ee090c0c7410d8b6e18bc92681b2807700ec086903a833b00e4625803924860674002801b0bfe18bc32a895f0ebe4f0c0328071013201dc859419d986600e2086c03b0219063e81a81dd20f904360fc8e548073001400d8193007204340c5ccb3036204520b6ceb71e5e128c79c407780ee0b0c3d187890f56090c3db406583d20192086c16d000a18bc3af810d00ee03820b9c6bb25a905c68598451216105b6002801b012309ec05f4039800a006c086816d0072012c0c9862f228a1d7c92b8077114d00e60b6810d027200e203bc0770eae090c04840619e220184777416d800a18bc3af810d0c5201dc15a829a8097012c90f413d816a1b32086c005021a001400d865904b609dc2db819303660034007813d02da03440b883b1263505c609e87a101c105b6002815984ee0b3a09ec0050036064c0c7815701c1043616687af0115024681a8293212500e6002802b0121006e0868039000a0b3432b865904b605b40b8801b02da1e840028039059a04f4164875f0cb205b40b8825b02b105c63d0808a82db00e416480050cb204f412d8657059a063c045801b031e1d7c01c800502b31f7c313862b235649240a9c1890199022e314808b02ad04f6147803880371a8410b8f4d0d96006c2344115a4ae4512086c1070009042631780048073001401c810780aa05ba06ed0271e66092484740cfa04242241248f2c807300e43d78a12819b3eb476340bda61a1bb201cc0050c5e00e405f816e81331ac403885fd17c212245ed40938ebe0ad450c4091a28a495c045c97112de1c544ba4077a076419c14f90b880e3002c37c40558c5e02fa029d0b315864152023c1ed20764d1485a404183ce043481d403d8c5e0b3a01cc6570e4900de69f803387ea2fa2018c459216a42940fd8e6c805307ac8068e6d03e642d2002c03700820014023802900620f84029828100d206a401c86670baa065401983eb26aa06ac213848d09324dcc1d583af0e06247a019c005006e010402981ff0a9e00c401e800b0082074c01b800503fe00e402383e100520f940838053050201a411e8059058a1e8c39a85d5006601dc0e8801700aa39d403883a9022e060a03bc03300620f944e58183022e01c402b81151d4900ce019802d1e5d01a60e083a7202d014e01b804b008202fc0238031156d010600280290baa011c01880410bf20a02020c005035a00a201cc037000a00a42ea8047006208042fc8031050200e401bc0050052011c01888ff0d2217541f083a7008100a600280310cbe198c0148053008e16c410085cf07ca4ebc68380691396060c03b8605006e))))) (q (q (q (ReplayFast.packedGroup 6 0x5e53d806f13b9001e5ac806f153d001602b822a80070014003801b0052080c01e8007003600a41018003276a17649d9800506a223049ac8c2f1012005c32c82cb00621d7c1d68903019e037407a86fd030a1aec548403181aa4ff405384768053001400d8007032a055c01887d50036001c002864d0cb2096c31381950c5e00c4014800326b215dc05f81530ebd00c60148003000a006c9ac8007185e065432c82cd0596055c9c5875f00aa013406e8d71083a00c40f78584806344940f78a1a8053001c001801b000a00a40fe8158805307f413b81cb2082175c2db81b30696013c0079141185e019c04986590f8e034c21b918f02262ab4823850b0a561f2a00dc005000e000c00d80290062019c9d793630cca18bc49f874902dd00c6820857d035500a6003801b000641042eb8067275e012c9b18195000a0244018895f27be00a4076862f14fe19943af830700764c14246818e8063001c00d800326c60244820858700ce4ebc0028031008e05ba018c04b0036001431780308097006c0018007000a18bc49f938b017e05bc4e587c68037000c002801b020e011e3178c288037000c002804b249a001c0018067032a001400d80470faa1b4c08a93ed0f81011e0ae87d50c8a254c06a401b8c4e18bc00d82010b6e019c0ca83e507c205a42d7816b01a2330c0538047031649648b08059038a1ec43ae40598ebe0f1436c8dc306d20ba417382c70d72459c0b68fc30349011e0ca85d502ba21ac21186932431006e1388c28802f4ed42eb8063275e016c4084003800e000c0318005002e080c4608351276a09e49d993af027202442ec85d70c5e19643af82cf008e02fc00d826d0fca289c9548087025a10cc05681271c0234440b98de480371d7c06e80f5059e061435d80cd07be033c37e8c6f00ba2fda00bc00700060654002801700364ed42c385d50c5e04249da857d19c209e405f816f00ca0f8200dc017000e0654002801b027204240038003040e006c33280050c4e18bc1f083e500aa07fc031816f10aa01dc30f83a927c20c440c1401b800a189c317862b0006001c0ff8207002e06542ea85650c9600e43ae842300361f542ed810680371aa424e875f00c60f8404b80770ce605bc29486e70139005e003800300c6001400b93b504f24ebc2c38046802f000c00382071895000e002862f017e00140038195002e055c001862f0c9a195c3af810d0b0a03840f78c1d00b9005e00b8003000a189c315810d000e017c04887d4802f000c002862f0ebe189c315810d000e017c048858501c20acc0198f61217201940354003800a18bc05f810d000e0654002800302ae0b343ea4003821a001c0ca8005002e1f5409e810d002e1f5436981d3000a18bc3af80070c92192c2ed92dd04ae0dbc00d843700b2270c15a800314d5005e002862f021a001c0ca8069031603840198855079e187c00b81450cca4ab40e893e10bb2124c36c83e107ca086c1d4836f024a10e20a2c5cf1a4501a60e980050c5e1d7c313862b021a001c0ca85d50c92192c01c875d08461a0c163927d07ca086c034836f086e01640d281a30ab2142c0958693028a1ae20d1c0e11386000c53c8a7d0e1e29ea092c5070305006e00d90b4821b001431780bf249a00143178007032a29fc313810d0cae193432c8093058e04e40f78e39024a286c23e878d143904369268005000e04349d78c4a821b18bc0068017021a0f3c0b7419d86a6192401941459f8605b209ec139022904967a68946808f06547a68c192356207201dc047269e106c01d4109822a1f52023c0471cd9026e6428a7a8063001c0ca80050b6e06cc02280310d621b243138c1880bb1f6c09281fb03e21d6402e80f51ea20a947ff409396ea312a048c1d72289019603b877a80bf175469f87b11e85013602f8e28808f397c11f8e4c8077408c03290b080373dc4145908e800f001c00d86450076011c002930501360034967404780360014324864d009a011c01d93df0056284c026801b03520012026c005012200ee003801b0c8a0014326803b009a05bc113800500361934026816f0c92011c1098092809b001c0c980050036192c4a085b72662013432285af0c1e47542e2864d02122ca2026c0050b6e00ec02281a3000a006c3268007009a18bc12b81ad005501360e9864d0c96064c4a085b70c1e475432483c71c9e18bc3af9017009900ee00380050036192c4a086450c921934307803b027a08540b7889b0126171426b862d23a9024e003801b1426191450e8a21000a192c324864d0c1e051480b87e105aa024c97389fa828b08f42428144827b001400d864d0c96001c4a086450c1e064c2db91d5266206742e280d50b5e0ec409e8256833b00142db801b0c9a192401d860f033a284c01582710ea106b63078c49032e192c4a086410a6a1d720d5c045034718bc0d9419d800a006c324864d043105168598f6f21d619e482a4085810a243a09ecfb31f960a1c7df40b795ce0cbc63d408ba1163e34251909480bf397c1248e4c800f00143178006809b013402f903b1ec242d483390a50b8644ac35d878b0c2e1efc2cc833b21760ba426f405f834a090c81a83fb1ebd01367888eef01163cca003c13d000a006c326804d0b6e068c1f083e50326192c00384d700be05ac2d78169124621ac3d883c505c2) (ReplayFast.packedGroup 6 0x292a021c0f1025e011402182f880d3002416380370aba395c03488d911aa0242034c03701aa138c29f855d024a03bc08180a10746204c3b784810bd6248c034809081df157445488ad012103562ae8899112a0246289893080d306640c9849e80130244163800900d204ec27180ef14ce22cc45790030f660df451e8a4d220e253c3b892bf091212148d880e514be298428b89d10572285a048c00901de048203ec09d126101a601b8a0280130b1c271853f0aba024406a868d00121ecc060837d027a03ec1ef875f25d218bc33a868500d248e4081876f102617ac24084a90cc6038c95185c680d322a42e38149228a198c32f8a5109ba12042188ab91c29002606a80910222050416380370a7e157407d875f26660f14999837d0c5e301c97484e3021e2574084870f00122a14064887b02c5002646c88d50cea1a340a48a7d00d212842468009088a01f2084c675092a153454886d102121dbc89485eb103620ac97e844924f5042646888cd0cea31445e280c51506052453d844323da190c34940d5806e15740c1813c8123044416380370aba1a3444a8a0d01221c3c50787b3018227fc500813d01f60f7c3af92e90c5e4f9447a86750d0a042429089fb0292171c19681b7140e496481c904f01aa0a647aa4091828200dc29f89c701ca1c3c50787b314020cbc07e80911cce0dc40b4c675184105260a48a8881df05a404ecabb0d1633646cd91e728e24934077869f05ca02720b4c0370aba24c2088c55d012703ec1c84037822204340058169006e024c31a40378016043401b8a7482d30444086800b14b900de2ae810d0dea1f5408680370222101c02541538c5e069c164827e822304342ae8153022200840098193032e18bc81b415b818625042378138822300dc258811082b314242d28abc82a750a40014149905a17ac3a54111829213b4359810d0aba000ca148341006e14fc2a6800b0d1a4ba4342815902a6254c9f285c70a424614a178a4f147e23d40d0837d092a28645368441215a20ac8ed8349022105662ae8037021a0d04001942902921acc97486850d1a002c1fc815912a6171c8a2942f007a293c51f88f507e62864a3788e11a35056635981538aba1f520a4c10d0aba000ca14800b021a51c45394147955e0a12086ccb3021905161668ec2821b00dc0bc8db3186a043209ed34b027904861fb8a66821b15749a580030ebe04341b8812081bf091c760409da68e16dc51a40378aba002c04e803701be51c436993e525d245f42908675037e0b1c0a2863f0bd620b404b90ad034229b20a2c09d0016274a06fc55d28e21f5201bc0370fc2002c04e8a2d0aba000c1b8804a806f02742ae87d5006e027406f84ef10fa0524005924d0db20cc49ee8145196e31844d18c7917be480c07e80630a0a32b20a2c0e502921b649ee800b0aba48f445d92030a0a3faa06fc0370016027451688e911d61a2c198920301d22b942828623016a2b8c1f9848908b61ff44168a88806f002c04e8a2d0aba00dc0018371044100de01b800b013a28b42ae800306e226444c7868b01d21a3453f8627192a46ac0728abf247a324a01bc00b013a28b42ae80de805700dc015414390aa47a206fc0fb15b1027604e82cd01be069c97292d71396276206fc09d059a4b041f083a901be1574086800281bf493406f413d81f61d7a06fc0df02431c3c53340df8aba1c3c07d8a36813b037c165809d196651c497489cb0cea1a5416389df0c7e2a4440b81cf2462296a04ec0df013a0ea4999409d81be4ba434a82c7092a19d4a38853f0a9a0274072863f0e1e385440788170ed6299c0a086d121e6112c3ec409d81be51c404e41099a7e341c32f40df824205241d492a70fc204243af813d25361b646e183e1017e02d41b28367058e050c0728a9101be3ad419b832f17a1037e17580df033e03a20a1c14515ae2ad49a48ad0827b1c3c09083a9254e042409e929b144629642ba8a4882431d7c2ae81210e1e32cc07d8a6882431d7c0a183ad0242051c1ef855d096630cc001837117ae0cac63a41478ebe157461980fb15bd04863af81470286157409080fb14cd04861f2816b0d1a0eb46258d9b0d16048405f85fd1a0e21540ce8a35058e023c96e837101ca0b9c50b8a2b1d5d051e3af855d00060dc44e8414598662c020a1c1432536299a0a1c75f0aba03ea09ed29b13b900ee0a1803b171101ae241806a816f507c05b412d988a130202cc48300b1049e2b49160824b49341e64123a5ba143477941218d161a0c2a584fb10664d1c0c991ba82230cb4182410d94d20dc451c4109a71607240888e8a820f0ea41f040fb86e2000a076c21f167501a62838068812f14fc04b855f01c3122453540d79222002c4d340ad98f6002c5a240a79bf2051c119409d8e1e277204bc4e32749024e0cc819706d6263a048d1930241021e31f82c6810700340229191043101ae1f984e5080a0d7a02cc3f30a820162034c10b01e2020c0994067a2960b1a032c6550d89018e195806f0f3a4a24091402989ca00a202fc6750e95017624184b90ff6443202dc3f301ca0d8c889815a80b31014437404d8aa6040c34d80d7247100c629d86b70061012e52e800b13d5011e502800b13c100f6535800b13dd00ee26b8174806303ec09d854301ca464c8fc40298a821b0a00dc58d2081)) (q (ReplayFast.packedGroup 6 0x2408f86d9024208dc04b41218042162c011823707520e6208fc02102661d7a088c0c309b225ac08f811102fa22ea08fc04311b9044e02184c2812f030c1f783ed012d02e608181bc8087010c05c89b701ad02e605c8043018651244d6800b122d02e664d80438042005401180b901860fbc2c583ed046e010c04bc9231986047c23f40438b1600840118237002a02e42c08043012e0a0416681b30225025e1f080898cb2193412d40438b1600840118237002a02e43af80430b0e160400e83ad03a2025c08f803919fa05ac0448d6d036604843268a0882430084089411f8c96194c14040978752008400a802301721d7c02180c307de160400e825b24b202246b681b30046048c32c81128087048471b809700421d7c090858b0046000c11b8042812f048471b83eb20f2142406185571996035c08f812d001624844be8137135a0284894882b0716025a09bd449018504b60908e3701ae030c48387132892245a08fc1211c6e035c08f812c8243048408f817b02f2035c096c0370dd10486203812102fe00843af812d122204ce07d8996825b0fac83c80091125048608881868227162c011823705050446061848f1245043e3938008821712c400441099932002c5a641079272002c47d40d396de002c581409d9782002c5864019803212c42ae87b301aa0274069870f02e9034e2ae8048817f02fc130825f1d9d02fe75e82651f55010e1f282cd004202fc3158055171a3b041238ebd036615ec02140bf81d215ec4f9407d817e3bca00cc0d50aba006494e807c814f090475884a31e01006e12c824d1f12128c834401982121ec406a87b300421d7c2ae868d00320eb408989cb176e029c93e80bf0036195c32c864d04b61d743578323063e071c08380d302220652083c2e9006a129c0bb40d38aba000c4f180d301be097c96a83371ff9037e76a8efb03e23c12069c24d048e3b6c7738edf066e1bf45b3403585d206cc4f2800f208e034a00dc1130ab6301c07488e302ee0ba401a84cb00360c6a00cc55d0d1a000c010875f034a060c1f282cd020e1cec3af80bf0032037c5c6826504be37b41398faa81bf3ab4762811b1c3e35fc9408ebd0466037a00cc0bf0ebe253400c92d3046603447d08b8d1d36195c32c864d1d8a3b241848ecd1d96442435d841716b1041e0108695020e28d405f918f171a0b9c992410981aa1ecc010875f0aba002407d943b0241041e43c814281df3bcc9e6824e819b3eb499280cc813703bc04d8b3e81f304245a383951615031609d923525d50086a388021018a3754165934b02fa4ba4078c6750d2a0b1c4fb8a0d0e9a2772062d2e90d2a0084024c9f700122a32010d3ad059618bc9a593330d1a4ba433a86950d0a00846ea8549188205f439c931f058e0124096810705d203c4062807a81e3123c49185e6818b1fc4096808f15d6310429685490c5e030c0cf873d0d5e158c18b83210eb603e42ee8079066e303c4f389f913c227bc0b389f0809300843178549263e4d2c0be933300920f1203dc9fb13c61d344e440218c5e0b2c0248021139601ec0d391a925ae34ac118818a80f70b2c01089cb25d21a5416380f10cea4d2c03d866d006e05346188bcc80f70b2c01089cb26964ba434a80f10cea05e40af82c702ea061409e819d0e1e30344fa402185960084078862f180e4ccc9a5804903060f1408780c500f6005455b40c581e216149a58183009203c499983c502164ba434a82c709ce0b2c010867506fa05d43878699141627d452388cb14ca04ec3688133150204dc29084a114f2177c3a583f3101e205489488750fee25b40b086ff018a12f4319941d08f504de97486850d1a18bc165819f020e190c35782e90322197a099cc01026e2f12078d2e90d0a1a349a5862f0596012465987b30306008447a85c7228a197c33184c909ba2384218813301e20bb40a34163966e1ad453b4153a14a1aec85a41078e82012611e83c706820f2c36c8dc30092310400183770fae20a438d800902c501266e182c709ce2e0c29c82cb020e4ccc36c8c4101aa0f2c9c08009148e282c52b80490ede1dc42f591b102a6145c51041a5961610ec58341a3922e00244df412d834e04b20cfc423262106764f4803714ad021e33a8695010d043657e8aa7021a2a7a0cacaff021a2a820c7c9f7006e2a320c5c3a504de4bcc4a84185938e276c08689c482eb27e40048a8e82e719d40a4416393f21c3c4fb414d82f204345584063938a27e44f489ef245613cc03189e6827b0cdc1958a58824b50ac58b407993aa01e44eb41118e1e2a7a05dcb4f089a2d32010c021002602ec22f4109873a0e5c58240ef81362cb41cd8b468137026c1c983a1169d026e5978397167902465f98037163901a67f89132808b336434591e70d3e4d1c3518f5312c20bcc3d682e52786009c664400980120b1c01b80690122026c1e580d50e1e296c09d84e312ba01144a78771257e122424291b101ca29f4542851713be0ae4512409b806e00240348091058e138c24a855d11a223341e58a9101aa296408183a30142239c34e8c4d10261dc420180e301ca1204242809b2362277454185070572110c2c2895d036e0c3c16882f305de1a143a985ef0865035636c82db074e33c4963917b006a2ff4999862702990246506870f0796283a022ca5b1232) (q (ReplayFast.packedGroup 6 0x4008c3df1f4219648f540018056152401180210ebe09340008265002e001c09a85bb0366004400782e907c60d840be814f145641ec37281a30c2214dc007800d0cb219340688447081e11f2015c0210ebe09340118007002e16ec670868b05d20bb40158e3f1c7639741ef8151018239841b08343017500ae010875f049a008c00380170d2a1a2c17482ed005602f41ef80c106c200d205ecfdb1ef100ae010875f049a008c00b85bb19c21a2c176802b025e3de47de8151153e2a74549832d00322a5a015c023000e008400b869505d21d7c1ef83610056002405e402b8042005c34582e907be0d84060875f049a09942dd8ce105da1a5c05d907b0cae4c240d3817909a6069483b40238042005c2dd81b3001e008c2a4802b079e48ca011c007183a008400b85bb0366003c67082e905da1d7c00180230796042c13283cf17fa0f7c0978fd91c8e3e0407c8fb68217008400b80230796001c60e813505d2042c1ef92ef23922ff429780608217008400b85bb27923384176812f1d8a387c7568ebf01f3078c0314023804209ca003c023021603e40118021002e16ec0d9800f0a92001c015c50d0471001e2a491d3004600ac01080170d2a16ec0d9800f001a4f24670868b0cea001a029d06502363e22003c28107ca05fc16380d1000e19249c98052800f0f841638007006627340cd874d13cd001e16380210ebe01ec0038371016a04541598a3c822b013c78d8ef71d420a9418e4007822a001c4f541158566279a003c04f063a001c10f9065066e2712085c021002e16ec9e486850326171c1398015050103e60018023002e1a543458078814f00843af810b0f4e1a5a045cf17049a41b2027c04f1c4901e6010875f006b01249c0837107fd00ae01183e507c2008400b85bb2792338434582ed0ebe32cc1d6835302fa05e40b581cb04e600ac1408035179e018c3ad864916f606dc0ce4063802e1a54163868b05da1a5c072811480a71d6c1f2817f00f5013e1268e5a8047008400b85bb004648cc2a493c90d2a1a2c3af87a505da49a41e5804580924e040048a21065a295a011c021002e0bb493483e103960ea41e586d90b7606cc007800d2792338434a868b05d21a1433a81930ebe1b9c1e787d10a66189c0cf80d10046000c01a80210ebe01240ba93810e1e02d45238ef71dd60a74750403584b209047118efb1dd2078c2c2402387c20df41f282c700421d7c0bf91d300461d6c2ee86490b9a11fc01a82b3033627344f383c3149100d60318079027a3e52011c07b058d005e01091410ebe03a42db895f036628d4007804f096a005c1f082c700360d5c2864017804203a42db81b3001e014c2869141009e12d451a82d1001a33844af81930ebe0b1c05383df13ca30cc02285230246008c0bf91d30cb2195c3269047006a022c07c8e3102da005c511416d80421d7c0b6824d14564c2415d8371066e278a0b6cd1502da3ad42518f2a82db1adc56340f980421d7c18e8c43066a0dc45158bbf18ba2b2c19b8e26811700843af816d011628ac96a821f0de60c7473b4023804203a42db80530006011436a8023003203e2022c0e90b6e0084029875f2282257c0d9804f001e143425a82c7014e0f7c0608ce122fe000c326804501f2002400c865701363cf475c8f3b1c563d0420d87b881f300843af89f5017b0dc4532404587be030425a80210ebe09340228f8f1f263e447c586fd0d6e02f400480fb195102f66198b66808b12d416380210ebe09340608151008a421c734909d2142046c37e8b65169e2a8400c817901f1011606084a3212e398c840909f02361adc37e8b671542011462540538042450407485b70366013c25a895f0ebe1b641638053014e0f7c05e40538042014c074410b8306042c34b40a797de08941268fc11ef2128c7e3401b8d72006c8b3816d04863e34251908a8037006c0538a3a834f0d0c84c81fb20fd06963cb810b01f202ea0d1c1930b6e06cc091800f00221bb40a786110299068654e80fb15b9045655880090e6251f42d94015802a04520cfc0150689064600a85e6831700541aa4185802a15da0bdc0152355059e00a828882c30054801415d802a1d720adc015227d053600a8692829700542894147802a10aa0a1c0150bdd04fe00a91c08273005493b4137802a052a099c0150db504b600a9256824700542114121802a2ee208fc0150dc5044e00a85928223079476940ef83e2076c77640e781ce07c442f40e79fea079480c40d780421d7c126825f200a360403040c3804203bc3af40bf84c2099476d40b9a012097c7844089817e04fa021c659050500e60cb819308be039a013c25f2009008e9a38a350eee06ca00ec01501d23d342a485012375005608880430b1e126c2c885810a96005408986d30b8e20bc0ad81b0802b010c2a580150046160400e80210ebe4d0c01380890172192c3248039124613f409181b30962272c27c815d286902e609c8089008612c41f283e102d6060a013c0212686010c2a58015004e008c2c0801d24664f5414082cd03660a0a04bc37d22e60a5a021c0c307de163c2c885810222025c0d085c70da646149f6837d023e035c021800b006e25f44d080b91241010e02189150e2a241a08fccb30361025e08880430226068c04b89150e1e244204bc111022600849a1858b0046) (ReplayFast.packedGroup 6 0x442038c0010199009e06e8027049a01c2045cffd1df6097c83e407ba34a01ba020c02100821aec06e4041804201040d94071848e3b8a020c02104be093469d4005800a0f9401092b5008201c47dc8657011101c6020800507ca01c432b8fb880e300141f2804100424ad491b82cd0d663ee48fe85b102163e82031c0631e921adc79340638d6a2c9a020c00507ca0b3400080050081010e01092b50505010601091eb256a0104021816e8083473c4b58549007e250c06881a30dca02a426240339df63c3c1208f22800b026405383e102fa008401980050176250c086806f01520d742a484c5118900160198067229602640538021256a05f40bf816f0ea601443248005008205c4121908b08a24232020c16f004201440318f231e223cbc79b8efd1e6238a435b81f508320a3403d86011481001601092b5013205bc0288063014e1924019914b0ea616dc03383e102fa05fc0068071000a090477d8f010d6e07d433b807b05da180400381a0800b05bc031800d0ea600e477b87bb1e1e3c6c78a84190d6e1ae4174819500220d1c0028ea10b5e028c927840900822b6c2f8811e80e309643d4405180a202f412c824d01161aec832405182a60bdc121932d211d00ce04c80a707c2008495a817f0ac2124424786550c9616bc038816f22c212ac163813f05da00cc95a80bd00a24c240468006827f06bc0b18259017900ce0198a3105ed014695a80bd04b2093498490331f123d7483880e500a102f605e8f0f04823bea05ec0bd0d76048e1208f1680e34ad42aa8943021a01bc038835b09322534091813f1a121aec68b413f84b24c2466d8dce82474ad468787cd2611029e01092b50502029c32f86670c3615849198612814f008495a88ff0b6205f414080bb128600e42aa80a70ac2048c2d880210056184c08580a90be204fa053c0210cc61cf430d8053257a191a04cc0a7013106d61668000817f02fc794825f203902f635d8f0481330b3401092b502fe15542a487f1000200fc1418099017a06c40d9c6bb1dc6091c78241b19df6091c76d40bd8042035c12f824d0d763ff204cc08f256a07bc06e8099265d00fe2a480210aaa02f4919803f00c1029e1668021256a195c2a480010dde48cc0538282835f1bcc86a86b521b5009e0138f048347185401541658c8a0052068c0212466034447f41238b06048a0a1c6ed034603a2091c589024503262208485071a03240a18165174212f423340598c460162014c4f3005101de03b8020835b0784010402b805600820d5c501118a1a2c1c8801d01d24ad432c80388353002c0d38501111e152400e867f0d0e1ed409141a78e22069600589f683471b540ae41a1858e0fcc4ea412382ba048c377419f950628340648a48810302044e9419d88ee11f40b58a1e8177123c063802100f202ec26388c4826f04dc1b4419b96aa00dc65c419585da018c3e9403b876e00ea0b6c00b16361c5458e415198f600dc5a0414f94e200dc4f64143a25220ac3b9880b215a12dc8ce411d823a0b1a070c0e114e104f63198058826b325c0058b4a825f17c49e7411b847a1e0203ec23d00f90086010875e807708f401d4119847a1c22030c23d00c101de11e8076822b08f43bd410d847a0f3a085c23d0ea103e647a875e81a308f420040bd847a1cfa05dc23d0ea902be11e87e0814f08f443c409f847a37e203cc23d0c3d01be11e885480c708f49e14053847a405a027c23d183d010611e81b2806b08f4119402b847a08da014c48307e6150424a8029221a1fec3ff91d71cde04648654017802e008404c875e802f00843af8001015e4b747798615013e000400b870d00421d7c00080af0ef64b7200bcd0700421d7c00080af25ba3bcc30a8039005600d42fe81430d0600843af801704be096400080af25ba3bcc30a82d5008a402a01ac0210ebe005c12f800104b23fbc010875f002e097c12c8001015e3bcc96e8615201608dc0f194691c9500ae010875f002e097c00082591fde37543f8808f1c96078c8054017815e00843af800125ba3bcc0018041278e1524030401180223c341208ef8802309641269062800f001c006c04f04b209047114007800e09641268052800f1f4c12080bc8003008400b85bb2792338417680070002004400683df1d8a387c08d8eac801b00340158023002e1a5434582e901820d8403c4011801a00ac00080230042005c2dd93c919c21a2c17482ed002203041f18361006a05e426980a7034a072c7928e2b03c63bc201ac0210ebe25a40af8195021a1c3c0d04011801a000401180070042005c2dd93c919c20bb40c9875f07be3e840978ec51c3e3ab40ab865700c607ec766400d8046001c01080170b764f243af80110056000401183e302fa008400b869505d20d842a48dd5058e16ec0d9800f001a4f2467082ed22821d7c8e980d1006a01bc18e80bb017b3bec08d8eb08177087c4f580e51d320a8475c406f9c4638747158e1b1c5a0394150883c806b27441b889c48057000401180070042005c2dd93c919c20ba417680031d8e3bf478f8f231d6e38a46ea83df02360d84796834d13a1000601180070042005c2dd93c90ebe000400180110042005c34a82e906c215246ea82c70b76338433a875f23a64c245158cd30376278c03789ee800300ac010875f0046001c00b85bb2792)))) (q (q (ReplayFast.packedGroup 6 0x469c16393f5023a19d40a680e500523aec7fd8a6d05d612048e680c70c86103c0ce40238c5627b405a92b50fe2006c9fa811d1e5d006e3f8827c802f27b43f8803d0a9203a437786d900960dc40a0805b00e5004600380110042366c07486750d2a0b1c00b801b0a9248cc00289dd0e3e299a00dc69500120b1c01089db151a03ec0438a65102e03540e7923114ad005e4fb8d8f000a27da008c4b100223754024870f0022008437a89f5151a03ec0018a651b66035452b8007256a018c07480170b0a000419680be802f008495a8007059a23fc3a982e900bd00460038d9a801b222400680111172005c4678a7f0012224200bc01711ae1c3c0064017802e003424b83e91122002c45c810f0032233c45584ed009a0f2c4584017912e003401b8890801b003445c801180162242006c891001a22ac4648011000a233a008c0111baa222c9598fcf287619d444b853b058d0046010837101aa22c2006c8c91122003446b85510d3a3754445801109c213cc46284911179004607e83e7092e0fa439685eb06c62212006c00d1baa222a006c8910022233c27a800c8023222409c400d9b96225c09d81030aa6125c1f4869b0fde1dc448c88a4800f001c01580110042003432c80991b8e4b52008c021000e004402a8023001a00ac001824d04be0f7c060864d059a195c00080270172400437e8070802302d44fa400d800e005c02a802302de16dc01c80210c4e493496a800500a2000c2f88259049a044c83286830119001e0118055004218ac0178193000e1934307864b0c9201d4019800d00360bb417386b9031627942cc80110cd6457c42e916905824544022919126b6449a008c0111e3d006e01080070c1e00bc000864d0c920154015802307c20034041924d00a2064c8c782c70ea6006c174814d0dca1904097803f00fe01e4133808a807f04dc1e2817d031d0036003864d0042008c02a802f000200cc0e9864900a20f1c17d80190e36220c3de833a800f008402a8023008200fc015802f00c200cc0e983c700ee019c03d80a10caa014403a85c1000e00349a981ff011601142cd85e3107e21148b487bf270a0cfc08b818306a605ac1498ea0800f008401983c700da029400880a70d720bb4003833f0f8620942f484150836458404540a78b320a54335883b1081029601083c705d21ae414a88450f7e0b9c003833e814301040178061032619942f880a10d060572022c0451dd1028601080550046010401780610cca17c42ff807b006602360108627011a1ae435b8048811b064c0a6407b808200bc030819300f619942f886270a9205340a1407b800a1574033804100aa008c010803f00c2074c01783c70caa124403a91610b8201ec045c7bb04823c0203dc59b00f500fe01f8f0880f701ec2f1406780820154011802100c2074c01783c71e6e000c2ae800500ce1954248807522c23cbc2cd867b00f72114411871a80cf0014332851100ce17fc093807984ce3cba03bc04107c101d678281231e650186000802e808b3bac1208eee807f00fc78d4041836a00ba01fc2411e6d00be01f82cd007e00ac1ef864d230a008402a8023005600fc32680b907be018437e80a7078e195c01380410b821c5c441912300e200bc17d80450ada183406f85e2805f0084013802f011a4ecc05e402f805e05f45fa40718042157400c800300e22c7c01b802e80e302349d9808a80c3033c77f82471dbd011637e8719110621fc3de882101d60a8c06f833a807f01540b78023807e01c41f0802b008a129c01f807102f2156c010935902ee1344011854b00c1008e01082cd004604344a682f8808b00fc038855b00421b9c022935900de25640304045807e01c41f0403f808a185401f8501032e00743da8120807f011400280450042152403d802b008a05fc01f80f080e71a5416340458056060c30a8197004201140d68185004612c43a9927d00ee01bc1ab807300bf0b1c9c081750a8a002452b8a0b014204ec3b788630bd6055407184db05e6017c05d4073a702018e05a8020808b0084022861500560b349ac86570c9a0f7c08c865900f211ec086811b0306065c0c280a900de0154001807300c61b9c03a825f014a1aec6c180d6814b35dc6ba853680eb008408d807900ea029476d86bb1dc50296010811b00f2135406a8537022a03bc68b407589aa035429b802f1a2501ce96a819f1d523aac74e8ea31d4e1bf40f88bf6808b18540d680d10d66015401080731a0218541f080a50d7601dc0d1934d015602a437286e70b4e14dc03a85f10089034602a80211a0200ac0c18615032e000c0d180ab015202940c286e50dce4b5429b8d0504a633fa052c3e1034602ac052861500ee008402a80730056060c17c812902560bc4079866906260844363804480c706bc031825f0f261adc35d903080e70344039825f04b2402a068cf0f1e46094c76d407180420ea4037402b80e2185401580a9015606b402a80211ad20f941f180230cae00fc03b8ded06ae0d7408a83d909aa30cc17886970dce02d467d853680e300840a2805500e2008205cc0f5017209341238ee6817b009c0f7808b817a07c4123808a817b02f412680a703f6388205ec08b03f6392205dca79001227ba053c1b11e45028e8168f3f04be437a046c0e7011a097c126808b03ca3fb2046c1b101de) (ReplayFast.packedGroup 5 0x43f452a802e808300ec00080c10042001c06192b507be022201dd27d000e03a40108d69059a4ad403e828105da013c029809f0cbe198c10682010c02124c022847f06a60cca01cc00b006e32c2019cbd300162c42017c69501ed009e4d4800b12250076002802f09b21fc4193803d003a002c00680270c960b7200ec623111e27c40ad8015027a0b1a002c005003900be011800b0081009e0138005004622dc00a8326804f00740118df314e5007600e81ab00222a4200bc02f002e02bc95a81870a6a1a3401985c701b6009a019c193032e0332013c68d030e4ad42e38015228a009c07484dd05da04c2017c0170a061524462931f256a192c32c80390029005e00b802f02be06042a482dd07aa192c98f402f802e37cc00586df185a45fc057867503022a8c5d18b9122320cbc0e14017802e01340058a7109de22dc0c4803b008e04ec0ad8033058e00bc53980e510b6059c070404d8796062402689ec80a30f1c0c48051009b12b400589f500aa0132028c3c700a2012a02ac3c7008e002c4fa86df04ae230c06489f080a3000c1b68391001627d4026c71513ed01260ab80e8808b011425d818d04ca11aa022c515061901060d489f8807f2f840058b1a801b008c006814f13da37cc539920f006500360068a75029e1a548c34033802e0b1c0728543116e05840a3837d029e00c450282af005e0312018c01714ba27b445b8a71029e28143878a7500660b1c0188371007e0cbc52787b101b100fe072816923c900ce538870f28fa29d2017c0b513d900ae6f9802a805b002c015c1a9163d00a6051802904ca098476f40298efa4082013c1870111008e0068a74803b1524003931e8037002c00689f8802f005c00689df0da6006c4ed8549000e1bba00dc00d13be51f400489c4802f274c00589c4801b003400b800b0e2627d200bc011116e1bd400687d502961a2c926868d14fe03a4313817b157e03840478081023a4dec0328e8e801b06a400888b5116e005c359855d001a371c3f8801d14fe1c6c240848f14d619d4163811d10fe220453684e50e96497424a8745101e205440287f7087e45b42108057012a1bec31b802d0e42032c07f91d6802f00442a481a70fe2005c4e98a7323b227b402382dd018e120453684b1002211045358405027615142788699116a154400682c7023a125403586f7103e206c3ec805d01fe04043f987fb016a02c40598729083e214422b4017802206a453989ed0d321fc401e801711f211b402581410d9e151445b868d00360b1c24a80e52196203c25c8a6d091e064200bc7f1007a27b445b8549256a02d400b86230c4e008c1b88a5d1b86)) (q (ReplayFast.packedGroup 4 0x3e405b402180021a6c042815b09e2002c1948b5f0d1a000c1b688fd184219d4342874b0b8e17ac43386bf1e061774009830b0cbd007e00c800d0016001c00f83b7004211948c280af184218cc322846d0cea2d6c9f18b5e8043003438a8006803f0004025400d80020032004c00100722d42003c00b001227dc0008df31516001c09a40098002002c00c8009003e04241db91850c6619141c1401f80160064545890102b2007c9268a99167e14f424486eb00250026004801900021b4c0058b3b004e0d040ad8b610912052433a80e918420124096939901da0ad4037906a803f0ee40994019800200f2009c0130002006400586f900020274000801f01a600640058013007e03240b69449162d007e0008019002600fc08380030e2a02440078a8b06da00ca00cc0011431004e000810500022c4c009802b1639004e0008b13005a00043f88b15020e461c193815b002a059433a8125163100460008c63006e2cc2007c8fd0b4a03a2004c55d000f000c1b68390800b00043698199002600940c9802723f61a2c8be82f48003001400380012466152c00083cb002205d2000c00113d6001c074869500122992000c04100760004001802106e2001c0748c0700fa003c00c89f4801f026c003802100864ad401a809f0052003c00f83df078a) (q (ReplayFast.packedGroup 3 0x1200bc15f0d5a42b4242882b100a30b43699145003e01a2000c001002d008e000802280430004018401f8002025a00cc001008d005600088b68027000452e4011800229c2007c00114d9002600089ec800f00041dd4005834a00045394003803a00044a986d3003e0d0400180070336001400881512482003c2d28053043e493402484ff0025000ea3e800300320b1c38a8001006e241400a86330c8218f4322814d001201640744015800200dc482801502e603a2001c001003213c44a9801f06820214056815b0d3600845a98cb500060dc434688fd184219d4342874b0b8e17ac4338f0317c20c2c32f85dd0d7e) (ReplayFast.packedGroup 2 0xe80010036008a000c00700a20024002800100060aba002c009000e004c01080930009001e005801502b200140058011001200540018019001a05840038001055d00362768009027614fc3569149002e003a005c00b111e27d40ac801e8007003400589f5111e000c0b3801f8e2a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33671 : (runProg 6 (evenMask 217) (s33671,get4 s33671 0) p33671).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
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
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h38 h64 h72 h78 h87 h90 h92 h94 h102 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33671 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3675,Z7415,(R u1 Z3 1)⟩,⟨Z1019,(R (R Z4772 u8 8) u72 72),Z1019,Z1019⟩,⟨(R Z1782 u102 102),(R Z5425 u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u120 Z2673 120),(R Z6584 u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z181,Z3888,(R Z7590 u92 92),Z181⟩,⟨(R Z1145 u94 94),(R (R Z4884 u8 8) u72 72),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z2049,Z5675,Z2049,Z2049⟩,⟨(R u90 Z2976 90),(R Z6849 u94 94),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4146 u78 78),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1365,Z5055,Z1365,Z1365⟩,⟨(R u107 Z2274 107),Z6044,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3252,Z6964,Z3252,Z3252⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),Z4492,(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1574,Z5219,Z1574,Z1574⟩,⟨(R u113 Z2509 113),Z6330,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3495,(R Z7184 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3733,(R Z7453 u94 94),(R u65 Z29 65)⟩,⟨Z1057,(R (R Z4794 u8 8) u72 72),Z1057,Z1057⟩,⟨Z1859,Z5461,Z1859,Z1859⟩,⟨Z2731,Z6716,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3992 u8 8) u72 72),Z7630,(R u65 Z227 65)⟩,⟨Z1162,(R Z4920 u78 78),Z1162,Z1162⟩,⟨Z2155,Z5735,Z2155,Z2155⟩,⟨(R u107 Z3031 107),Z6889,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z588 u16 16),Z4216,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1410 u92 92),(R (R Z5088 u78 78) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2315 109),Z6110,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3319,Z6988,Z3319,Z3319⟩⟩,⟨⟨Z906,Z4556,Z906,Z906⟩,⟨Z1590,Z5267,Z1590,Z1590⟩,⟨(R u49 Z2528 49),Z6384,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3546,(R Z7294 u16 16),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,Z7509,(R u65 Z62 65)⟩,⟨Z1097,(R (R (R Z4817 u8 8) u72 72) u87 87),Z1097,Z1097⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5493,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨(R u120 Z2818 120),(R (R Z6769 u16 16) u92 92),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R Z4024 u8 8) u72 72),Z7682,(R (R Z298 u78 78) u102 102)⟩,⟨(R (R Z1225 u8 8) u56 56),Z4959,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u43 Z2225 43),Z5810,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3080,(R Z6919 u16 16),Z3080,Z3080⟩⟩,⟨⟨(R u45 Z628 45),Z4302,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1466,(R Z5128 u78 78),Z1466,Z1466⟩,⟨(R u45 (R u38 Z2334 38) 45),Z6158,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,⟨Z3378,Z7014,Z3378,Z3378⟩⟩,⟨⟨Z962,Z4726,Z962,Z962⟩,⟨(R Z1622 u87 87),(R Z5330 u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2576 49),Z6430,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3586,(R Z7325 u16 16),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3845,Z7561,(R u65 Z116 65)⟩,⟨Z1113,(R (R Z4852 u8 8) u72 72),Z1113,Z1113⟩,⟨Z1996,(R Z5545 u87 87),Z1996,Z1996⟩,⟨(R u120 Z2889 120),Z6810,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z455,Z4064,(R Z7773 u94 94),Z455⟩,⟨(R u90 Z1287 90),Z5011,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2242,(R Z5992 u92 92),Z2242,Z2242⟩,⟨(R u109 Z3150 109),Z6940,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4358,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1513 u94 94),(R Z5180 u78 78),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2476,(R Z6242 u16 16),Z2476,Z2476⟩,⟨Z3451,(R Z7109 u94 94),Z3451,Z3451⟩⟩,⟨⟨Z996,(R (R (R Z4751 u8 8) u72 72) u78 78),Z996,Z996⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z5377,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,⟨(R Z2649 u56 56),Z6522,(R Z2649 u56 56),(R Z2649 u56 56)⟩,⟨Z3618,(R (R Z7364 u16 16) u94 94),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,Z7420,(R u1 Z12 1)⟩,⟨Z1027,(R (R Z4778 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u107 Z1815 107),Z5443,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2682 49),(R Z6592 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3895 u8 8) u72 72),(R Z7597 u94 94),(R Z189 u72 72)⟩,⟨Z1150,(R (R Z4891 u8 8) u72 72),Z1150,Z1150⟩,⟨(R u38 Z2060 38),Z5693,(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R u126 Z2984 126),(R Z6853 u94 94),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4156 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1383,(R Z5070 u78 78),Z1383,Z1383⟩,⟨(R u107 Z2278 107),(R Z6062 u92 92),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R Z3261 u128 128),Z6968,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4504,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1578,(R Z5225 u87 87),Z1578,Z1578⟩,⟨(R u113 Z2515 113),Z6338,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3501,Z7215,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R Z7457 u94 94),(R u65 Z34 65)⟩,⟨Z1067,(R (R Z4801 u8 8) u72 72),Z1067,Z1067⟩,⟨Z1875,Z5467,Z1875,Z1875⟩,⟨(R u126 Z2769 126),(R Z6722 u94 94),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4002 u8 8) u72 72),(R Z7647 u92 92),(R u65 Z237 65)⟩,⟨Z1166,Z4940,Z1166,Z1166⟩,⟨Z2178,Z5746,Z2178,Z2178⟩,⟨(R u107 Z3041 107),Z6896,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z602,Z4236,Z602,Z602⟩,⟨Z1420,(R Z5099 u78 78),Z1420,Z1420⟩,⟨(R u109 Z2321 109),Z6118,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3325,(R Z6997 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z922,Z4578,Z922,Z922⟩,⟨Z1601,Z5284,Z1601,Z1601⟩,⟨(R u49 Z2532 49),Z6394,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3551,(R Z7302 u16 16),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R (R Z7522 u92 92) u94 94),(R u65 Z66 65)⟩,⟨Z1101,(R (R (R Z4823 u8 8) u72 72) u87 87),Z1101,Z1101⟩,⟨(R u38 Z1944 38),Z5500,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u120 Z2867 120),Z6780,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z320,(R (R Z4031 u8 8) u72 72),(R Z7702 u94 94),Z320⟩,⟨(R u120 Z1240 120),Z4965,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨(R u107 Z2229 107),Z5956,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3102 u92 92),(R Z6925 u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u109 Z660 109),Z4324,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1472,(R Z5138 u78 78),Z1472,Z1472⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6186,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3390,Z7029,Z3390,Z3390⟩⟩,⟨⟨(R Z983 u87 87),(R (R Z4735 u8 8) u72 72),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1626,Z5352,Z1626,Z1626⟩,⟨(R u113 Z2602 113),Z6438,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3595,(R (R Z7333 u16 16) u92 92),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3861,Z7571,(R u65 Z128 65)⟩,⟨Z1122,(R (R Z4858 u8 8) u72 72),Z1122,Z1122⟩,⟨Z2020,(R Z5558 u87 87),Z2020,Z2020⟩,⟨Z2893,Z6816,Z2893,Z2893⟩⟩,⟨⟨(R Z483 u26 26),Z4082,(R Z7779 u94 94),(R Z483 u26 26)⟩,⟨(R u90 Z1342 90),Z5018,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2246 43),Z6002,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R (R u126 Z3205 126) u128 128),Z6946,(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z752,(R Z4375 u87 87),Z752,Z752⟩,⟨(R Z1517 u94 94),(R Z5194 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R Z2485 u128 128),(R (R Z6260 u16 16) u94 94),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3456,(R (R Z7128 u92 92) u94 94),Z3456,Z3456⟩⟩,⟨⟨Z1000,(R (R (R Z4756 u8 8) u72 72) u78 78),Z1000,Z1000⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5387,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R Z2653 u56 56),(R Z6542 u92 92),(R Z2653 u56 56),(R Z2653 u56 56)⟩,⟨Z3637,(R (R Z7368 u16 16) u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,Z7430,(R u65 Z21 65)⟩,⟨(R Z1036 u92 92),(R (R Z4784 u8 8) u72 72),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1828 107),Z5449,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2712 113),Z6620,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z193 u72 72),(R (R (R Z3979 u8 8) u72 72) u78 78),(R Z7601 u94 94),(R Z193 u72 72)⟩,⟨Z1154,(R (R Z4902 u8 8) u72 72),Z1154,Z1154⟩,⟨(R u120 Z2092 120),Z5701,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u126 Z2989 126),Z6869,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4172 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1397,(R Z5077 u78 78),Z1397,Z1397⟩,⟨(R u45 Z2301 45),(R Z6068 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u64 Z3271 64),(R Z6973 u94 94),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4516,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1582,Z5248,Z1582,Z1582⟩,⟨(R u113 Z2520 113),Z6358,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3517,Z7224,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,Z7481,(R u1 Z38 1)⟩,⟨Z1078,(R (R Z4806 u8 8) u72 72),Z1078,Z1078⟩,⟨Z1882,Z5474,Z1882,Z1882⟩,⟨(R u126 Z2778 126),Z6735,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u38 Z256 38),(R (R Z4007 u8 8) u72 72),(R Z7653 u94 94),(R u38 Z256 38)⟩,⟨Z1201,Z4947,Z1201,Z1201⟩,⟨Z2204,Z5769,Z2204,Z2204⟩,⟨Z3047,Z6904,Z3047,Z3047⟩⟩,⟨⟨(R Z614 u92 92),(R Z4258 u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1430,(R (R Z5105 u78 78) u87 87),Z1430,Z1430⟩,⟨(R u109 Z2325 109),(R Z6130 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3339,(R Z7003 u94 94),Z3339,Z3339⟩⟩,⟨⟨(R u90 Z927 90),Z4604,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1608,Z5304,Z1608,Z1608⟩,⟨(R u113 Z2552 113),(R Z6410 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3572,(R (R Z7310 u16 16) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3816,(R Z7531 u94 94),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z4840 u8 8) u72 72),Z1105,Z1105⟩,⟨(R u38 Z1956 38),(R Z5522 u87 87),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R u120 Z2873 120),Z6794,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R Z4040 u8 8) u72 72),(R (R Z7734 u92 92) u94 94),(R (R Z347 u72 72) u87 87)⟩,⟨Z1254,(R Z4978 u87 87),Z1254,Z1254⟩,⟨(R u107 Z2234 107),Z5970,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3121 45),(R Z6930 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z688,Z4332,Z688,Z688⟩,⟨Z1488,(R Z5150 u78 78),Z1488,Z1488⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6202,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3417,(R Z7073 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4740 u8 8) u72 72),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u64 Z1632 64),Z5362,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u113 Z2612 113),(R Z6458 u94 94),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3601,(R (R Z7344 u16 16) u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3868,Z7575,(R Z162 u8 8)⟩,⟨Z1128,(R (R Z4863 u8 8) u72 72),Z1128,Z1128⟩,⟨Z2029,Z5653,Z2029,Z2029⟩,⟨(R u113 Z2934 113),Z6824,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u90 Z499 90),Z4104,(R Z7788 u94 94),(R u90 Z499 90)⟩,⟨(R (R (R u90 Z1355 90) u92 92) u94 94),Z5028,(R (R (R u90 Z1355 90) u92 92) u94 94),(R (R (R u90 Z1355 90) u92 92) u94 94)⟩,⟨(R u43 Z2250 43),Z6012,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u126 (R Z3209 u94 94) 126),Z6951,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩,⟨⟨Z772,(R Z4402 u87 87),Z772,Z772⟩,⟨Z1527,Z5203,Z1527,Z1527⟩,⟨(R u49 Z2494 49),Z6300,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3463,(R Z7140 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z1004,(R (R (R Z4761 u8 8) u72 72) u78 78),Z1004,Z1004⟩,⟨Z1731,Z5407,Z1731,Z1731⟩,⟨(R u120 Z2661 120),(R Z6558 u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩,⟨Z3652,Z7400,Z3652,Z3652⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3716,(R (R Z7444 u92 92) u94 94),(R u65 Z25 65)⟩,⟨(R Z1040 u92 92),(R (R Z4789 u8 8) u72 72),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1850,Z5455,Z1850,Z1850⟩,⟨(R u113 Z2719 113),Z6692,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3984 u8 8) u72 72),Z7607,(R u1 Z206 1)⟩,⟨Z1158,(R Z4910 u78 78),Z1158,Z1158⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5714,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u43 Z3005 43),Z6884,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z567,Z4194,Z567,Z567⟩,⟨Z1404,(R Z5082 u78 78),Z1404,Z1404⟩,⟨(R u45 Z2311 45),Z6084,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 (R Z3289 u56 56) 64),Z6978,(R u64 (R Z3289 u56 56) 64),(R u64 (R Z3289 u56 56) 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4542,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1586,Z5258,Z1586,Z1586⟩,⟨(R u49 Z2524 49),(R Z6368 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3525,(R (R Z7248 u92 92) u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3769,(R Z7502 u92 92),(R u1 Z42 1)⟩,⟨Z1093,(R (R Z4812 u8 8) u72 72),Z1093,Z1093⟩,⟨Z1887,Z5480,Z1887,Z1887⟩,⟨(R Z2809 u56 56),Z6745,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R Z4011 u8 8) u72 72),(R Z7657 u94 94),(R (R Z294 u72 72) u78 78)⟩,⟨Z1212,Z4954,Z1212,Z1212⟩,⟨(R u43 Z2213 43),Z5780,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3067,Z6909,Z3067,Z3067⟩⟩,⟨⟨Z618,Z4274,Z618,Z618⟩,⟨(R Z1434 u26 26),(R (R Z5110 u78 78) u87 87),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2329,Z6138,Z2329,Z2329⟩,⟨Z3372,(R Z7007 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z957,Z4690,Z957,Z957⟩,⟨Z1617,Z5316,Z1617,Z1617⟩,⟨(R u113 Z2556 113),Z6418,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3581,(R Z7320 u16 16),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3825,(R Z7535 u94 94),(R u1 Z91 1)⟩,⟨Z1109,(R (R Z4846 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u38 Z1965 38),(R Z5532 u87 87),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u120 Z2882 120),Z6801,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4048 u8 8) u72 72),(R (R Z7738 u92 92) u94 94),(R Z352 u87 87)⟩,⟨(R Z1279 u26 26),Z5002,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2238 107),Z5980,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z6935,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R Z695 u16 16),Z4346,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1504,(R Z5162 u78 78),Z1504,Z1504⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6218,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3433,Z7087,Z3433,Z3433⟩⟩,⟨⟨Z992,(R (R Z4745 u8 8) u72 72),Z992,Z992⟩,⟨(R u64 Z1640 64),Z5372,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2617 113),(R Z6498 u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3613,(R (R Z7358 u16 16) u92 92),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3884,Z7583,(R Z167 u8 8)⟩,⟨Z1137,(R (R Z4871 u8 8) u72 72),Z1137,Z1137⟩,⟨Z2044,Z5666,Z2044,Z2044⟩,⟨(R Z2970 u26 26),(R Z6842 u92 92),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z512,(R Z4124 u78 78),Z512,Z512⟩,⟨(R (R (R u90 Z1359 90) u92 92) u94 94),Z5044,(R (R (R u90 Z1359 90) u92 92) u94 94),(R (R (R u90 Z1359 90) u92 92) u94 94)⟩,⟨(R u107 Z2270 107),Z6032,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u64 Z3215 64),Z6960,(R u64 Z3215 64),(R u64 Z3215 64)⟩⟩,⟨⟨Z809,Z4470,Z809,Z809⟩,⟨(R (R Z1542 u26 26) u62 62),Z5211,(R (R Z1542 u26 26) u62 62),(R (R Z1542 u26 26) u62 62)⟩,⟨(R u49 Z2502 49),(R Z6314 u94 94),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3488,(R Z7175 u16 16),Z3488,Z3488⟩⟩,⟨⟨Z1008,(R (R (R Z4767 u8 8) u72 72) u78 78),Z1008,Z1008⟩,⟨(R Z1778 u102 102),(R Z5419 u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u120 Z2667 120),(R Z6572 u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,⟨Z3660,Z7411,Z3660,Z3660⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3679,Z7417,(R u1 Z4 1)⟩,⟨Z1021,(R (R Z4773 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1784,(R Z5426 u87 87),Z1784,Z1784⟩,⟨Z2674,(R Z6586 u94 94),Z2674,Z2674⟩⟩,⟨⟨Z182,Z3889,(R Z7592 u92 92),Z182⟩,⟨(R Z1146 u94 94),(R (R Z4886 u8 8) u72 72),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u38 Z2050 38),Z5679,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R u126 Z2978 126),(R Z6850 u94 94),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4148 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1371,(R Z5057 u78 78),Z1371,Z1371⟩,⟨(R u107 Z2275 107),Z6050,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3255,Z6965,Z3255,Z3255⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),Z4494,(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1575,Z5221,Z1575,Z1575⟩,⟨(R u113 Z2511 113),Z6332,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3496,(R Z7193 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3735,(R Z7454 u94 94),(R u65 Z30 65)⟩,⟨Z1063,(R (R Z4796 u8 8) u72 72),Z1063,Z1063⟩,⟨Z1862,Z5463,Z1862,Z1862⟩,⟨Z2734,Z6718,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z3994 u8 8) u72 72) u87 87),(R Z7634 u94 94),(R u65 Z231 65)⟩,⟨Z1163,Z4927,Z1163,Z1163⟩,⟨Z2175,Z5738,Z2175,Z2175⟩,⟨(R u107 Z3033 107),(R Z6891 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4220,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1411 u92 92),(R Z5090 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2316 109),Z6112,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3320,(R (R Z6992 u92 92) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R Z907 u26 26),Z4568,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1591,Z5274,Z1591,Z1591⟩,⟨(R u49 Z2529 49),Z6386,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3547,(R Z7295 u16 16),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3795,(R Z7512 u92 92),(R u65 Z63 65)⟩,⟨Z1098,(R (R (R Z4819 u8 8) u72 72) u87 87),Z1098,Z1098⟩,⟨(R u109 Z1930 109),Z5494,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2819 120),(R (R Z6770 u16 16) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z4026 u8 8) u72 72),(R Z7689 u92 92),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1226 u8 8) u56 56),Z4960,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u107 Z2226 107),Z5854,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3099 u128 128),(R Z6920 u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4314 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1467,(R Z5132 u78 78),Z1467,Z1467⟩,⟨(R u45 Z2336 45),Z6174,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3380,Z7017,Z3380,Z3380⟩⟩,⟨⟨Z970,Z4728,Z970,Z970⟩,⟨(R Z1623 u87 87),(R Z5335 u87 87),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2579 49),Z6432,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3587,(R Z7327 u16 16),Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3847,Z7567,(R u65 Z117 65)⟩,⟨Z1114,(R (R Z4853 u8 8) u72 72),Z1114,Z1114⟩,⟨Z2006,(R Z5546 u87 87),Z2006,Z2006⟩,⟨(R (R u120 Z2890 120) u128 128),Z6811,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z459,(R Z4068 u87 87),(R Z7776 u94 94),Z459⟩,⟨Z1293,Z5012,Z1293,Z1293⟩,⟨(R u43 Z2243 43),(R Z5994 u94 94),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3151 109),Z6941,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z748 u16 16),Z4360,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1514 u94 94),(R Z5184 u78 78),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨Z2479,(R Z6244 u16 16),Z2479,Z2479⟩,⟨Z3452,Z7114,Z3452,Z3452⟩⟩,⟨⟨Z997,(R (R (R Z4752 u8 8) u72 72) u78 78),Z997,Z997⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z5379,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,⟨(R Z2650 u56 56),(R (R Z6534 u92 92) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩,⟨Z3619,(R (R Z7365 u16 16) u94 94),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R Z7424 u92 92),(R u1 Z18 1)⟩,⟨Z1028,(R (R Z4779 u8 8) u72 72),Z1028,Z1028⟩,⟨(R u107 Z1818 107),Z5444,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2688 49),(R Z6594 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z3975 u8 8) u72 72),(R Z7598 u94 94),(R Z190 u72 72)⟩,⟨Z1151,(R (R Z4893 u8 8) u72 72),Z1151,Z1151⟩,⟨Z2080,Z5695,Z2080,Z2080⟩,⟨(R u126 (R u90 Z2985 90) 126),Z6857,(R u126 (R u90 Z2985 90) 126),(R u126 (R u90 Z2985 90) 126)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4166 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1384,(R Z5072 u78 78),Z1384,Z1384⟩,⟨Z2294,(R Z6064 u92 92),Z2294,Z2294⟩,⟨(R Z3262 u128 128),Z6969,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4510,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1579,(R Z5230 u87 87),Z1579,Z1579⟩,⟨(R u113 Z2516 113),Z6340,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3503,(R Z7217 u92 92),Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7458 u94 94),Z35⟩,⟨Z1068,(R (R Z4802 u8 8) u72 72),Z1068,Z1068⟩,⟨Z1876,Z5468,Z1876,Z1876⟩,⟨(R u126 (R u120 Z2771 120) 126),Z6723,(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4003 u8 8) u72 72),(R Z7648 u92 92),(R u65 Z239 65)⟩,⟨Z1167,Z4941,Z1167,Z1167⟩,⟨Z2201,Z5751,Z2201,Z2201⟩,⟨(R u107 Z3042 107),Z6898,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z604,Z4242,Z604,Z604⟩,⟨Z1421,(R Z5101 u78 78),Z1421,Z1421⟩,⟨(R u109 Z2322 109),Z6120,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3326,(R Z6999 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u90 Z923 90),Z4580,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1602,Z5295,Z1602,Z1602⟩,⟨(R u113 Z2549 113),Z6402,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3553,(R Z7303 u16 16),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3810,(R Z7523 u92 92),(R u65 Z67 65)⟩,⟨Z1102,(R (R (R Z4825 u8 8) u72 72) u87 87),Z1102,Z1102⟩,⟨(R u38 Z1947 38),Z5502,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u120 Z2869 120),Z6781,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4032 u8 8) u72 72),Z7707,(R Z321 u8 8)⟩,⟨(R u120 Z1242 120),(R Z4968 u87 87),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨(R u107 Z2230 107),Z5960,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6926 u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z663 109),Z4326,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1473,(R Z5143 u78 78),Z1473,Z1473⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6190,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3412,Z7041,Z3412,Z3412⟩⟩,⟨⟨(R Z984 u87 87),(R (R Z4736 u8 8) u72 72),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1627,Z5353,Z1627,Z1627⟩,⟨(R u113 Z2603 113),Z6440,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3596,(R (R Z7334 u16 16) u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3863,Z7572,(R u65 Z130 65)⟩,⟨Z1124,(R (R Z4859 u8 8) u72 72),Z1124,Z1124⟩,⟨Z2021,(R Z5578 u87 87),Z2021,Z2021⟩,⟨(R u49 Z2902 49),(R Z6819 u92 92),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z484 u26 26),Z4084,(R Z7782 u94 94),(R Z484 u26 26)⟩,⟨(R u90 Z1343 90),Z5023,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2247 43),Z6006,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u126 (R Z3206 u94 94) 126) u128 128),Z6947,(R (R u126 (R Z3206 u94 94) 126) u128 128),(R (R u126 (R Z3206 u94 94) 126) u128 128)⟩⟩,⟨⟨Z758,(R Z4378 u87 87),Z758,Z758⟩,⟨Z1518,Z5196,Z1518,Z1518⟩,⟨(R u49 Z2490 49),Z6294,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,(R Z7129 u92 92),Z3458,Z3458⟩⟩,⟨⟨Z1001,(R (R (R Z4757 u8 8) u72 72) u78 78),Z1001,Z1001⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5389,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2654 u56 56),(R Z6550 u92 92),(R Z2654 u56 56),(R Z2654 u56 56)⟩,⟨Z3639,(R Z7390 u16 16),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R Z7435 u94 94),(R u65 Z22 65)⟩,⟨(R Z1037 u92 92),(R (R (R Z4785 u8 8) u72 72) u87 87),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1833,Z5451,Z1833,Z1833⟩,⟨(R u113 Z2713 113),Z6678,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z194,(R (R (R Z3980 u8 8) u72 72) u78 78),(R Z7602 u94 94),Z194⟩,⟨Z1155,(R Z4905 u78 78),Z1155,Z1155⟩,⟨(R (R Z2097 u72 72) u102 102),Z5708,(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u126 (R u90 Z2990 90) 126),Z6870,(R u126 (R u90 Z2990 90) 126),(R u126 (R u90 Z2990 90) 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4178 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1399,(R Z5078 u78 78),Z1399,Z1399⟩,⟨(R u45 Z2307 45),Z6070,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u64 Z3274 64),Z6975,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4532,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1583,Z5253,Z1583,Z1583⟩,⟨(R u113 Z2521 113),(R Z6362 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3519,Z7225,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,Z7489,(R u1 Z39 1)⟩,⟨(R Z1089 u87 87),(R (R Z4807 u8 8) u72 72),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1884,Z5475,Z1884,Z1884⟩,⟨Z2787,(R Z6739 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u38 Z265 38),(R (R Z4008 u8 8) u72 72),(R Z7654 u94 94),(R u38 Z265 38)⟩,⟨Z1202,Z4949,Z1202,Z1202⟩,⟨Z2205,Z5771,Z2205,Z2205⟩,⟨Z3052,Z6905,Z3052,Z3052⟩⟩,⟨⟨(R Z615 u92 92),Z4266,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1431,(R (R Z5106 u78 78) u87 87),Z1431,Z1431⟩,⟨(R u109 Z2326 109),(R Z6132 u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3351,(R Z7004 u94 94),Z3351,Z3351⟩⟩,⟨⟨Z932,Z4620,Z932,Z932⟩,⟨Z1610,Z5306,Z1610,Z1610⟩,⟨(R u113 Z2553 113),(R Z6412 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3574,(R (R Z7311 u16 16) u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R Z7532 u94 94),(R u65 Z71 65)⟩,⟨Z1106,(R (R Z4842 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u38 Z1959 38),(R Z5527 u87 87),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R u120 Z2876 120),(R Z6796 u92 92),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4045 u8 8) u72 72),(R (R Z7735 u92 92) u94 94),(R (R Z349 u72 72) u87 87)⟩,⟨(R Z1275 u26 26),Z4997,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u107 Z2235 107),Z5972,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),Z6932,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z692 u16 16),Z4334,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1489,(R Z5152 u78 78),Z1489,Z1489⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6206,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3418,Z7083,Z3418,Z3418⟩⟩,⟨⟨Z989,(R (R Z4741 u8 8) u72 72),Z989,Z989⟩,⟨(R u64 Z1634 64),Z5363,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2613 113),(R Z6460 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3602,(R (R (R Z7353 u16 16) u92 92) u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3875,Z7576,(R Z164 u8 8)⟩,⟨Z1131,(R (R Z4865 u8 8) u72 72),Z1131,Z1131⟩,⟨Z2032,Z5658,Z2032,Z2032⟩,⟨Z2942,(R Z6830 u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u90 Z501 90),Z4110,(R Z7789 u94 94),(R u90 Z501 90)⟩,⟨(R (R (R u90 Z1356 90) u92 92) u94 94),Z5037,(R (R (R u90 Z1356 90) u92 92) u94 94),(R (R (R u90 Z1356 90) u92 92) u94 94)⟩,⟨(R u43 Z2251 43),Z6014,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6955,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z773,(R Z4404 u87 87),Z773,Z773⟩,⟨Z1533,Z5207,Z1533,Z1533⟩,⟨(R u49 Z2495 49),Z6304,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3464,(R Z7141 u94 94),Z3464,Z3464⟩⟩,⟨⟨Z1005,(R (R (R Z4762 u8 8) u72 72) u78 78),Z1005,Z1005⟩,⟨(R u38 Z1742 38),Z5409,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2662,(R Z6560 u92 92),Z2662,Z2662⟩,⟨Z3653,(R Z7401 u92 92),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3718,(R Z7448 u92 92),(R u65 Z26 65)⟩,⟨(R Z1041 u92 92),(R (R Z4790 u8 8) u72 72),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1853,Z5457,Z1853,Z1853⟩,⟨(R u113 Z2720 113),Z6713,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z3986 u8 8) u72 72),Z7608,(R u65 Z221 65)⟩,⟨Z1159,(R Z4915 u78 78),Z1159,Z1159⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5716,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u43 Z3009 43),(R Z6885 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z579,Z4196,Z579,Z579⟩,⟨(R Z1407 u92 92),(R Z5083 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2312 45),Z6092,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 (R (R Z3290 u56 56) u62 62) 64),Z6979,(R u64 (R (R Z3290 u56 56) u62 62) 64),(R u64 (R (R Z3290 u56 56) u62 62) 64)⟩⟩,⟨⟨Z883,Z4544,Z883,Z883⟩,⟨Z1587,Z5262,Z1587,Z1587⟩,⟨(R u49 Z2525 49),Z6372,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3534,(R Z7261 u94 94),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R Z7503 u94 94),(R u1 Z43 1)⟩,⟨(R Z1094 u87 87),(R (R (R Z4814 u8 8) u72 72) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1888,Z5488,Z1888,Z1888⟩,⟨(R Z2810 u56 56),Z6751,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R Z4012 u8 8) u72 72),(R Z7658 u94 94),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1222 u8 8),Z4955,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u43 Z2214 43),Z5782,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u64 Z3070 64),Z6910,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4276,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1435 u26 26),(R (R Z5112 u78 78) u87 87),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2330 45),Z6140,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3373,Z7009,Z3373,Z3373⟩⟩,⟨⟨Z958,Z4692,Z958,Z958⟩,⟨(R Z1619 u87 87),Z5317,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2557 113),Z6420,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3582,(R Z7321 u16 16),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3830,(R Z7536 u94 94),(R u1 Z100 1)⟩,⟨Z1110,(R (R Z4848 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u38 Z1966 38),(R Z5537 u87 87),(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u120 Z2885 120),Z6806,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4054,(R (R Z7739 u92 92) u94 94),(R u1 Z408 1)⟩,⟨(R u90 Z1281 90),Z5003,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2239 107),Z5982,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3143 109),(R Z6936 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z696,Z4348,Z696,Z696⟩,⟨Z1506,(R Z5173 u78 78),Z1506,Z1506⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6222,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3434,Z7091,Z3434,Z3434⟩⟩,⟨⟨Z993,(R (R Z4746 u8 8) u72 72),Z993,Z993⟩,⟨(R u64 Z1643 64),Z5373,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2626,Z6510,Z2626,Z2626⟩,⟨Z3614,(R (R Z7360 u16 16) u92 92),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z175,Z3885,Z7584,Z175⟩,⟨Z1140,(R (R Z4873 u8 8) u72 72),Z1140,Z1140⟩,⟨Z2046,Z5667,Z2046,Z2046⟩,⟨(R (R Z2971 u26 26) u62 62),(R Z6843 u92 92),(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4126 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1360,Z5046,Z1360,Z1360⟩,⟨(R u107 Z2271 107),(R Z6038 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u64 Z3216 64),(R Z6961 u92 92),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z810,Z4472,Z810,Z810⟩,⟨(R (R Z1545 u26 26) u62 62),Z5212,(R (R Z1545 u26 26) u62 62),(R (R Z1545 u26 26) u62 62)⟩,⟨(R u49 Z2505 49),(R Z6316 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3489,(R (R Z7178 u16 16) u92 92),Z3489,Z3489⟩⟩,⟨⟨Z1009,(R (R Z4768 u8 8) u72 72),Z1009,Z1009⟩,⟨(R Z1779 u102 102),(R Z5420 u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2669,(R Z6574 u94 94),Z2669,Z2669⟩,⟨Z3671,Z7412,Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,Z7418,(R u1 Z8 1)⟩,⟨Z1022,(R (R Z4774 u8 8) u72 72),Z1022,Z1022⟩,⟨(R u43 Z1789 43),(R Z5428 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2678,(R Z6588 u94 94),Z2678,Z2678⟩⟩,⟨⟨Z187,Z3890,(R Z7593 u92 92),Z187⟩,⟨(R Z1147 u94 94),(R (R Z4888 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u38 Z2051 38),Z5687,(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R u126 (R u90 Z2979 90) 126),(R Z6851 u94 94),(R u126 (R u90 Z2979 90) 126),(R u126 (R u90 Z2979 90) 126)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4150 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1381,(R Z5061 u78 78),Z1381,Z1381⟩,⟨(R u107 Z2276 107),Z6054,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3258 u128 128),Z6966,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z826 u78 78),Z4496,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1576,(R Z5223 u87 87),Z1576,Z1576⟩,⟨(R u113 Z2512 113),Z6334,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3498,Z7203,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3737,(R Z7455 u94 94),(R u65 Z31 65)⟩,⟨Z1064,(R (R Z4798 u8 8) u72 72),Z1064,Z1064⟩,⟨Z1870,Z5464,Z1870,Z1870⟩,⟨(R (R Z2756 u56 56) u62 62),Z6719,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z3995 u8 8) u72 72) u87 87),(R (R Z7643 u92 92) u94 94),(R u65 Z232 65)⟩,⟨Z1164,Z4932,Z1164,Z1164⟩,⟨Z2176,Z5740,Z2176,Z2176⟩,⟨(R u107 Z3035 107),(R Z6892 u94 94),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4232,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1418,(R Z5091 u78 78),Z1418,Z1418⟩,⟨(R u109 Z2317 109),Z6114,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3321,(R Z6993 u92 92),Z3321,Z3321⟩⟩,⟨⟨(R Z908 u26 26),Z4570,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1592,Z5276,Z1592,Z1592⟩,⟨(R u49 Z2530 49),Z6390,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3548,(R (R Z7297 u16 16) u92 92),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3797,(R Z7513 u94 94),(R u65 Z64 65)⟩,⟨Z1099,(R (R (R Z4820 u8 8) u72 72) u87 87),Z1099,Z1099⟩,⟨(R u109 Z1931 109),Z5496,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2821 120),(R Z6773 u16 16),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z300,(R (R Z4028 u8 8) u72 72),(R Z7700 u94 94),Z300⟩,⟨(R (R Z1227 u8 8) u56 56),Z4961,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u107 Z2227 107),Z5856,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z6922 u16 16) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4316 u87 87),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1468,(R Z5133 u78 78),Z1468,Z1468⟩,⟨(R u45 (R u38 Z2338 38) 45),Z6178,(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,⟨Z3382,Z7020,Z3382,Z3382⟩⟩,⟨⟨Z971,(R (R (R Z4733 u8 8) u72 72) u78 78),Z971,Z971⟩,⟨(R Z1624 u87 87),(R Z5337 u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2588 49),Z6434,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3589,(R Z7328 u16 16),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3854,(R Z7568 u92 92),(R u65 Z118 65)⟩,⟨Z1115,(R (R Z4854 u8 8) u72 72),Z1115,Z1115⟩,⟨Z2017,(R Z5548 u87 87),Z2017,Z2017⟩,⟨(R (R u120 Z2891 120) u128 128),Z6812,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z472,Z4076,(R Z7777 u94 94),Z472⟩,⟨Z1306,Z5015,Z1306,Z1306⟩,⟨(R u43 Z2244 43),(R Z5996 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3189 126),Z6942,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z749 u16 16),Z4366,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1515 u94 94),(R Z5186 u78 78),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R Z2482 u128 128),(R (R Z6256 u16 16) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3454,(R Z7119 u94 94),Z3454,Z3454⟩⟩,⟨⟨Z998,(R (R (R Z4753 u8 8) u72 72) u78 78),Z998,Z998⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),Z5381,(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,⟨(R Z2651 u56 56),(R (R Z6536 u92 92) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,⟨Z3620,(R (R Z7366 u16 16) u94 94),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R Z7425 u94 94),(R u65 Z19 65)⟩,⟨Z1031,(R (R Z4781 u8 8) u72 72),Z1031,Z1031⟩,⟨(R u107 Z1819 107),Z5445,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2694 49),Z6608,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z191,(R (R Z3976 u8 8) u72 72),(R Z7599 u94 94),Z191⟩,⟨Z1152,(R (R Z4895 u8 8) u72 72),Z1152,Z1152⟩,⟨(R u120 Z2081 120),Z5697,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u90 Z2987 90),Z6860,(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4168 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1385,(R (R Z5074 u78 78) u87 87),Z1385,Z1385⟩,⟨(R u45 Z2299 45),(R Z6065 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3263,Z6971,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4512,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1580,(R Z5234 u87 87),Z1580,Z1580⟩,⟨(R u113 Z2517 113),Z6350,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3505,(R Z7218 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,Z7464,(R u1 Z36 1)⟩,⟨Z1076,(R (R Z4803 u8 8) u72 72),Z1076,Z1076⟩,⟨Z1879,Z5470,Z1879,Z1879⟩,⟨(R u120 Z2773 120),Z6724,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z244,(R (R Z4004 u8 8) u72 72),(R Z7650 u92 92),Z244⟩,⟨Z1168,Z4942,Z1168,Z1168⟩,⟨Z2202,Z5755,Z2202,Z2202⟩,⟨(R u107 Z3044 107),(R Z6901 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z609,Z4250,Z609,Z609⟩,⟨Z1422,(R (R Z5103 u78 78) u87 87),Z1422,Z1422⟩,⟨(R u109 Z2323 109),Z6121,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3327,(R Z7001 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u90 Z924 90),Z4588,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1604,Z5298,Z1604,Z1604⟩,⟨(R u113 Z2550 113),Z6404,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3555,(R Z7307 u16 16),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3811,(R Z7526 u92 92),(R u65 Z68 65)⟩,⟨Z1103,(R (R Z4838 u8 8) u72 72),Z1103,Z1103⟩,⟨(R u38 Z1950 38),Z5507,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u120 Z2870 120),(R Z6784 u94 94),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4038 u8 8) u72 72),Z7708,(R Z322 u8 8)⟩,⟨(R u120 Z1245 120),(R Z4974 u87 87),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R u107 Z2232 107),Z5962,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z6927 u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z664 109),Z4328,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1477,(R Z5145 u78 78),Z1477,Z1477⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6194 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3413,(R (R Z7058 u16 16) u92 92),Z3413,Z3413⟩⟩,⟨⟨(R Z985 u87 87),(R (R (R Z4737 u8 8) u72 72) u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u64 Z1629 64),Z5358,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R u113 Z2604 113),Z6442,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3598,(R Z7335 u16 16),Z3598,Z3598⟩⟩⟩,⟨⟨⟨Z141,Z3864,Z7573,Z141⟩,⟨Z1125,(R (R Z4861 u8 8) u72 72),Z1125,Z1125⟩,⟨Z2022,(R Z5580 u87 87),Z2022,Z2022⟩,⟨(R u113 Z2921 113),(R Z6820 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z485 u26 26),Z4100,(R Z7783 u94 94),(R Z485 u26 26)⟩,⟨(R u90 Z1353 90),Z5024,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u43 Z2248 43),Z6008,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u126 (R Z3207 u94 94) 126) u128 128),(R Z6949 u92 92),(R (R u126 (R Z3207 u94 94) 126) u128 128),(R (R u126 (R Z3207 u94 94) 126) u128 128)⟩⟩,⟨⟨Z764,(R Z4380 u87 87),Z764,Z764⟩,⟨Z1521,Z5197,Z1521,Z1521⟩,⟨(R u49 Z2491 49),Z6296,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3460,(R Z7138 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z1002,(R (R (R Z4758 u8 8) u72 72) u78 78),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5403,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u120 Z2659 120),(R Z6552 u92 92),(R u120 Z2659 120),(R u120 Z2659 120)⟩,⟨Z3641,Z7398,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,Z7436,(R u65 Z23 65)⟩,⟨Z1038,(R (R Z4787 u8 8) u72 72),Z1038,Z1038⟩,⟨Z1837,Z5453,Z1837,Z1837⟩,⟨(R u113 Z2714 113),Z6680,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3982 u8 8) u72 72),(R Z7603 u94 94),(R u1 Z195 1)⟩,⟨Z1156,(R Z4906 u78 78),Z1156,Z1156⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5711,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u126 (R u90 Z2991 90) 126),Z6871,(R u126 (R u90 Z2991 90) 126),(R u126 (R u90 Z2991 90) 126)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4180 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1400,(R Z5079 u78 78),Z1400,Z1400⟩,⟨(R u45 Z2309 45),Z6072,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u64 Z3283 64),Z6976,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4534,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1584,Z5255,Z1584,Z1584⟩,⟨Z2522,(R Z6364 u92 92),Z2522,Z2522⟩,⟨Z3521,(R Z7228 u92 92),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z7492 u94 94),(R u1 Z40 1)⟩,⟨(R Z1090 u87 87),(R (R Z4808 u8 8) u72 72),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1885,Z5476,Z1885,Z1885⟩,⟨Z2801,Z6740,Z2801,Z2801⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z4009 u8 8) u72 72),(R Z7655 u94 94),(R u38 Z267 38)⟩,⟨Z1203,Z4951,Z1203,Z1203⟩,⟨Z2206,Z5774,Z2206,Z2206⟩,⟨(R u64 Z3063 64),(R Z6907 u92 92),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R Z616 u92 92),Z4268,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1432,(R (R Z5108 u78 78) u87 87),Z1432,Z1432⟩,⟨(R u109 Z2327 109),(R Z6134 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3353,(R Z7005 u94 94),Z3353,Z3353⟩⟩,⟨⟨Z936,Z4662,Z936,Z936⟩,⟨Z1611,Z5311,Z1611,Z1611⟩,⟨(R u113 Z2554 113),(R Z6414 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3575,(R Z7315 u16 16),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z88,Z3818,(R Z7533 u94 94),Z88⟩,⟨Z1107,(R (R Z4843 u8 8) u72 72),Z1107,Z1107⟩,⟨(R u38 Z1962 38),(R Z5529 u87 87),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u120 Z2878 120),(R Z6797 u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4046 u8 8) u72 72),(R (R Z7736 u92 92) u94 94),(R (R Z350 u72 72) u87 87)⟩,⟨(R Z1276 u26 26),Z4999,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u107 Z2236 107),Z5974,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z6933,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4336,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1490,(R Z5154 u78 78),Z1490,Z1490⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6210,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3420,(R Z7085 u92 92),Z3420,Z3420⟩⟩,⟨⟨Z990,(R (R Z4742 u8 8) u72 72),Z990,Z990⟩,⟨Z1636,Z5368,Z1636,Z1636⟩,⟨(R u113 Z2614 113),Z6480,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3603,(R (R Z7354 u16 16) u92 92),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z165,Z3880,(R Z7579 u94 94),Z165⟩,⟨Z1133,(R (R Z4867 u8 8) u72 72),Z1133,Z1133⟩,⟨Z2038,Z5660,Z2038,Z2038⟩,⟨Z2946,Z6833,Z2946,Z2946⟩⟩,⟨⟨(R u90 Z505 90),Z4112,(R Z7791 u94 94),(R u90 Z505 90)⟩,⟨(R (R u90 Z1357 90) u92 92),Z5039,(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u43 Z2252 43),Z6018,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3211,Z6956,Z3211,Z3211⟩⟩,⟨⟨Z774,(R Z4410 u87 87),Z774,Z774⟩,⟨(R Z1540 u26 26),(R Z5208 u87 87),(R Z1540 u26 26),(R Z1540 u26 26)⟩,⟨(R u49 Z2496 49),(R Z6310 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3465,(R Z7142 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z1006,(R (R (R Z4763 u8 8) u72 72) u78 78),Z1006,Z1006⟩,⟨(R u38 Z1749 38),Z5411,(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u120 Z2665 120),(R Z6562 u92 92),(R u120 Z2665 120),(R u120 Z2665 120)⟩,⟨Z3654,(R Z7402 u94 94),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3719,(R Z7449 u92 92),(R u65 Z27 65)⟩,⟨Z1042,(R (R Z4792 u8 8) u72 72),Z1042,Z1042⟩,⟨Z1856,Z5458,Z1856,Z1856⟩,⟨(R u113 Z2725 113),Z6714,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z3988 u8 8) u72 72),Z7610,(R u65 Z225 65)⟩,⟨Z1160,(R Z4916 u78 78),Z1160,Z1160⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5720,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u43 Z3018 43),Z6886,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4198 u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1408 u92 92),(R Z5085 u78 78),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2313 109),Z6102,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3317,Z6980,Z3317,Z3317⟩⟩,⟨⟨(R Z904 u26 26),Z4550,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1588,Z5263,Z1588,Z1588⟩,⟨(R u49 Z2526 49),Z6374,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3540,Z7269,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3774,Z7507,(R u1 Z44 1)⟩,⟨Z1095,(R (R (R Z4815 u8 8) u72 72) u87 87),Z1095,Z1095⟩,⟨Z1889,Z5489,Z1889,Z1889⟩,⟨(R u120 Z2815 120),Z6758,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4015 u8 8) u72 72),Z7667,(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1223 u56 56),Z4956,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u43 Z2223 43),Z5801,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u64 Z3071 64),(R Z6917 u16 16),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4280,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1436 u26 26),(R (R Z5114 u78 78) u87 87),(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u45 (R u38 Z2331 38) 45),Z6150,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,⟨Z3375,Z7011,Z3375,Z3375⟩⟩,⟨⟨Z959,Z4700,Z959,Z959⟩,⟨(R Z1620 u87 87),(R Z5328 u87 87),(R Z1620 u87 87),(R Z1620 u87 87)⟩,⟨(R u113 Z2558 113),Z6422,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3583,(R (R Z7322 u16 16) u92 92),Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3842,(R Z7537 u94 94),(R u1 Z104 1)⟩,⟨Z1111,(R (R Z4849 u8 8) u72 72),Z1111,Z1111⟩,⟨(R u38 Z1967 38),(R Z5539 u87 87),(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R (R u120 Z2887 120) u128 128),Z6807,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u1 Z414 1),Z4056,(R Z7771 u94 94),(R u1 Z414 1)⟩,⟨(R u90 Z1283 90),Z5007,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2240 107),Z5986,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3145 109),(R Z6937 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z697 u16 16),Z4350,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1507,(R Z5175 u78 78),Z1507,Z1507⟩,⟨Z2435,Z6226,Z2435,Z2435⟩,⟨Z3437,Z7095,Z3437,Z3437⟩⟩,⟨⟨Z994,(R (R Z4748 u8 8) u72 72),Z994,Z994⟩,⟨(R Z1646 u16 16),Z5375,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨Z2628,Z6514,Z2628,Z2628⟩,⟨Z3615,(R (R Z7362 u16 16) u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z176,Z3886,(R (R Z7588 u92 92) u94 94),Z176⟩,⟨(R Z1142 u94 94),(R (R Z4875 u8 8) u72 72),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z2047,Z5669,Z2047,Z2047⟩,⟨(R (R Z2972 u26 26) u62 62),(R Z6846 u92 92),(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4142 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1361,Z5048,Z1361,Z1361⟩,⟨(R u107 Z2272 107),(R Z6040 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u64 Z3220 64),(R Z6962 u94 94),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z813,Z4476,Z813,Z813⟩,⟨Z1572,Z5213,Z1572,Z1572⟩,⟨(R u113 Z2506 113),Z6318,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3491,(R (R Z7179 u16 16) u94 94),Z3491,Z3491⟩⟩,⟨⟨Z1016,(R (R Z4769 u8 8) u72 72),Z1016,Z1016⟩,⟨(R Z1780 u102 102),(R Z5421 u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u120 Z2671 120),(R Z6578 u94 94),(R u120 Z2671 120),(R u120 Z2671 120)⟩,⟨Z3672,(R Z7413 u92 92),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3682,Z7419,(R u1 Z9 1)⟩,⟨Z1025,(R (R Z4775 u8 8) u72 72),Z1025,Z1025⟩,⟨Z1807,(R Z5430 u87 87),Z1807,Z1807⟩,⟨Z2681,(R Z6590 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z188 u72 72),Z3892,(R Z7595 u92 92),(R Z188 u72 72)⟩,⟨Z1149,(R (R Z4889 u8 8) u72 72),Z1149,Z1149⟩,⟨Z2054,Z5692,Z2054,Z2054⟩,⟨(R u126 Z2983 126),(R Z6852 u94 94),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4152 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1382,(R Z5068 u78 78),Z1382,Z1382⟩,⟨(R u107 Z2277 107),Z6056,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3260 u128 128),Z6967,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),Z4502,(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1577,(R Z5224 u87 87),Z1577,Z1577⟩,⟨(R u113 Z2513 113),Z6336,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3500,(R Z7206 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R Z7456 u94 94),(R u65 Z32 65)⟩,⟨Z1065,(R (R (R Z4799 u8 8) u72 72) u87 87),Z1065,Z1065⟩,⟨Z1874,Z5466,Z1874,Z1874⟩,⟨(R u126 (R u120 Z2762 120) 126),(R Z6721 u92 92),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z3996 u8 8) u72 72) u87 87),(R Z7644 u92 92),(R u65 Z233 65)⟩,⟨Z1165,Z4934,Z1165,Z1165⟩,⟨Z2177,Z5744,Z2177,Z2177⟩,⟨(R u107 Z3037 107),Z6893,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z596,Z4234,Z596,Z596⟩,⟨Z1419,(R Z5097 u78 78),Z1419,Z1419⟩,⟨(R u109 Z2320 109),Z6116,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3322,(R Z6996 u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u90 Z920 90),Z4572,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1599,Z5282,Z1599,Z1599⟩,⟨(R u49 Z2531 49),Z6392,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3550,(R (R Z7298 u16 16) u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,Z7517,(R u65 Z65 65)⟩,⟨Z1100,(R (R (R Z4821 u8 8) u72 72) u87 87),Z1100,Z1100⟩,⟨(R Z1939 u102 102),Z5498,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2839 u87 87),(R Z6775 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z318,(R (R Z4030 u8 8) u72 72),(R Z7701 u94 94),Z318⟩,⟨Z1238,Z4963,Z1238,Z1238⟩,⟨(R u107 Z2228 107),Z5867,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z6923 u16 16) u94 94),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4322,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1471,(R Z5137 u78 78),Z1471,Z1471⟩,⟨(R u109 Z2356 109),Z6182,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3388,Z7027,Z3388,Z3388⟩⟩,⟨⟨Z982,(R (R Z4734 u8 8) u72 72),Z982,Z982⟩,⟨Z1625,(R Z5339 u87 87),Z1625,Z1625⟩,⟨(R u49 Z2591 49),Z6436,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3591,(R Z7330 u16 16),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3859,(R Z7569 u94 94),(R u65 Z126 65)⟩,⟨Z1119,(R (R Z4856 u8 8) u72 72),Z1119,Z1119⟩,⟨Z2018,(R Z5550 u87 87),Z2018,Z2018⟩,⟨(R (R u120 Z2892 120) u128 128),Z6815,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z480 u26 26),Z4080,(R Z7778 u94 94),(R Z480 u26 26)⟩,⟨(R u90 Z1341 90),Z5016,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2245 43),Z5998,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3201 126),Z6943,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z750,Z4368,Z750,Z750⟩,⟨(R Z1516 u94 94),(R Z5191 u78 78),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R Z2484 u128 128),(R (R Z6258 u16 16) u94 94),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3455,Z7120,Z3455,Z3455⟩⟩,⟨⟨Z999,(R (R (R (R Z4754 u8 8) u72 72) u78 78) u87 87),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5385,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2652,(R Z6538 u92 92),Z2652,Z2652⟩,⟨Z3633,(R (R Z7367 u16 16) u94 94),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,Z7429,(R u65 Z20 65)⟩,⟨Z1034,(R (R Z4783 u8 8) u72 72),Z1034,Z1034⟩,⟨(R u107 Z1827 107),Z5448,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2708 113),Z6618,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z192 u72 72),(R (R (R Z3978 u8 8) u72 72) u78 78),(R Z7600 u94 94),(R Z192 u72 72)⟩,⟨Z1153,(R (R Z4897 u8 8) u72 72),Z1153,Z1153⟩,⟨(R u120 Z2083 120),Z5699,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u90 Z2988 90),Z6863,(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4170 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1386,(R Z5076 u78 78),Z1386,Z1386⟩,⟨(R u45 Z2300 45),(R Z6066 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u64 Z3270 64),(R Z6972 u92 92),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4514,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1581,Z5247,Z1581,Z1581⟩,⟨(R u113 Z2518 113),Z6352,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3506,Z7219,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,Z7479,(R u1 Z37 1)⟩,⟨Z1077,(R (R Z4804 u8 8) u72 72),Z1077,Z1077⟩,⟨Z1881,Z5472,Z1881,Z1881⟩,⟨(R u126 (R u120 Z2775 120) 126),Z6725,(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨Z247,(R (R Z4006 u8 8) u72 72),(R Z7652 u94 94),Z247⟩,⟨Z1172,Z4946,Z1172,Z1172⟩,⟨Z2203,Z5758,Z2203,Z2203⟩,⟨(R u107 Z3045 107),Z6903,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z612 u92 92),Z4252,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1423,(R (R Z5104 u78 78) u87 87),Z1423,Z1423⟩,⟨(R u109 Z2324 109),Z6126,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3328,(R Z7002 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u90 Z926 90),Z4596,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1605,Z5302,Z1605,Z1605⟩,⟨(R u113 Z2551 113),Z6406,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3557,(R Z7308 u16 16),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3813,(R Z7528 u92 92),(R u65 Z69 65)⟩,⟨Z1104,(R (R Z4839 u8 8) u72 72),Z1104,Z1104⟩,⟨(R u38 Z1955 38),(R Z5521 u87 87),(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R u120 Z2872 120),Z6787,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4039 u8 8) u72 72),(R (R Z7733 u92 92) u94 94),(R Z323 u8 8)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z4976 u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2233 107),(R Z5966 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,(R Z6928 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R Z665 u78 78),Z4330,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1487,(R Z5147 u78 78),Z1487,Z1487⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6198 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3415,(R (R Z7059 u16 16) u94 94),Z3415,Z3415⟩⟩,⟨⟨Z986,(R (R Z4739 u8 8) u72 72),Z986,Z986⟩,⟨Z1630,Z5360,Z1630,Z1630⟩,⟨(R u113 Z2605 113),(R Z6454 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3599,(R (R Z7343 u16 16) u92 92),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z161,Z3866,Z7574,Z161⟩,⟨Z1127,(R (R Z4862 u8 8) u72 72),Z1127,Z1127⟩,⟨Z2026,(R Z5585 u87 87),Z2026,Z2026⟩,⟨(R u113 Z2928 113),Z6823,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z488 90),Z4102,(R Z7787 u94 94),(R u90 Z488 90)⟩,⟨(R (R (R u90 Z1354 90) u92 92) u94 94),Z5026,(R (R (R u90 Z1354 90) u92 92) u94 94),(R (R (R u90 Z1354 90) u92 92) u94 94)⟩,⟨(R u43 Z2249 43),Z6010,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u126 (R Z3208 u94 94) 126) u128 128),(R Z6950 u94 94),(R (R u126 (R Z3208 u94 94) 126) u128 128),(R (R u126 (R Z3208 u94 94) 126) u128 128)⟩⟩,⟨⟨Z767,(R Z4382 u87 87),Z767,Z767⟩,⟨Z1522,Z5198,Z1522,Z1522⟩,⟨(R u49 Z2492 49),Z6298,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3462,(R Z7139 u94 94),Z3462,Z3462⟩⟩,⟨⟨Z1003,(R (R (R Z4759 u8 8) u72 72) u78 78),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5405,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u120 Z2660 120),(R Z6554 u92 92),(R u120 Z2660 120),(R u120 Z2660 120)⟩,⟨Z3651,Z7399,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3715,Z7440,(R u65 Z24 65)⟩,⟨(R Z1039 u92 92),(R (R Z4788 u8 8) u72 72),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1849,Z5454,Z1849,Z1849⟩,⟨(R u113 Z2718 113),Z6682,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3983 u8 8) u72 72),Z7605,(R u1 Z200 1)⟩,⟨Z1157,(R Z4909 u78 78),Z1157,Z1157⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5712,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2999,Z6872,Z2999,Z2999⟩⟩,⟨⟨Z565,(R Z4188 u78 78),Z565,Z565⟩,⟨Z1403,(R Z5081 u78 78),Z1403,Z1403⟩,⟨(R u45 Z2310 45),Z6082,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u64 (R (R Z3286 u56 56) u62 62) 64),Z6977,(R u64 (R (R Z3286 u56 56) u62 62) 64),(R u64 (R (R Z3286 u56 56) u62 62) 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4536,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1585,Z5257,Z1585,Z1585⟩,⟨(R u49 Z2523 49),(R Z6366 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3524,(R Z7229 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,Z7493,(R u1 Z41 1)⟩,⟨(R Z1091 u87 87),(R (R Z4810 u8 8) u72 72),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1886,Z5478,Z1886,Z1886⟩,⟨Z2807,Z6742,Z2807,Z2807⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4010 u8 8) u72 72),(R Z7656 u94 94),(R Z268 u8 8)⟩,⟨Z1206,(R Z4952 u87 87),Z1206,Z1206⟩,⟨(R u43 Z2212 43),Z5778,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u64 Z3065 64),(R Z6908 u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R Z617 u92 92),Z4270,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1433,(R (R Z5109 u78 78) u87 87),Z1433,Z1433⟩,⟨(R u109 Z2328 109),(R Z6136 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3357,(R Z7006 u94 94),Z3357,Z3357⟩⟩,⟨⟨Z941,Z4676,Z941,Z941⟩,⟨Z1614,(R Z5313 u87 87),Z1614,Z1614⟩,⟨(R u113 Z2555 113),(R Z6416 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3578,(R Z7316 u16 16),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3823,(R Z7534 u94 94),(R u1 Z89 1)⟩,⟨Z1108,(R (R Z4844 u8 8) u72 72),Z1108,Z1108⟩,⟨(R u38 Z1964 38),(R Z5531 u87 87),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u120 Z2879 120),Z6800,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4047 u8 8) u72 72),(R (R Z7737 u92 92) u94 94),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1278 u26 26),Z5001,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2237 107),Z5978,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),Z6934,(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z694 u16 16),Z4344,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1503,(R Z5156 u78 78),Z1503,Z1503⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6214,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3432,(R Z7086 u94 94),Z3432,Z3432⟩⟩,⟨⟨Z991,(R (R Z4744 u8 8) u72 72),Z991,Z991⟩,⟨(R u64 Z1638 64),Z5370,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u113 Z2616 113),(R Z6494 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3604,(R (R Z7357 u16 16) u92 92),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3881,Z7580,(R Z166 u8 8)⟩,⟨Z1134,(R (R Z4870 u8 8) u72 72),Z1134,Z1134⟩,⟨Z2043,Z5662,Z2043,Z2043⟩,⟨(R (R Z2968 u26 26) u62 62),(R (R Z6839 u92 92) u94 94),(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R Z507 u78 78),Z4120,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5042,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u107 Z2269 107),Z6020,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u64 Z3213 64),Z6959,(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨Z776,(R Z4418 u87 87),Z776,Z776⟩,⟨(R (R Z1541 u26 26) u62 62),Z5210,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨(R u49 Z2499 49),(R Z6312 u92 92),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3467,Z7167,Z3467,Z3467⟩⟩,⟨⟨Z1007,(R (R (R Z4765 u8 8) u72 72) u78 78),Z1007,Z1007⟩,⟨Z1755,Z5416,Z1755,Z1755⟩,⟨(R u120 Z2666 120),(R Z6570 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩,⟨Z3656,Z7406,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3724,(R Z7451 u92 92),(R u65 Z28 65)⟩,⟨Z1044,(R (R Z4793 u8 8) u72 72),Z1044,Z1044⟩,⟨Z1858,Z5459,Z1858,Z1858⟩,⟨(R u113 Z2726 113),(R Z6715 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3990 u8 8) u72 72),Z7615,(R u65 Z226 65)⟩,⟨Z1161,(R Z4918 u78 78),Z1161,Z1161⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5724,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3028 107),Z6887,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z587 u16 16),Z4212,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1409 u92 92),(R Z5087 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2314 109),(R Z6108 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3318,(R Z6983 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R Z905 u26 26),Z4552,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1589,Z5265,Z1589,Z1589⟩,⟨(R u49 Z2527 49),Z6382,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3545,(R Z7293 u16 16),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,Z7508,(R u1 Z45 1)⟩,⟨Z1096,(R (R (R Z4816 u8 8) u72 72) u87 87),Z1096,Z1096⟩,⟨Z1890,Z5491,Z1890,Z1890⟩,⟨(R u120 Z2816 120),(R Z6766 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (R Z4016 u8 8) u72 72),Z7680,(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R (R Z1224 u8 8) u56 56),Z4957,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u43 Z2224 43),Z5806,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3076,(R Z6918 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R u45 Z627 45),Z4296,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1439 u26 26),(R Z5127 u78 78),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u45 Z2333 45),Z6152,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3376,Z7012,Z3376,Z3376⟩⟩,⟨⟨Z960,Z4708,Z960,Z960⟩,⟨Z1621,(R Z5329 u87 87),Z1621,Z1621⟩,⟨Z2575,Z6426,Z2575,Z2575⟩,⟨Z3585,(R (R Z7323 u16 16) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3843,Z7547,(R u65 Z115 65)⟩,⟨Z1112,(R (R Z4850 u8 8) u72 72),Z1112,Z1112⟩,⟨(R u38 Z1969 38),(R Z5541 u87 87),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6809 u94 94),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4062,(R Z7772 u94 94),(R u65 Z440 65)⟩,⟨(R u90 Z1284 90),Z5009,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2241 107),(R Z5990 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3147 109),Z6938,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨Z724,Z4352,Z724,Z724⟩,⟨Z1510,(R Z5178 u78 78),Z1510,Z1510⟩,⟨(R Z2457 u16 16),(R Z6236 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3439,(R Z7098 u94 94),Z3439,Z3439⟩⟩,⟨⟨Z995,(R (R Z4750 u8 8) u72 72),Z995,Z995⟩,⟨Z1659,Z5376,Z1659,Z1659⟩,⟨Z2648,Z6518,Z2648,Z2648⟩,⟨Z3616,(R (R Z7363 u16 16) u94 94),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z177,Z3887,(R Z7589 u92 92),Z177⟩,⟨(R Z1143 u94 94),(R (R Z4883 u8 8) u72 72),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z2048,Z5674,Z2048,Z2048⟩,⟨(R u126 Z2973 126),(R Z6848 u94 94),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4144 u78 78),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1362,Z5050,Z1362,Z1362⟩,⟨(R u107 Z2273 107),Z6042,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3237,Z6963,Z3237,Z3237⟩⟩,⟨⟨Z822,Z4490,Z822,Z822⟩,⟨Z1573,Z5217,Z1573,Z1573⟩,⟨(R u113 Z2507 113),Z6320,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3493,(R Z7181 u16 16),Z3493,Z3493⟩⟩,⟨⟨Z1018,(R (R (R Z4770 u8 8) u72 72) u87 87),Z1018,Z1018⟩,⟨Z1781,(R Z5424 u87 87),Z1781,Z1781⟩,⟨(R u120 Z2672 120),(R Z6582 u94 94),(R u120 Z2672 120),(R u120 Z2672 120)⟩,⟨Z3674,(R Z7414 u94 94),Z3674,Z3674⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33671 ok33671)

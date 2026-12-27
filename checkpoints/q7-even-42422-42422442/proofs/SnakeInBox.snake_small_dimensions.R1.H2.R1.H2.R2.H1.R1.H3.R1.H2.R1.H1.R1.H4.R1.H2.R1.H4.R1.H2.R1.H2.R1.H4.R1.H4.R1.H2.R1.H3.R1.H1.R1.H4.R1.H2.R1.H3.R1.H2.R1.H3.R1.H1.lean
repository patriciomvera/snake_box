import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s30081 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473761) (lf 8560172049193664806954) (lf 57349)) (node (lf 97318121824421) (lf 8855256889685120040976) (lf 97318121824421) (lf 97318121824421)) (node (lf 15503794375) (lf 9371810775139363586092) (lf 15503794375) (lf 15503794375)) (node (lf 66528037642281) (lf 6272631650169745866760) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 110512261111941) (lf 864780748853870616) (lf 8560226103384309628990) (lf 110512261111941)) (node (lf 16040386703) (lf 7379472332187444281368) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092016033906830) (lf 864793391090106426) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 765690006005432334) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114910844559503) (lf 107213927415852) (lf 114910844559503) (lf 114910844559503)) (node (lf 958485) (lf 756691606870229022) (lf 958485) (lf 958485)) (node (lf 581655) (lf 1080977167783411788) (lf 581655) (lf 581655)) (node (lf 1144050111280365750) (lf 11811651632) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1302559) (lf 1144027568137027662) (lf 1302559) (lf 1302559)) (node (lf 69823350956087) (lf 8855256902879259574312) (lf 69823350956087) (lf 69823350956087)) (node (lf 1826975) (lf 1004407181514620964) (lf 1826975) (lf 1826975)) (node (lf 3375385) (lf 792723698397610020) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1335443) (lf 3342703) (lf 1098975073886765104) (lf 1335443)) (node (lf 10994520700901422022666) (lf 900799095412162576) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128106595147973) (lf 8265096202707324796972) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110232232) (lf 1153012773199069192) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 11476787339) (lf 819744752982736926) (lf 9003056057440805912656) (lf 11476787339)) (node (lf 62126769446953) (lf 819738703118647320) (lf 62126769446953) (lf 62126769446953)) (node (lf 53331750395921) (lf 1080966173204283450) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507192107241) (lf 134150351650836) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408787) (lf 900827140340645946) (lf 14295408787) (lf 14295408787)) (node (lf 1107989974220161174) (lf 819741998700740638) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023575) (lf 1008919574282502222) (lf 2023575) (lf 2023575)) (node (lf 16846250171) (lf 13153894460) (lf 16846250171) (lf 16846250171))) (node (node (lf 1368227) (lf 5829855753602429288464) (lf 1368227) (lf 1368227)) (node (lf 12819325111) (lf 864783495485456424) (lf 12819325111) (lf 12819325111)) (node (lf 1925349) (lf 122606955495466) (lf 1925349) (lf 1925349)) (node (lf 3326247) (lf 140748494700580) (lf 3326247) (lf 3326247)))) (node (node (node (lf 11074183301) (lf 3473791) (lf 8781713125362212110384) (lf 11074183301)) (node (lf 59927477723179) (lf 954842293893496848) (lf 59927477723179) (lf 59927477723179)) (node (lf 8560262142083443753096) (lf 7600923349557583544374) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129722466349) (lf 140746615652360) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43432789811215) (lf 107212987891742) (lf 43432789811215) (lf 43432789811215)) (node (lf 132503030833321) (lf 8265042148516679974936) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353681) (lf 7822347334334842257472) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419314385) (lf 1153025968144105492) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12282159251) (lf 107215269232704) (lf 12282159251) (lf 12282159251)) (node (lf 991273) (lf 864777997927317534) (lf 991273) (lf 991273)) (node (lf 15101272265) (lf 140752454746120) (lf 15101272265) (lf 15101272265)) (node (lf 141304358985975) (lf 127557308317776) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 10847144912192639614982) (lf 6862900443329807499280) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1441187619047702576) (lf 9371873823335123632168) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7852597349) (lf 140752455090226) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 9003074047650059616292) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 1080971122617221136) (lf 936856480001851452) (lf 1122313)) (node (lf 11879669903) (lf 8855148807692109463576) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806735) (lf 9371873831031705026614) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203907735787) (lf 93468018163726) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 13892837519) (lf 878304193461829676) (lf 13892837519) (lf 13892837519)) (node (lf 8929061901273685835922) (lf 9371900836136794882072) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102762974726248130400632852) (lf 954873077803089992) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121131123) (lf 104464745218086) (lf 8121131123) (lf 8121131123))) (node (node (lf 118757524668552) (lf 1080973874818842696) (lf 118757524668552) (lf 118757524668552)) (node (lf 105015911276715) (lf 9371954882630858309662) (lf 105015911276715) (lf 105015911276715)) (node (lf 2056403) (lf 15570985064) (lf 2056403) (lf 2056403)) (node (lf 17248952513) (lf 7010510435711887654948) (lf 17248952513) (lf 17248952513))) (node (node (lf 3288670247) (lf 756683910288834576) (lf 3288670247) (lf 3288670247)) (node (lf 46734412128261) (lf 9371765739143089799212) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 78074452492296) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3490127) (lf 8781695105466144456742) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1106053) (lf 3162467) (lf 8781587021274110623786) (lf 1106053)) (node (lf 128104447402121) (lf 7379535378184181071888) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503777927) (lf 8265042159511796252716) (lf 15503777927) (lf 15503777927)) (node (lf 108807751456828358694338600) (lf 7231862342004387381256) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 110512261243017) (lf 89620398833688) (lf 8707908142365311565886) (lf 110512261243017)) (node (lf 1071953479747289230) (lf 8264916047727113371672) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843434573) (lf 954865381221695546) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856946225) (lf 936826793187835918) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 936845489248256136) (lf 878304194132918326) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 7852040213) (lf 7084324430306089467934) (lf 7852040213) (lf 7852040213)) (node (lf 1827033) (lf 116556286296140) (lf 1827033) (lf 1827033)) (node (lf 8523833459) (lf 127555160834096) (lf 8523833459) (lf 8523833459))) (node (node (lf 10551960982613777367054) (lf 1080980471888609364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 69823216705567) (lf 7379535391378320605224) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348696) (lf 1062965521542905892) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3408159) (lf 9002803831672416895012) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3252619) (lf 8560145030894435418160) (lf 2483101701)) (node (lf 11611234443) (lf 9371846788543219826704) (lf 11611234443) (lf 11611234443)) (node (lf 128107132035269) (lf 1008900882584829996) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 8560054936911655288840) (lf 7315742763) (lf 7315742763))) (node (node (lf 1187979) (lf 864780749256523806) (lf 1153052360450097232) (lf 1187979)) (node (lf 11216124835161333661736) (lf 8855274908481676066840) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62127843385361) (lf 7600959383852160712768) (lf 62127843385361) (lf 62127843385361)) (node (lf 141303419363561) (lf 7674584206371291693076) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14295408773) (lf 954870335869190202) (lf 14295408773) (lf 14295408773)) (node (lf 450601) (lf 9371765731446508404766) (lf 450601) (lf 450601)) (node (lf 5973385289) (lf 1008922872817385556) (lf 5973385289) (lf 5973385289)) (node (lf 17248985325) (lf 15972810812) (lf 17248985325) (lf 17248985325))) (node (node (lf 3020234789) (lf 6862873421732043227152) (lf 3020234789) (lf 3020234789)) (node (lf 17114325179) (lf 8265042157312772997160) (lf 17114325179) (lf 17114325179)) (node (lf 1925351) (lf 1062965521945559082) (lf 1925351) (lf 1925351)) (node (lf 3326251) (lf 7674728330355460833316) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 734170311808974864) (lf 855781789896507442) (lf 2617319431)) (node (lf 59927477723173) (lf 1080943083460100112) (lf 59927477723173) (lf 59927477723173)) (node (lf 5167996939) (lf 864791192066850870) (lf 5167996939) (lf 5167996939)) (node (lf 132507057873069) (lf 8707745983091911983112) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365063) (lf 837761900606865448) (lf 87420906365063) (lf 87420906365063)) (node (lf 132503030800529) (lf 954846689524023320) (lf 132503030800529) (lf 132503030800529)) (node (lf 1080987069898670224) (lf 9371873836529263165504) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818464107210014896) (lf 96768029491236) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 6715326495144419672198) (lf 954870336271843392) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8120705049) (lf 900806794946347038) (lf 8120705049) (lf 8120705049)) (node (lf 1007709) (lf 14161313828) (lf 1007709) (lf 1007709)) (node (lf 140204578889967) (lf 129757942218856) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 100616656707719) (lf 7822131135164449013776) (lf 100616656707719) (lf 100616656707719)) (node (lf 17181450430) (lf 9371954888128416448552) (lf 17181450430) (lf 17181450430)) (node (lf 7315693605) (lf 129756532932668) (lf 7315693605) (lf 7315693605)) (node (lf 3408201) (lf 8560054953404329705510) (lf 3408201) (lf 3408201)))) (node (node (node (lf 40134926082057) (lf 107212048367632) (lf 1044949469739221052) (lf 40134926082057)) (node (lf 16040468647) (lf 7084306412609045069848) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465358) (lf 9371900852629469298742) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192058063) (lf 104463134605326) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 44531361898505) (lf 900827139401121836) (lf 44531361898505) (lf 44531361898505)) (node (lf 958515) (lf 1080947481506611224) (lf 958515) (lf 958515)) (node (lf 134704738771093) (lf 8265069196502723313736) (lf 134704738771093) (lf 134704738771093)) (node (lf 16443547861) (lf 17181229094) (lf 16443547861) (lf 16443547861))) (node (node (lf 3959644171) (lf 109964249989192) (lf 3959644171) (lf 3959644171)) (node (lf 1126004372998078618) (lf 6715389554328785485864) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056347) (lf 16376291444) (lf 2056347) (lf 2056347)) (node (lf 3187075) (lf 1153012775078117412) (lf 3187075) (lf 3187075))) (node (node (lf 7046766631) (lf 7084324422609508073488) (lf 7046766631) (lf 7046766631)) (node (lf 125908377215173) (lf 7600896322462261133356) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449927719) (lf 91268592222216) (lf 7449927719) (lf 7449927719)) (node (lf 3391829) (lf 8707655929791062081578) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 9003074050948594499626) (lf 1597573)) (node (lf 128104984289417) (lf 7379562399781945344016) (lf 128104984289417) (lf 128104984289417)) (node (lf 44535120437257) (lf 927836086473424940) (lf 44535120437257) (lf 44535120437257)) (node (lf 132506789388489) (lf 1153011673687425032) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7379454317793297612932) (lf 1080971123154092056) (lf 8560226106682844512324) (lf 7379454317793297612932)) (node (lf 1450033) (lf 6863008534118911098904) (lf 1450033) (lf 1450033)) (node (lf 44535523123217) (lf 1144016568389828666) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695761) (lf 7674728318260832927758) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013756563) (lf 1008906383028650038) (lf 12013756563) (lf 12013756563)) (node (lf 34638307680295) (lf 7822194193255813709854) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728711) (lf 1144037459110920268) (lf 1728711) (lf 1728711)) (node (lf 2089211) (lf 17181311024) (lf 2089211) (lf 2089211))) (node (node (lf 999903581552459926) (lf 123156242038880) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691405471) (lf 837761897721184296) (lf 106115691405471) (lf 106115691405471)) (node (lf 1153045214564909264) (lf 950352991003951142) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178789) (lf 8707664933691781955620) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3506553) (lf 1153029268558086192) (lf 4630814725)) (node (lf 15772115115) (lf 1080943082922934288) (lf 15772115115) (lf 15772115115)) (node (lf 128106595131529) (lf 1144008871808794668) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 8560081958509419560968) (lf 15906726091) (lf 15906726091))) (node (node (lf 1417361) (lf 107212987531294) (lf 1153052362060709992) (lf 1417361)) (node (lf 11879686289) (lf 864774696439644184) (lf 11879686289) (lf 11879686289)) (node (lf 132505178595529) (lf 900825486644019264) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419363505) (lf 792714902304587796) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3691192343) (lf 1080971125435793466) (lf 3691192343) (lf 3691192343)) (node (lf 4362526745) (lf 837756400163045406) (lf 4362526745) (lf 4362526745)) (node (lf 8120967257) (lf 1144030862041350228) (lf 8120967257) (lf 8120967257)) (node (lf 16779215084) (lf 114361960628286) (lf 16779215084) (lf 16779215084))) (node (node (lf 1026915284316102818) (lf 7822104113566684741648) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 140200551833759) (lf 927833887450169384) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990891) (lf 116010288382000) (lf 1990891) (lf 1990891)) (node (lf 3391803) (lf 8560226089090658467876) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11208302727) (lf 837759150552727568) (lf 1098976173398392882) (lf 11208302727)) (node (lf 15906218155) (lf 6715326495137909162008) (lf 15906218155) (lf 15906218155)) (node (lf 59928551710789) (lf 900819989085880374) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177901) (lf 1153035862943596552) (lf 16175177901) (lf 16175177901))) (node (node (lf 113810124972175) (lf 1008898686447255592) (lf 113810124972175) (lf 113810124972175)) (node (lf 3959873587) (lf 1143997876692156440) (lf 3959873587) (lf 3959873587)) (node (lf 1745107) (lf 9371900858127027437632) (lf 1745107) (lf 1745107)) (node (lf 7986913395) (lf 107763145932836) (lf 7986913395) (lf 7986913395))) (node (node (lf 1677893641) (lf 1080971125838446656) (lf 1677893641) (lf 1677893641)) (node (lf 34638710399019) (lf 86869472280606) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007691) (lf 14966718512) (lf 1007691) (lf 1007691)) (node (lf 9445881518900173848766) (lf 130857722298476) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 15503515783) (lf 9371657637358869921808) (lf 15503515783) (lf 15503515783)) (node (lf 1597507) (lf 6863008545114027376684) (lf 1597507) (lf 1597507)) (node (lf 15638241477) (lf 1044951124778221630) (lf 15638241477) (lf 15638241477)) (node (lf 3391821) (lf 1153018272770555942) (lf 3391821) (lf 3391821)))) (node (node (node (lf 92918464454791) (lf 878294296514854936) (lf 140751447654460) (lf 92918464454791)) (node (lf 12819194023) (lf 7822176175558769311768) (lf 12819194023) (lf 12819194023)) (node (lf 131405666967755) (lf 1080963974181027894) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175194319) (lf 134149948997646) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389090457605750792) (lf 927848737165393964) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3422855189) (lf 6715371534432717832222) (lf 3422855189) (lf 3422855189)) (node (lf 1098997070630109332) (lf 954873080219074632) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 8121147447) (lf 104465013653546) (lf 8121147447) (lf 8121147447))) (node (node (lf 1532059) (lf 123156241842252) (lf 1532059) (lf 1532059)) (node (lf 35738222026797) (lf 8264916056523206393896) (lf 35738222026797) (lf 35738222026797)) (node (lf 6241820749) (lf 1004393987374891044) (lf 6241820749) (lf 6241820749)) (node (lf 3514795) (lf 7010528450110397169700) (lf 3514795) (lf 3514795))) (node (node (lf 57727649128485) (lf 8264916043329066860560) (lf 57727649128485) (lf 57727649128485)) (node (lf 1026930679425286276) (lf 9371783753541599313964) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 104462731952136) (lf 15638257831) (lf 15638257831)) (node (lf 3408215) (lf 8707664936990316838954) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1597575) (lf 3195245) (lf 855780690384879664) (lf 1597575)) (node (lf 1044928033423917192) (lf 8265006115321614434320) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135164195684672269221896) (lf 1144008871808434220) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1080992019110461640) (lf 7010510420318724866056) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 1171595) (lf 1144021517937393688) (lf 1153049061109858372) (lf 1171595)) (node (lf 35737416605713) (lf 7600878297068635340824) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395977) (lf 9371900854828492554298) (lf 53331750395977) (lf 53331750395977)) (node (lf 13577312605488510992464) (lf 96766955749396) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5704458261) (lf 107214598504502) (lf 5704458261) (lf 5704458261)) (node (lf 100617327796375) (lf 9371720695450234617886) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023647) (lf 8265096221399022469198) (lf 2023647) (lf 2023647)) (node (lf 17114816755) (lf 129754318340146) (lf 17114816755) (lf 17114816755))) (node (node (lf 303139) (lf 131954482544752) (lf 303139) (lf 303139)) (node (lf 140200686117047) (lf 7600923341861002149928) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564909264) (lf 950356289807319082) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3162407) (lf 936838887815741476) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3359103) (lf 9002947953457562779696) (lf 13221568645)) (node (lf 33538393350187) (lf 8855364976076177129488) (lf 33538393350187) (lf 33538393350187)) (node (lf 7969930299079227113608) (lf 837769594302578742) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040943787) (lf 936823494652952584) (lf 16040943787) (lf 16040943787))) (node (node (lf 17043571204107) (lf 1080971123556745246) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174686377) (lf 8855301930079440338968) (lf 16174686377) (lf 16174686377)) (node (lf 132505178595473) (lf 1008911876090331200) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507057856689) (lf 855765297222090772) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10671562903) (lf 1144021520219095098) (lf 10671562903) (lf 10671562903)) (node (lf 532521) (lf 7600923336363444011038) (lf 532521) (lf 532521)) (node (lf 8120901657) (lf 1144046255204139120) (lf 8120901657) (lf 8120901657)) (node (lf 14093884496544902398014) (lf 114362363281476) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10846928731713944436742) (lf 9371630615761105649680) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4362592317) (lf 1144006672785178664) (lf 4362592317) (lf 4362592317)) (node (lf 1990819) (lf 1062972119417978928) (lf 1990819) (lf 1990819)) (node (lf 3506497) (lf 8707908128071660404772) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13355835527) (lf 89619861962768) (lf 1153055656971763762) (lf 13355835527)) (node (lf 15906218149) (lf 711652309108768792) (lf 15906218149) (lf 15906218149)) (node (lf 12249124497688531386436) (lf 1080963973643862070) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826572574823) (lf 1153051256106614792) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13892706443) (lf 878301994438541356) (lf 13892706443) (lf 13892706443)) (node (lf 837769598262853778) (lf 9371873814539030609944) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1744981) (lf 1080969471739166784) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 134151425392676) (lf 16846315699) (lf 16846315699))) (node (node (lf 972861642219094152) (lf 1144021520621748288) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576115755) (lf 8855392005370522796062) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827019) (lf 14161526846) (lf 1827019) (lf 1827019)) (node (lf 17249067201) (lf 17181868148) (lf 17249067201) (lf 17249067201))) (node (node (lf 26940786663461) (lf 756683907336044560) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 7600878308063751618604) (lf 1663171) (lf 1663171)) (node (lf 15906676901) (lf 140752455237700) (lf 15906676901) (lf 15906676901)) (node (lf 3359055) (lf 1153025969352065062) (lf 3359055) (lf 3359055)))) (node (node (node (lf 110512261111943) (lf 878301993096364056) (lf 1071986461069115452) (lf 110512261111943)) (node (lf 16040583339) (lf 9371702677753190219800) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092566125297862) (lf 864793388137316410) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773452495) (lf 7674584203072756809742) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 9731956873) (lf 1008913530458210348) (lf 9731956873) (lf 9731956873)) (node (lf 499733) (lf 7600815249972386922526) (lf 499733) (lf 499733)) (node (lf 729111) (lf 1080973869785677896) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 130853293113386) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550627475) (lf 139651063988300) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244535) (lf 7084369471799921393704) (lf 35738356244535) (lf 35738356244535)) (node (lf 778271) (lf 1004399484933111844) (lf 778271) (lf 778271)) (node (lf 3375377) (lf 8707628904894762926116) (lf 3375377) (lf 3375377))) (node (node (lf 3288670217) (lf 6863008529720864587792) (lf 3288670217) (lf 3288670217)) (node (lf 5302198343) (lf 7822284272944942678060) (lf 5302198343) (lf 5302198343)) (node (lf 15503777959) (lf 129751499767816) (lf 15503777959) (lf 15503777959)) (node (lf 3318163) (lf 1062942977796046890) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3490145) (lf 8707746001783609655338) (lf 90117)) (node (lf 92919941079177) (lf 819734305072136208) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 900814488574951468) (lf 13490512007) (lf 13490512007)) (node (lf 62129453998121) (lf 6493992579054663139336) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92919001391241) (lf 864774695835664408) (lf 8707800055974254477374) (lf 92919001391241)) (node (lf 16040583311) (lf 774702703892070424) (lf 16040583311) (lf 16040583311)) (node (lf 1712209) (lf 9371810782835944980538) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 8707628892800135020558) (lf 1974385) (lf 1974385))) (node (node (lf 11879456905) (lf 1144008874291871788) (lf 11879456905) (lf 11879456905)) (node (lf 4093943829) (lf 9371702681051725103134) (lf 4093943829) (lf 4093943829)) (node (lf 974871) (lf 113257751363660) (lf 974871) (lf 974871)) (node (lf 8121131113) (lf 104465416306736) (lf 8121131113) (lf 8121131113))) (node (node (lf 10551960965571011592206) (lf 1008922875703066708) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 69823350956063) (lf 819747499211669544) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843297) (lf 950373881590972452) (lf 1843297) (lf 1843297)) (node (lf 3408153) (lf 7674638258362913259556) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1597587) (lf 3457393) (lf 140749300006960) (lf 1597587)) (node (lf 10994736881380184383522) (lf 8265042144118633463824) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 110514274869385) (lf 8855392013067104190508) (lf 110514274869385) (lf 110514274869385)) (node (lf 1080992018976014504) (lf 765686707470549000) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 13624270987) (lf 878301993499017246) (lf 8781713142954398154832) (lf 13624270987)) (node (lf 62125695639569) (lf 9371765728147973521432) (lf 62125695639569) (lf 62125695639569)) (node (lf 62127843418129) (lf 9372026955618059157562) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363565) (lf 17181081620) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876933) (lf 107214866579514) (lf 10268876933) (lf 10268876933)) (node (lf 1107986125593821334) (lf 8264961087021922041886) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002143725928598) (lf 1080977168320561230) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249034485) (lf 13959299132) (lf 17249034485) (lf 17249034485))) (node (node (lf 1400995) (lf 6198790635077291409424) (lf 1400995) (lf 1400995)) (node (lf 105015911309471) (lf 9371810772940340330536) (lf 105015911309471) (lf 105015911309471)) (node (lf 1990885) (lf 950367284923760682) (lf 1990885) (lf 1990885)) (node (lf 3162411) (lf 8560145024297365651492) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3506559) (lf 9003074054247129382960) (lf 13221666949)) (node (lf 33538393350181) (lf 9371900831738748370960) (lf 33538393350181) (lf 33538393350181)) (node (lf 1663051) (lf 7822284278442500816950) (lf 1663051) (lf 1663051)) (node (lf 13429734148749317144620) (lf 8560145008904202862600) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 87420906365067) (lf 1144003926154002462) (lf 87420906365067) (lf 87420906365067)) (node (lf 132504104607917) (lf 8855337958876459368472) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670280) (lf 8265069192104676802624) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132506789224625) (lf 1153035863748902932) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671546503) (lf 927847087293972544) (lf 10671546503) (lf 10671546503)) (node (lf 991257) (lf 9371810767442782191646) (lf 991257) (lf 991257)) (node (lf 15101272217) (lf 14966439950) (lf 15101272217) (lf 15101272217)) (node (lf 141304358953199) (lf 129756331606096) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12282306727) (lf 7084261372214724771856) (lf 12282306727) (lf 12282306727)) (node (lf 141300197744817) (lf 8265096200508301541416) (lf 141300197744817) (lf 141300197744817)) (node (lf 7047258181) (lf 116011227922492) (lf 7047258181) (lf 7047258181)) (node (lf 3293509) (lf 1153051257985663012) (lf 3293509) (lf 3293509)))) (node (node (node (lf 22541666230281) (lf 79172890550288) (lf 1044942872669356092) (lf 22541666230281)) (node (lf 16040468651) (lf 711652312061558808) (lf 16040468651) (lf 16040468651)) (node (lf 61028197556295) (lf 8265096208204882935862) (lf 61028197556295) (lf 61028197556295)) (node (lf 132507192090831) (lf 96766553096206) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 7600770206283894702214) (lf 864785697394393132) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 499763) (lf 8855446045267516456984) (lf 499763) (lf 499763)) (node (lf 102762974708232082422267924) (lf 1008916274136842312) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66528306045013) (lf 114360350015526) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1269787) (lf 109959216431139) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 1080950780041494558) (lf 102816351084699) (lf 102816351084699)) (node (lf 1728667) (lf 15571083368) (lf 1728667) (lf 1728667)) (node (lf 17248821441) (lf 7674593222366639472676) (lf 17248821441) (lf 17248821441))) (node (node (lf 26940786663433) (lf 9371702673355143708688) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 7084387488397454164012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 639585917903945736) (lf 1892455) (lf 1892455)) (node (lf 3539279) (lf 6567833617236861780010) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1138821) (lf 3228003) (lf 1153035865225297962) (lf 1138821)) (node (lf 97318121808009) (lf 7822257235954015617040) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486430125394151096454) (lf 8855337969871575646252) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789404873) (lf 8560027915313891016712) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6198790635083801870468) (lf 107212584878104) (lf 8781695118660283990078) (lf 6198790635083801870468)) (node (lf 1071961176731369614) (lf 8855211858086892765208) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 44535523155985) (lf 1008908577555447866) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913489) (lf 1062927584633257998) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 864791194952532022) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7379472335485979164702) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 1144030862041055308) (lf 1777863) (lf 1777863)) (node (lf 8523833451) (lf 129754184122416) (lf 8523833451) (lf 8523833451))) (node (node (lf 86441664369572064459407374) (lf 116561319755860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216672799) (lf 837761894768394280) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348688) (lf 1062972118612672548) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3473695) (lf 1153018272636338212) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630585349) (lf 3408249) (lf 8707718983484380266544) (lf 4630585349)) (node (lf 15772000427) (lf 927820693310636048) (lf 15772000427) (lf 15772000427)) (node (lf 114912455598217) (lf 9371954890327439704108) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960491) (lf 8707628889501600137224) (lf 7449960491) (lf 7449960491))) (node (node (lf 11611021451) (lf 878307491057238046) (lf 1153055658985029712) (lf 11611021451)) (node (lf 11216124835161333628944) (lf 837753101628162072) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 62128917192721) (lf 7822320312737077985344) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192074449) (lf 9002749779680795328532) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 954846693886673028) (lf 1008908582051905594) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 450585) (lf 7084387480700872769566) (lf 450585) (lf 450585)) (node (lf 8120901717) (lf 9371954912317672259668) (lf 8120901717) (lf 8120901717)) (node (lf 140754267570412) (lf 16375513148) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 88255274378863047984037892) (lf 7084234350616960499728) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 140200551866527) (lf 8855337967672552390696) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990887) (lf 1071972721200316458) (lf 1990887) (lf 1990887)) (node (lf 3178801) (lf 8560172045895129923620) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617368583) (lf 878285499884830736) (lf 936846584397135922) (lf 2617368583)) (node (lf 11879686315) (lf 1143993478646005776) (lf 11879686315) (lf 11879686315)) (node (lf 15772278987) (lf 9371810780636921724982) (lf 15772278987) (lf 15772278987)) (node (lf 15906726061) (lf 1153029265873731592) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731956871) (lf 878304193193394216) (lf 9731956871) (lf 9731956871)) (node (lf 132504104607889) (lf 1008889885857775640) (lf 132504104607889) (lf 132504104607889)) (node (lf 8855446076609906933904) (lf 8265096213702441074752) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 8892402629997261095088) (lf 97867541135396) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1253401) (lf 1008911880586788928) (lf 1253401) (lf 1253401)) (node (lf 8120508441) (lf 954849988058906654) (lf 8120508441) (lf 8120508441)) (node (lf 761883) (lf 14966620196) (lf 761883) (lf 761883)) (node (lf 9445881521099734106334) (lf 130857453863016) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875314855) (lf 8264852992934283558928) (lf 127005875314855) (lf 127005875314855)) (node (lf 140750441922736) (lf 1080956277599633448) (lf 140750441922736) (lf 140750441922736)) (node (lf 6778560549) (lf 129757338239036) (lf 6778560549) (lf 6778560549)) (node (lf 3424585) (lf 1153014974235623462) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79791760605864921497911300) (lf 1144021517400522768) (lf 1062963868517138492) (lf 79791760605864921497911300)) (node (lf 12819243151) (lf 7379454317788934766616) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929432590) (lf 8855446061760190873654) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194343) (lf 114358739402766) (lf 16175194343) (lf 16175194343))) (node (node (lf 44533509398543) (lf 94568939356204) (lf 44533509398543) (lf 44533509398543)) (node (lf 4094058533) (lf 9372026936926361485336) (lf 4094058533) (lf 4094058533)) (node (lf 134704470204565) (lf 8855365006862502707272) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706416615636) (lf 96768432144426) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1302683) (lf 1144024269602144328) (lf 1302683) (lf 1302683)) (node (lf 1126004372998013082) (lf 6862963506918730334248) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126021966727823514) (lf 2097235) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 3252619) (lf 6494019616045590200356) (lf 3252619) (lf 3252619))) (node (node (lf 57727112241161) (lf 7379472327789397770256) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 7822257251347178405932) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040927463) (lf 93467615510536) (lf 16040927463) (lf 16040927463)) (node (lf 3424597) (lf 9002803834970951778346) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1153051258388316202) (lf 1138823)) (node (lf 792726454291169416) (lf 864770298393133072) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 57729259970569) (lf 1008900880974053420) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789388457) (lf 6272640657369000624136) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793767399558) (lf 89620399194136) (lf 8707800059272789360708) (lf 7379454317793767399558)) (node (lf 35737416605737) (lf 7084369463003828371480) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192783) (lf 927843785873408058) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695729) (lf 1153035863346249742) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 7748434236364146507923) (lf 1008913531129298998) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 8264916051025648255006) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 131949449314380) (lf 2023635) (lf 2023635)) (node (lf 2056435) (lf 11945869362) (lf 2056435) (lf 2056435))) (node (node (lf 999903581552459918) (lf 123158389522528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200686117051) (lf 9371783751342576058408) (lf 140200686117051) (lf 140200686117051)) (node (lf 123709958062288) (lf 1004399485067329574) (lf 123709958062288) (lf 123709958062288)) (node (lf 3195173) (lf 9002812838871671652388) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1122437) (lf 3187075) (lf 8560226095687728234544) (lf 1122437)) (node (lf 8633913990596238000266) (lf 79172890886160) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 119311039013001) (lf 7084387493895012302902) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906726059) (lf 8707655911099364409352) (lf 15906726059) (lf 15906726059))) (node (node (lf 1417349) (lf 927848736225869854) (lf 1153052362329145452) (lf 1417349)) (node (lf 16174686381) (lf 7600923333064909127704) (lf 16174686381) (lf 16174686381)) (node (lf 114912858284177) (lf 9371846814931498893376) (lf 114912858284177) (lf 114912858284177)) (node (lf 132507191877809) (lf 7674647256766074994708) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 2080563219) (lf 102265521111098) (lf 2080563219) (lf 2080563219)) (node (lf 8120705079) (lf 9371783745845017919518) (lf 8120705079) (lf 8120705079)) (node (lf 6510288921) (lf 1080987063925211232) (lf 6510288921) (lf 6510288921)) (node (lf 17181868268) (lf 127556100358206) (lf 17181868268) (lf 17181868268))) (node (node (lf 8412490009117514285188) (lf 8264825971336519286800) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 1008898681950797864) (lf 17114325151) (lf 17114325151)) (node (lf 1925315) (lf 122607358148656) (lf 1925315) (lf 1925315)) (node (lf 3506491) (lf 8707800041680603316260) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13355786375) (lf 878304191582781456) (lf 140749434224690) (lf 13355786375)) (node (lf 11879686309) (lf 6862900447727854010392) (lf 11879686309) (lf 11879686309)) (node (lf 59928820162629) (lf 9371846809433940754486) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676909) (lf 8707908112678497615880) (lf 15906676909) (lf 15906676909))) (node (node (lf 13892722831) (lf 1008913530189774888) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 7822347312344609701912) (lf 102816619585683) (lf 102816619585683)) (node (lf 1728707) (lf 8855446067257749012544) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 114360215797796) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573011789929414664) (lf 105564055994432) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638710399003) (lf 1144001175227039774) (lf 34638710399003) (lf 34638710399003)) (node (lf 614427) (lf 14966734898) (lf 614427) (lf 614427)) (node (lf 9408965512754617893054) (lf 134156257230956) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005875298439) (lf 6862945479326081286160) (lf 127005875298439) (lf 127005875298439)) (node (lf 565315) (lf 7084369473998944649260) (lf 565315) (lf 565315)) (node (lf 15638241445) (lf 1062965523287736382) (lf 15638241445) (lf 15638241445)) (node (lf 3440973) (lf 882796790993616934) (lf 3440973) (lf 3440973)))) (node (node (node (lf 110510650499207) (lf 774708756306296856) (lf 1062977062656868412) (lf 110510650499207)) (node (lf 11476983951) (lf 8264898033328603856920) (lf 11476983951) (lf 11476983951)) (node (lf 114912858300559) (lf 9372026953419035902006) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773485263) (lf 17181032462) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1225023082331250702) (lf 954857689941966892) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 7852154917) (lf 7084306415907579953182) (lf 7852154917) (lf 7852154917)) (node (lf 1098995421161226388) (lf 9371900862525073948744) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8523800691) (lf 114360618450986) (lf 8523800691) (lf 8523800691))) (node (node (lf 10671579283) (lf 123158389325900) (lf 10671579283) (lf 10671579283)) (node (lf 4094124077) (lf 774711502937882664) (lf 4094124077) (lf 4094124077)) (node (lf 794719) (lf 950352990869733412) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 7231889378995314442276) (lf 3178761) (lf 3178761))) (node (node (lf 2751766537) (lf 8855211853688846254096) (lf 2751766537) (lf 2751766537)) (node (lf 8412670170696942895236) (lf 7379562415175108132908) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577847527) (lf 107761266884616) (lf 16577847527) (lf 16577847527)) (node (lf 3424599) (lf 855777391849996330) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3309933) (lf 936845484885508144) (lf 1204363)) (node (lf 1044931881915957384) (lf 8855301925681393827856) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 99135754527527676485877768) (lf 7822347323339725979692) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1080992019110461608) (lf 8560036922513145774088) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1269899) (lf 878294296917508126) (lf 1153052359644790852) (lf 1269899)) (node (lf 62126769446957) (lf 7822239225953552613400) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843418185) (lf 8855446063959214129210) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 97866467393556) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5704425477) (lf 1144014371850010678) (lf 5704425477) (lf 5704425477)) (node (lf 135801968418983) (lf 6863008537417445982238) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826967) (lf 954876378753957966) (lf 1826967) (lf 1826967)) (node (lf 17114816747) (lf 134152364916786) (lf 17114816747) (lf 17114816747))) (node (node (lf 319523) (lf 1144046259834699888) (lf 319523) (lf 319523)) (node (lf 12953575583) (lf 7822284270745919422504) (lf 12953575583) (lf 12953575583)) (node (lf 876647) (lf 1004399485335765034) (lf 876647) (lf 876647)) (node (lf 3211559) (lf 1044925280483246116) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1220741) (lf 3383707) (lf 8707908134668730171440) (lf 1220741)) (node (lf 59926672416811) (lf 927820696129224720) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560226109437932765320) (lf 9371783759039157452854) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15772246187) (lf 1044909887320457224) (lf 15772246187) (lf 15772246187))) (node (node (lf 43431850270731) (lf 86869471944734) (lf 43431850270731) (lf 43431850270731)) (node (lf 12953460881) (lf 864774699392434200) (lf 12953460881) (lf 12953460881)) (node (lf 132506252353737) (lf 1080969471202000960) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347153) (lf 936830091722719252) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10268893319) (lf 900825489529700416) (lf 10268893319) (lf 10268893319)) (node (lf 532505) (lf 7822284265248361283614) (lf 532505) (lf 532505)) (node (lf 15101272277) (lf 950352988990685192) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544365527102) (lf 129755526299716) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10847144912192706764834) (lf 6198817656675055681552) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 35738356260913) (lf 7822347321140702724136) (lf 35738356260913) (lf 35738356260913)) (node (lf 1597603) (lf 140751649767472) (lf 1597603) (lf 1597603)) (node (lf 3522881) (lf 8781695104366632828964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208417415) (lf 107212048007184) (lf 1062953972912341052) (lf 11208417415)) (node (lf 1062946280693907620) (lf 7600770210677578252312) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12249124504285802504266) (lf 100063611813942) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826572574799) (lf 1153052355618258952) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671480967) (lf 837764092583575587) (lf 10671480967) (lf 10671480967)) (node (lf 1089973376620322978) (lf 8265096191712208519192) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 64327135043605) (lf 9372026958916594040896) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 17181212708) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118757524684948) (lf 109964249628744) (lf 118757524684948) (lf 118757524684948)) (node (lf 34638576115739) (lf 954849990474891294) (lf 34638576115739) (lf 34638576115739)) (node (lf 2056415) (lf 14161576004) (lf 2056415) (lf 2056415)) (node (lf 141304358904033) (lf 6272640672762163413028) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 2751782949) (lf 7600815242275805528080) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 7822239236948668891180) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 140752455336016) (lf 16443547845) (lf 16443547845)) (node (lf 3408207) (lf 8560226090190170095654) (lf 3408207) (lf 3408207)))) (node (node (node (lf 84122371432581) (lf 837759151089598488) (lf 140753326932028) (lf 84122371432581)) (node (lf 16040419471) (lf 6715389545532692463640) (lf 16040419471) (lf 16040419471)) (node (lf 8191291231262545068174) (lf 7822284280641524072506) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718439) (lf 8560027918612425900046) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456911) (lf 1080958479508570156) (lf 11879456911) (lf 11879456911)) (node (lf 958525) (lf 7822176178857304195102) (lf 958525) (lf 958525)) (node (lf 680007) (lf 9372026963314640552008) (lf 680007) (lf 680007)) (node (lf 17114783975) (lf 134151828045866) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627467) (lf 954876383787122766) (lf 12550627467) (lf 12550627467)) (node (lf 35738356244511) (lf 7379517376979811090472) (lf 35738356244511) (lf 35738356244511)) (node (lf 1843423) (lf 116009483075620) (lf 1843423) (lf 1843423)) (node (lf 3408145) (lf 9002776810074652622884) (lf 3408145) (lf 3408145))) (node (node (lf 7046832169) (lf 7084369458605781860368) (lf 7046832169) (lf 7046832169)) (node (lf 6912860231) (lf 8265006130714777223212) (lf 6912860231) (lf 6912860231)) (node (lf 9076870068535266164902) (lf 134149546344456) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375457) (lf 140748897353770) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 8560226092389193351210) (lf 90119)) (node (lf 128104447402149) (lf 9371765723749927010320) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 7600959372857044434988) (lf 15503843527) (lf 15503843527)) (node (lf 66527500509225) (lf 738665109706276872) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 110511187435657) (lf 878307490654584856) (lf 8781587032269226901566) (lf 110511187435657)) (node (lf 855780697633505422) (lf 7600833261072361553944) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523156041) (lf 8855337977568157040698) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946281) (lf 1153014972625010702) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940553) (lf 1144021519279570988) (lf 14026940553) (lf 14026940553)) (node (lf 7852236837) (lf 6715389548831227346974) (lf 7852236837) (lf 7852236837)) (node (lf 103367511432038938879508502) (lf 1008922871206674508) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496543863466164312) (lf 107763951239216) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10551960982613777399830) (lf 1008922877850550356) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576148511) (lf 9371765736944066543656) (lf 34638576148511) (lf 34638576148511)) (node (lf 12986944728738600517712) (lf 1004417077119418404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3424537) (lf 8560081973902582349860) (lf 3424537) (lf 3424537)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 7231979457584931782704) (lf 7158066364012550996100)) (node (lf 10994736873683535806474) (lf 8855337954478412857360) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595147913) (lf 954857687056285740) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 7231889363602151653384) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476885643) (lf 837759151492251678) (lf 9003074071839315427408) (lf 11476885643)) (node (lf 62126769446929) (lf 7084387477402337886232) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192777) (lf 1144016568390189114) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107217) (lf 6567779561946705330196) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14295441557) (lf 927848738104918074) (lf 14295441557) (lf 14295441557)) (node (lf 1107989974220062870) (lf 8855256897381701435422) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 1144027563506466894) (lf 1777753) (lf 1777753)) (node (lf 17249034477) (lf 15570108476) (lf 17249034477) (lf 17249034477))) (node (node (lf 1466531) (lf 6346364587667236257808) (lf 1466531) (lf 1466531)) (node (lf 140200551866551) (lf 900812289551695912) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876163) (lf 1004417077522071594) (lf 1876163) (lf 1876163)) (node (lf 3195179) (lf 8707718976887310499876) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 1153051258790969392) (lf 13221798021)) (node (lf 59926672416805) (lf 8855446040869469945872) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302231115) (lf 8265006136212335362102) (lf 5302231115) (lf 5302231115)) (node (lf 13429720636300764741676) (lf 1153025967338799112) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731956875) (lf 1144021518340046878) (lf 9731956875) (lf 9731956875)) (node (lf 106114751733905) (lf 900803496411463704) (lf 106114751733905) (lf 106114751733905)) (node (lf 1008921229322158224) (lf 8855365002464456196160) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 141303419117745) (lf 91270471270436) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 12282224791) (lf 927848738507571264) (lf 12282224791) (lf 12282224791)) (node (lf 4362412057) (lf 7822320294045380313118) (lf 4362412057) (lf 4362412057)) (node (lf 14564270233) (lf 140752454795278) (lf 14564270233) (lf 14564270233)) (node (lf 141304358953151) (lf 130855843250256) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11342766215) (lf 7379409277394614468624) (lf 11342766215) (lf 11342766215)) (node (lf 12953567408) (lf 954855488033030184) (lf 12953567408) (lf 12953567408)) (node (lf 7047258149) (lf 122608297689148) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 1153052357497307172) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852274697) (lf 89619862323216) (lf 1071964470836232252) (lf 40133852274697)) (node (lf 12819243175) (lf 9371657641756916432920) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465414) (lf 8855392018564662329398) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16175194347) (lf 97866064740366) (lf 16175194347) (lf 16175194347))) (node (node (lf 1187857) (lf 878307491996762156) (lf 1187857) (lf 1187857)) (node (lf 417829) (lf 1008889887468552216) (lf 417829) (lf 417829)) (node (lf 102762974726246480931749908) (lf 1080973869248512072) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121131093) (lf 127554489745446) (lf 8121131093) (lf 8121131093))) (node (node (lf 3959676955) (lf 109962102505544) (lf 3959676955) (lf 3959676955)) (node (lf 855786745484361882) (lf 9372026940224896368670) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 2056395) (lf 15839518828) (lf 2056395) (lf 2056395)) (node (lf 141303419248833) (lf 8560036937906308562980) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 57727649128487) (lf 6715389541134645952528) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 7379535393577343860780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 1152999579059339272) (lf 7449944167) (lf 7449944167)) (node (lf 3244369) (lf 792726996932493354) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204357) (lf 3309923) (lf 8707908131370195288106) (lf 1204357)) (node (lf 128104984289445) (lf 837748703581650960) (lf 128104984289445) (lf 128104984289445)) (node (lf 1646665) (lf 900814491527741484) (lf 1646665) (lf 1646665)) (node (lf 132506789404841) (lf 8707601867903835865096) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 7379382255801213173892) (lf 927848735823216664) (lf 8781713133058793504830) (lf 7379382255801213173892)) (node (lf 1071961176731336846) (lf 774702706844860440) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53331750412361) (lf 1080966172667117626) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856913457) (lf 140747018305550) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 878307492667850806) (lf 12013707411) (lf 12013707411)) (node (lf 3691405351) (lf 774706002426953758) (lf 3691405351) (lf 3691405351)) (node (lf 2023641) (lf 1080987063388209228) (lf 2023641) (lf 2023641)) (node (lf 8523833403) (lf 130853695766576) (lf 8523833403) (lf 8523833403))) (node (node (lf 105014031999119) (lf 1080987066810892384) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691405495) (lf 7822257249148155150376) (lf 106115691405495) (lf 106115691405495)) (node (lf 1585320401457315920) (lf 140751649669156) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3490079) (lf 801730897652367396) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 8781505959779352690736) (lf 2483200005)) (node (lf 129205167038635) (lf 954842291477512208) (lf 129205167038635) (lf 129205167038635)) (node (lf 128107668906181) (lf 1080958476622889004) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040960235) (lf 1153014972222357512) (lf 16040960235) (lf 16040960235))) (node (node (lf 1417355) (lf 900809546275553310) (lf 8781713156148537688168) (lf 1417355)) (node (lf 11879686313) (lf 9371783742546483036184) (lf 11879686313) (lf 11879686313)) (node (lf 101553901283135817486237712) (lf 8265042170506912530496) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507192074417) (lf 1153011674492731412) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1237015) (lf 1008913531397734458) (lf 1237015) (lf 1237015)) (node (lf 991287) (lf 8264979101420431556638) (lf 991287) (lf 991287)) (node (lf 5973385241) (lf 1080980466855444564) (lf 5973385241) (lf 5973385241)) (node (lf 17181917428) (lf 2097212) (lf 17181917428) (lf 17181917428))) (node (node (lf 125905692598437) (lf 7379382255796850196496) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292319) (lf 900812292504485928) (lf 12819292319) (lf 12819292319)) (node (lf 1892547) (lf 1098994318964588586) (lf 1892547) (lf 1892547)) (node (lf 3211569) (lf 8707745998485074772004) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597689991) (lf 734173610343907344) (lf 1044932977064640562) (lf 9597689991)) (node (lf 130304007577771) (lf 6198817661073102192664) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893197963) (lf 8265042165009354391606) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 8560226073697495678984) (lf 16175177957) (lf 16175177957))) (node (node (lf 113809185431687) (lf 864783498371137576) (lf 113809185431687) (lf 113809185431687)) (node (lf 8855301943827363070096) (lf 1080947480969445400) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1080987069898621072) (lf 8855392024062220468288) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 9445818464106941382832) (lf 11006345252) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 13745439023113) (lf 1008913531800387648) (lf 13745439023113) (lf 13745439023113)) (node (lf 1531963) (lf 1008893184392658974) (lf 1531963) (lf 1531963)) (node (lf 1007699) (lf 14966669354) (lf 1007699) (lf 1007699)) (node (lf 9445881521099733975230) (lf 134155988795496) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12282290311) (lf 8855148803294062952464) (lf 12282290311) (lf 12282290311)) (node (lf 140750441922736) (lf 9372026945722454507560) (lf 140750441922736) (lf 140750441922736)) (node (lf 15906709733) (lf 17181597756) (lf 15906709733) (lf 15906709733)) (node (lf 3457353) (lf 792724797909237798) (lf 3457353) (lf 3457353)))) (node (node (node (lf 79791760605869319544422404) (lf 878288798956634136) (lf 1071971067906097212) (lf 79791760605869319544422404)) (node (lf 16040583345) (lf 756688305382555672) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644899552838074382) (lf 1008906380142968886) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 140203907735759) (lf 127552879132686) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 44533509398537) (lf 107213927055404) (lf 44533509398537) (lf 44533509398537)) (node (lf 4094058517) (lf 1143997876692516888) (lf 4094058517) (lf 4094058517)) (node (lf 1098997070630109380) (lf 927851482454802504) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2023543) (lf 97867943788586) (lf 2023543) (lf 2023543))) (node (node (lf 1269907) (lf 116559171977292) (lf 1269907) (lf 1269907)) (node (lf 1126002723126591642) (lf 7084324435803647606824) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6510321749) (lf 2097363) (lf 6510321749) (lf 6510321749)) (node (lf 3293443) (lf 6567806592340562624548) (lf 3293443) (lf 3293443))) (node (node (lf 3288670245) (lf 774698305845559312) (lf 3288670245) (lf 3288670245)) (node (lf 1026937276696404162) (lf 8264979109117012951084) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577798375) (lf 96766150443016) (lf 16577798375) (lf 16577798375)) (node (lf 3473749) (lf 1153018273038991402) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 801737494722134064) (lf 1204359)) (node (lf 1044931881915957412) (lf 7600923328666862616592) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 57729796874249) (lf 1080958476085723180) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108474212521) (lf 6494001586253917896712) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454317793767399556) (lf 107212585238552) (lf 1153035866970128452) (lf 7379454317793767399556)) (node (lf 26941055115281) (lf 7379517368183718068248) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412305) (lf 8855392020763685584954) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 1153049057485979662) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 8855211861385427648542) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 1144046255204073548) (lf 1728663) (lf 1728663)) (node (lf 2056427) (lf 104465550524466) (lf 2056427) (lf 2056427))) (node (node (lf 999903581552427150) (lf 1144037463741677664) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12953575607) (lf 7379562412976084877352) (lf 12953575607) (lf 12953575607)) (node (lf 140752589668568) (lf 1044957720237375526) (lf 140752589668568) (lf 140752589668568)) (node (lf 3309861) (lf 1153019372147982372) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 8707800048277673082928) (lf 10000343173)) (node (lf 1417261) (lf 1143993478645645328) (lf 1417261) (lf 1417261)) (node (lf 128107132035209) (lf 7600896327959819272246) (lf 128107132035209) (lf 128107132035209)) (node (lf 16846282987) (lf 1153018270757289992) (lf 16846282987) (lf 16846282987))) (node (node (lf 94567664795780) (lf 954870333990141982) (lf 94567664795780) (lf 94567664795780)) (node (lf 12953460905) (lf 7822284261949826400280) (lf 12953460905) (lf 12953460905)) (node (lf 132506252353743) (lf 927847081589702720) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419347177) (lf 9002812830075578630164) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 3691241495) (lf 107214866939962) (lf 3691241495) (lf 3691241495)) (node (lf 8120623145) (lf 7379562407478526738462) (lf 8120623145) (lf 8120623145)) (node (lf 8120901705) (lf 9372026976508780085344) (lf 8120901705) (lf 8120901705)) (node (lf 2089087) (lf 129755123646526) (lf 2089087) (lf 2089087))) (node (node (lf 1026913085091496068) (lf 8855121781696298680336) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 9371810785588751548574) (lf 1080956277062467624) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925283) (lf 1044957720908464176) (lf 1925283) (lf 1925283)) (node (lf 3350935) (lf 8781587017975575740452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134610055) (lf 864780748316999696) (lf 8707718984583891894322) (lf 10134610055)) (node (lf 130304007577765) (lf 7084261376612771282968) (lf 130304007577765) (lf 130304007577765)) (node (lf 100344827939109294114947140) (lf 954863182198439990) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1080994218402152620) (lf 8781695088973470040072) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 10671480971) (lf 107213658980392) (lf 10671480971) (lf 10671480971)) (node (lf 133603213631667) (lf 8855364980474223640600) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 1008911877701107776) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 127554355527716) (lf 16443662515) (lf 16443662515))) (node (node (lf 84122774184073) (lf 107215269593152) (lf 84122774184073) (lf 84122774184073)) (node (lf 67624193466427) (lf 8265069173412979130398) (lf 67624193466427) (lf 67624193466427)) (node (lf 1007643) (lf 1728572) (lf 1007643) (lf 1007643)) (node (lf 17249067249) (lf 17181802604) (lf 17249067249) (lf 17249067249))) (node (node (lf 8486322021408760414342) (lf 7084306408210998558736) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1614019) (lf 7379517379178834346028) (lf 1614019) (lf 1614019)) (node (lf 16443613413) (lf 1071972722542493758) (lf 16443613413) (lf 16443613413)) (node (lf 3457357) (lf 1044926379994873894) (lf 3457357) (lf 3457357)))) (node (node (node (lf 92919001325703) (lf 878296495538143256) (lf 1071984262045827132) (lf 92919001325703)) (node (lf 16040419495) (lf 8855193843688383250456) (lf 16040419495) (lf 16040419495)) (node (lf 131405666967695) (lf 1144014369366933558) (lf 131405666967695) (lf 131405666967695)) (node (lf 17114718443) (lf 6272631653468280750094) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605750792) (lf 954870334929666092) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 7852154901) (lf 7379454321087469649950) (lf 7852154901) (lf 7852154901)) (node (lf 729159) (lf 8855446071655795523656) (lf 729159) (lf 729159)) (node (lf 8523800631) (lf 127554758180906) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671579275) (lf 131954482479180) (lf 10671579275) (lf 10671579275)) (node (lf 4362575917) (lf 9371720700947792756776) (lf 4362575917) (lf 4362575917)) (node (lf 778319) (lf 1004396186398179364) (lf 778319) (lf 778319)) (node (lf 3293449) (lf 7674611236765148987428) (lf 3293449) (lf 3293449))) (node (node (lf 7046766629) (lf 774698308798349328) (lf 7046766629) (lf 7046766629)) (node (lf 1026937276495052932) (lf 864785691555921964) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 114358336749576) (lf 16040911015) (lf 16040911015)) (node (lf 3359067) (lf 936842186350624810) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1335435) (lf 3342701) (lf 1044931877553012784) (lf 1335435)) (node (lf 1044931881915941000) (lf 864770301345923088) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 99135754527527676485861384) (lf 8265069181109560524844) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 8707610875103090622472) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1400971) (lf 774708756708950046) (lf 8707908152260916215888) (lf 1400971)) (node (lf 62125695672337) (lf 8264961083723387158552) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535388905489) (lf 1008908579166224442) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577312605488242360368) (lf 9932603412) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10268876947) (lf 864793393975787578) (lf 10268876947) (lf 10268876947)) (node (lf 855784546461073558) (lf 7084369466302363254814) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023623) (lf 9371900865823608832078) (lf 2023623) (lf 2023623)) (node (lf 17114816699) (lf 17181327410) (lf 17114816699) (lf 17114816699))) (node (node (lf 352291) (lf 139648916504696) (lf 352291) (lf 352291)) (node (lf 17114341567) (lf 8265006128515753967656) (lf 17114341567) (lf 17114341567)) (node (lf 106994141370981130044981282) (lf 950357389318963242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227943) (lf 1062939679261163556) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1351813) (lf 3408255) (lf 8781695110963702595632) (lf 1351813)) (node (lf 33538124898341) (lf 8265096187314162008080) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262138234951729288) (lf 7379562420672666271798) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9224444023324234301610) (lf 1062924286098374664) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 17043571204103) (lf 89620801847326) (lf 17043571204103) (lf 17043571204103)) (node (lf 16174817457) (lf 9371810764144247308312) (lf 16174817457) (lf 16174817457)) (node (lf 123709085524113) (lf 105561169952832) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419347121) (lf 1098959680723976212) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12282175639) (lf 900827140743299136) (lf 12282175639) (lf 12282175639)) (node (lf 991297) (lf 8265006123018195828766) (lf 991297) (lf 991297)) (node (lf 14564368585) (lf 116007604027400) (lf 14564368585) (lf 14564368585)) (node (lf 14093884494345342271550) (lf 130855037943876) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10847144904496058220550) (lf 6346391609265000529936) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4362592305) (lf 8265069178910537269288) (lf 4362592305) (lf 4362592305)) (node (lf 8929278100447367282850) (lf 140752455073840) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3547567) (lf 9003056033251550101540) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13356032135) (lf 1008895936393117712) (lf 1098982770468175932) (lf 13356032135)) (node (lf 11879669927) (lf 7822131139562495524888) (lf 11879669927) (lf 11879669927)) (node (lf 12249124504285802504260) (lf 1144014369366573110) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 69826438324303) (lf 90169483231246) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 113810124955783) (lf 837764099630121004) (lf 113810124955783) (lf 113810124955783)) (node (lf 1089971177395601554) (lf 8855392002071987912728) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 102762974726248130400632900) (lf 1144019866925072448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 96768163708966) (lf 2007157) (lf 2007157))) (node (node (lf 972861642219094152) (lf 954873085252239432) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 94905178124558541550665754) (lf 8855446048566051340318) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1826971) (lf 14161674320) (lf 1826971) (lf 1826971)) (node (lf 141304358904001) (lf 6494001601647080685604) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 22542605918217) (lf 8264898028930557345808) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 8264961094718503436332) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547813) (lf 140753059438696) (lf 16443547813) (lf 16443547813)) (node (lf 3440975) (lf 1153035864956862502) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92919001325701) (lf 878304192119652376) (lf 140753461166140) (lf 92919001325701)) (node (lf 12819161231) (lf 6862963498122637312024) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297806) (lf 8265006138411358617658) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911055) (lf 8707601871202370748430) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940559) (lf 1080971124496269356) (lf 14026940559) (lf 14026940559)) (node (lf 303125) (lf 8264898036627138740254) (lf 303125) (lf 303125)) (node (lf 778263) (lf 1144024264971583560) (lf 778263) (lf 778263)) (node (lf 17114783927) (lf 17181261866) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269909) (lf 1008919579315667022) (lf 1269909) (lf 1269909)) (node (lf 69823350956091) (lf 7822239234749645635624) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827023) (lf 122606552842276) (lf 1827023) (lf 1827023)) (node (lf 3457297) (lf 1153014974101405732) (lf 3457297) (lf 3457297))) (node (node (lf 57727649128457) (lf 819734302119346192) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302181895) (lf 8855301941074556616748) (lf 5302181895) (lf 5302181895)) (node (lf 1908841) (lf 17180983304) (lf 1908841) (lf 1908841)) (node (lf 3408225) (lf 8707718980185845383210) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 8707800044979138199594) (lf 77978150488493595035746308)) (node (lf 97318121824393) (lf 7084387473004291375120) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893165191) (lf 7822320301741961707564) (lf 13893165191) (lf 13893165191)) (node (lf 108807456308923179341512744) (lf 7010501413119470108680) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261177481) (lf 900827138058944536) (lf 1153035866567475262) (lf 110512261177481)) (node (lf 1071961176731369638) (lf 7822194189957278826520) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 53331750412365) (lf 900822188109135930) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946257) (lf 792711603769704462) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027202705) (lf 837769597188259894) (lf 14027202705) (lf 14027202705)) (node (lf 7852236821) (lf 6862963501421172195358) (lf 7852236821) (lf 7852236821)) (node (lf 1777875) (lf 1080980466318344268) (lf 1777875) (lf 1777875)) (node (lf 2056315) (lf 114361021104176) (lf 2056315) (lf 2056315))) (node (node (lf 10551960982613777399822) (lf 1080980469741125716) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 69823216705591) (lf 7084387486198430908456) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600517712) (lf 1044957720103157796) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359007) (lf 8707655926492527198244) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 7674701315354766327856) (lf 1409359877)) (node (lf 12550774955) (lf 900799098364952592) (lf 12550774955) (lf 12550774955)) (node (lf 119311039013061) (lf 9371900847131911159852) (lf 119311039013061) (lf 119311039013061)) (node (lf 7315742795) (lf 7674611221371986198536) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624500363) (lf 878304192522305566) (lf 9003083079038570184784) (lf 13624500363)) (node (lf 11215908654132547092496) (lf 8264979098121896673304) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 53331750363153) (lf 900825483691229248) (lf 53331750363153) (lf 53331750363153)) (node (lf 132507192107185) (lf 738671706776043540) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117108257235077) (lf 954865386523361338) (lf 117108257235077) (lf 117108257235077)) (node (lf 532535) (lf 819742001653530654) (lf 532535) (lf 532535)) (node (lf 6510288981) (lf 8855446078252865290324) (lf 6510288981) (lf 6510288981)) (node (lf 16846332141) (lf 15838576700) (lf 16846332141) (lf 16846332141))) (node (node (lf 1351717) (lf 6715299469142098378768) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 7600959370658021179432) (lf 12819325087) (lf 12819325087)) (node (lf 1876131) (lf 1044951123436044330) (lf 1876131) (lf 1876131)) (node (lf 3244331) (lf 1153025969217847332) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1006706695) (lf 107215269134371) (lf 1153052358302613552) (lf 1006706695)) (node (lf 59927477755949) (lf 1008885489422041104) (lf 59927477755949) (lf 59927477755949)) (node (lf 7181279307) (lf 8855301946572114755638) (lf 7181279307) (lf 7181279307)) (node (lf 16175177963) (lf 8560172030501967134728) (lf 16175177963) (lf 16175177963))) (node (node (lf 113809185431691) (lf 878301994170105896) (lf 113809185431691) (lf 113809185431691)) (node (lf 132504104607913) (lf 927825091357147160) (lf 132504104607913) (lf 132504104607913)) (node (lf 1080978823360086160) (lf 927847084408291392) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445818464107210014928) (lf 93469494558756) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282159239) (lf 954868685058244672) (lf 12282159239) (lf 12282159239)) (node (lf 8120705065) (lf 8855337962174994251806) (lf 8120705065) (lf 8120705065)) (node (lf 761931) (lf 950352989795991572) (lf 761931) (lf 761931)) (node (lf 141304358887615) (lf 17181573200) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15503532199) (lf 711647911062257680) (lf 15503532199) (lf 15503532199)) (node (lf 140750441922736) (lf 1008898683561574440) (lf 140750441922736) (lf 140750441922736)) (node (lf 7315693637) (lf 122609505796156) (lf 7315693637) (lf 7315693637)) (node (lf 3375433) (lf 1153055656032239652) (lf 3375433) (lf 3375433)))) (node (node (node (lf 40134926016521) (lf 79172890812432) (lf 140750642249788) (lf 40134926016521)) (node (lf 11879637135) (lf 6346436649659320827928) (lf 11879637135) (lf 11879637135)) (node (lf 100948774286038799349235726) (lf 954863184614424630) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 140203907735783) (lf 9529950222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 26939175854089) (lf 900814494413422636) (lf 26939175854089) (lf 26939175854089)) (node (lf 417813) (lf 9371954879332323426328) (lf 417813) (lf 417813)) (node (lf 134704738771141) (lf 109959216463944) (lf 134704738771141) (lf 134704738771141)) (node (lf 16443662549) (lf 129753513033766) (lf 16443662549) (lf 16443662549))) (node (node (lf 3959644179) (lf 109959216431171) (lf 3959644179) (lf 3959644179)) (node (lf 1126004372998078634) (lf 1144001175227400222) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1663131) (lf 15973736558) (lf 1663131) (lf 1663131)) (node (lf 1157564758318907584) (lf 8781397866791225835556) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 2751782921) (lf 6862963493724590800912) (lf 2751782921) (lf 2751782921)) (node (lf 97926681115943859833552900) (lf 837764093791649836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047274535) (lf 90169080578056) (lf 7047274535) (lf 7047274535)) (node (lf 3375445) (lf 7674638261661448142890) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1153049059365027882) (lf 1335429)) (node (lf 128104447385737) (lf 9371783738148436525072) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874309) (lf 9371846803936382615596) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108608430249) (lf 8781388844198808289288) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7379454313395251101828) (lf 1008913529116033048) (lf 1153051259730493502) (lf 7379454313395251101828)) (node (lf 1071961176328683662) (lf 9371720692151699734552) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 62127843434569) (lf 102262635069498) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856716849) (lf 1153025967741452302) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 927848737836482614) (lf 12013723795) (lf 12013723795)) (node (lf 4228309031) (lf 7600833264370896437278) (lf 4228309031) (lf 4228309031)) (node (lf 1777815) (lf 123153356161100) (lf 1777815) (lf 1777815)) (node (lf 8255266875) (lf 134152230699056) (lf 8255266875) (lf 8255266875))) (node (node (lf 999886538786652302) (lf 1080987068958376032) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953575611) (lf 8264979106917989695528) (lf 12953575611) (lf 12953575611)) (node (lf 141302345441489) (lf 140752454975524) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522847) (lf 7674647265562168016932) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 7674728336952530599984) (lf 4630683653)) (node (lf 12550758539) (lf 1008885487811264528) (lf 12550758539) (lf 12550758539)) (node (lf 119310502109321) (lf 9372026947921477763116) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846266603) (lf 792708305234821128) (lf 16846266603) (lf 16846266603))) (node (node (lf 1187973) (lf 900827138461597726) (lf 1153051262549065832) (lf 1187973)) (node (lf 12953460909) (lf 7379562404179991855128) (lf 12953460909) (lf 12953460909)) (node (lf 123709085573321) (lf 8855337980866691924032) (lf 123709085573321) (lf 123709085573321)) (node (lf 141303419363537) (lf 1153014973027663892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 2080579607) (lf 1080966176089964602) (lf 2080579607) (lf 2080579607)) (node (lf 4362526761) (lf 8855274911780210950174) (lf 4362526761) (lf 4362526761)) (node (lf 6510288969) (lf 9372026969911710318676) (lf 6510288969) (lf 6510288969)) (node (lf 17181917420) (lf 107764890763326) (lf 17181917420) (lf 17181917420))) (node (node (lf 774711505958748292) (lf 684626313297985552) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 17114325175) (lf 9371846801737359360040) (lf 17114325175) (lf 17114325175)) (node (lf 1892515) (lf 140752455024682) (lf 1892515) (lf 1892515)) (node (lf 3244337) (lf 1153029267752779812) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 878288798419763216) (lf 1062947375842558002) (lf 10134560903)) (node (lf 11611234469) (lf 6346391613663047041048) (lf 11611234469) (lf 11611234469)) (node (lf 1053955576127045770) (lf 8855337975369133785142) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507057823917) (lf 8707800026287440527368) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10671497359) (lf 878307491728326696) (lf 10671497359) (lf 10671497359)) (node (lf 1466419) (lf 83570937397272) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 954868682172563520) (lf 696403) (lf 696403)) (node (lf 9445818463007429755056) (lf 104464611000356) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1677910025) (lf 1080969474624847936) (lf 1677910025) (lf 1677910025)) (node (lf 34638710399027) (lf 1080950779504328734) (lf 34638710399027) (lf 34638710399027)) (node (lf 679963) (lf 14161412144) (lf 679963) (lf 679963)) (node (lf 9445881521099197104318) (lf 17181769832) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 15503646887) (lf 711647914015047696) (lf 15503646887) (lf 15503646887)) (node (lf 17181450416) (lf 1144006672785539112) (lf 17181450416) (lf 17181450416)) (node (lf 16443580645) (lf 17181696060) (lf 16443580645) (lf 16443580645)) (node (lf 3375437) (lf 8560081975002093977638) (lf 3375437) (lf 3375437)))) (node (node (node (lf 84122371432583) (lf 756694357796782104) (lf 1098992666072973372) (lf 84122371432583)) (node (lf 16040468623) (lf 7600815246673852039192) (lf 16040468623) (lf 16040468623)) (node (lf 114912858300615) (lf 9371954895824997842998) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114734831) (lf 129751902421006) (lf 17114734831) (lf 17114734831))) (node (node (lf 1225023080250851336) (lf 927836092177694764) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7852236851) (lf 6346436652957855711262) (lf 7852236851) (lf 7852236851)) (node (lf 972894631594852500) (lf 8265096218100487585864) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8523817079) (lf 11408998442) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269899) (lf 116561319460940) (lf 1269899) (lf 1269899)) (node (lf 4362575931) (lf 7822194198753371848744) (lf 4362575931) (lf 4362575931)) (node (lf 6510321741) (lf 2097375) (lf 6510321741) (lf 6510321741)) (node (lf 3350935) (lf 765702100633337892) (lf 3350935) (lf 3350935))) (node (node (lf 26940786647049) (lf 7600833256674315042832) (lf 26940786647049) (lf 26940786647049)) (node (lf 954873085387358340) (lf 837764096744439852) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15638257863) (lf 9127297032) (lf 15638257863) (lf 15638257863)) (node (lf 3359063) (lf 801734196187250730) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 8707664940288851722288) (lf 1335431)) (node (lf 8560081976655523119240) (lf 7822284257551779889168) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527527676485877828) (lf 94566053675052) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 132506789159081) (lf 747672308961034248) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 2885804043) (lf 1144003925751349272) (lf 8707908145663846449220) (lf 2885804043)) (node (lf 62125695672361) (lf 819738700165857304) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843434513) (lf 954865383637680186) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 90169885884436) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5704425491) (lf 1080971125167358006) (lf 5704425491) (lf 5704425491)) (node (lf 135802505322675) (lf 774706005379743774) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 139646433427532) (lf 1827015) (lf 1827015)) (node (lf 2056379) (lf 114361155321906) (lf 2056379) (lf 2056379))) (node (node (lf 8191210140077751713934) (lf 131952335061104) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115691372703) (lf 864783492532666408) (lf 106115691372703) (lf 106115691372703)) (node (lf 140752589668560) (lf 140752454991910) (lf 140752589668560) (lf 140752589668560)) (node (lf 3326245) (lf 855774093315112996) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3416479) (lf 8781587024572645507120) (lf 11074084997)) (node (lf 26941055131685) (lf 8265069165716397735952) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262142083443769540) (lf 8855274924974350483510) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040943819) (lf 882780298319200264) (lf 16040943819) (lf 16040943819))) (node (node (lf 1171471) (lf 1008913529518686238) (lf 1171471) (lf 1171471)) (node (lf 11879653521) (lf 8265006119719660945432) (lf 11879653521) (lf 11879653521)) (node (lf 123709085573265) (lf 954868679756578880) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057856721) (lf 1153019371074240532) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268893331) (lf 1144016570873266234) (lf 10268893331) (lf 10268893331)) (node (lf 8120623129) (lf 864777994974527518) (lf 8120623129) (lf 8120623129)) (node (lf 5973286937) (lf 1144037459111116896) (lf 5973286937) (lf 5973286937)) (node (lf 14093884496544902529118) (lf 17181425726) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1026915284114751620) (lf 684626316250775568) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 92367030419496) (lf 1581121) (lf 1581121)) (node (lf 1990851) (lf 1062965522348212272) (lf 1990851) (lf 1990851)) (node (lf 3375425) (lf 1153035864822644772) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208351879) (lf 878307490117713936) (lf 9002947954557074407474) (lf 11208351879)) (node (lf 15906250925) (lf 7379409281792660979736) (lf 15906250925) (lf 15906250925)) (node (lf 12249052440094493458500) (lf 1008906378532192310) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1957999) (lf 1153049057083326472) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955787) (lf 819749701120606252) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945163411) (lf 927825094175735832) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728659) (lf 9371954901322555981888) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 129753378816036) (lf 16577880243) (lf 16577880243))) (node (node (lf 84122707067016) (lf 1144019869408149568) (lf 84122707067016) (lf 84122707067016)) (node (lf 33539064487979) (lf 8265096195010743402526) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608356753915930) (lf 1826876) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17249067233) (lf 17181818990) (lf 17249067233) (lf 17249067233))) (node (node (lf 1384489) (lf 7379454313390888255504) (lf 1384489) (lf 1384489)) (node (lf 1630403) (lf 819749695282135084) (lf 1630403) (lf 1630403)) (node (lf 15906676933) (lf 1099000917376532542) (lf 15906676933) (lf 15906676933)) (node (lf 3539277) (lf 8560145025396877279270) (lf 3539277) (lf 3539277)))) (node (node (node (lf 110511187370119) (lf 819744752580083736) (lf 140753058463804) (lf 110511187370119)) (node (lf 12819193999) (lf 756688308335345688) (lf 12819193999) (lf 12819193999)) (node (lf 131405532717199) (lf 7379562422871689527354) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 738668408241160206) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225023082331250696) (lf 1008900885470511148) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 499749) (lf 756691603917439006) (lf 499749) (lf 499749)) (node (lf 974937) (lf 1008916275747618888) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 129753781469226) (lf 17114783987) (lf 17114783987))) (node (node (lf 12550660251) (lf 13087211596) (lf 12550660251) (lf 12550660251)) (node (lf 1564735) (lf 6863008542915004121128) (lf 1564735) (lf 1564735)) (node (lf 1040479) (lf 950356289404665892) (lf 1040479) (lf 1040479)) (node (lf 3326217) (lf 8560054952304818077732) (lf 3326217) (lf 3326217))) (node (node (lf 57727112224777) (lf 9371720687753653223440) (lf 57727112224777) (lf 57727112224777)) (node (lf 1630279) (lf 7600923344060025405484) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 127552476479496) (lf 16577781927) (lf 16577781927)) (node (lf 3391835) (lf 1044928579018129450) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1597579) (lf 3162479) (lf 1062946276330930224) (lf 1597579)) (node (lf 1400875) (lf 9371810759746200797200) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 927836089292013612) (lf 114912455614661) (lf 114912455614661)) (node (lf 1049465172316979368) (lf 8781397851398063046664) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1663115) (lf 878296495940796446) (lf 8781695128555888640080) (lf 1663115)) (node (lf 35737416572945) (lf 8855256894083166552088) (lf 35737416572945) (lf 35737416572945)) (node (lf 62128917192781) (lf 9371954898024021098554) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 129752305074196) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 117108257235091) (lf 878307492936286266) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161190) (lf 7379517371482252951582) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1630359) (lf 8855446074954330406990) (lf 1630359) (lf 1630359)) (node (lf 16846315707) (lf 12751192124) (lf 16846315707) (lf 16846315707))) (node (node (lf 1351843) (lf 139651063988344) (lf 1351843) (lf 1351843)) (node (lf 140200686117023) (lf 8855301938875533361192) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892581) (lf 116009885728810) (lf 1892581) (lf 1892581)) (node (lf 3309863) (lf 1098968476816998436) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1613957) (lf 3441023) (lf 1153049059767681072) (lf 1613957)) (node (lf 59926403964965) (lf 8855391997673941401616) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560262142083443769480) (lf 864791189114060854) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1941613) (lf 1071931485487333384) (lf 1941613) (lf 1941613))) (node (node (lf 43431850270727) (lf 86869472206878) (lf 43431850270727) (lf 43431850270727)) (node (lf 16174686353) (lf 900803493458673688) (lf 16174686353) (lf 16174686353)) (node (lf 132505178546321) (lf 1144019866924712000) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507057660081) (lf 140747420958740) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671546515) (lf 105564055633984) (lf 10671546515) (lf 10671546515)) (node (lf 335897) (lf 8855301933377975222302) (lf 335897) (lf 335897)) (node (lf 14564368537) (lf 122604673794056) (lf 14564368537) (lf 14564368537)) (node (lf 115457101795695841518534718) (lf 17181474884) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120682653817520134) (lf 6715326490739862650896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575921) (lf 927833890268758056) (lf 4362575921) (lf 4362575921)) (node (lf 7315726437) (lf 950363986925699122) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 1153049058962374692) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7305658333200028598407) (lf 1008913528579162128) (lf 140750239547452) (lf 7305658333200028598407)) (node (lf 12819243179) (lf 8264852997332330070040) (lf 12819243179) (lf 12819243179)) (node (lf 1695823) (lf 927841586850152502) (lf 1695823) (lf 1695823)) (node (lf 13503521126143666995278) (lf 91268994875406) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13892706439) (lf 837764093187670060) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376418857106) (lf 954846691940007960) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 102762089264516544363790356) (lf 927851479636213832) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306159701) (lf 11140562982) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 118757524684936) (lf 1008916280780783688) (lf 118757524684936) (lf 118757524684936)) (node (lf 94905178124557991190806554) (lf 1008893186003435550) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1728715) (lf 14966980688) (lf 1728715) (lf 1728715)) (node (lf 17248952545) (lf 747687702123823140) (lf 17248952545) (lf 17248952545))) (node (node (lf 57727112241189) (lf 8855193839290336739344) (lf 57727112241189) (lf 57727112241189)) (node (lf 55531042086981) (lf 819749698234925100) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 140753462091886) (lf 15369543845) (lf 15369543845)) (node (lf 3457359) (lf 8707908129171172032550) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110511187370117) (lf 864774695634100248) (lf 140753863868476) (lf 110511187370117)) (node (lf 16040583335) (lf 7084324427007554584600) (lf 16040583335) (lf 16040583335)) (node (lf 8781650092566125265038) (lf 8855301948771138011194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718415) (lf 1153011674090078222) (lf 17114718415) (lf 17114718415))) (node (node (lf 114908697059465) (lf 94568939716652) (lf 114908697059465) (lf 114908697059465)) (node (lf 958501) (lf 8855193846986918133790) (lf 958501) (lf 958501)) (node (lf 974919) (lf 1008919572671742028) (lf 974919) (lf 974919)) (node (lf 16577781943) (lf 97868346441776) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261716) (lf 113262784872526) (lf 1261716) (lf 1261716)) (node (lf 35738356211743) (lf 8264961092519480180776) (lf 35738356211743) (lf 35738356211743)) (node (lf 2089183) (lf 950363985986175012) (lf 2089183) (lf 2089183)) (node (lf 3522833) (lf 6567833613938326896676) (lf 3522833) (lf 3522833))) (node (node (lf 7046766601) (lf 7822239221555506102288) (lf 7046766601) (lf 7046766601)) (node (lf 13893181639) (lf 864785694508711980) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 6125057697579801018376) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440993) (lf 7674728333653995716650) (lf 3440993) (lf 3440993)))))))
set_option maxRecDepth 524288 in
private def p30081 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5ac2c081390a8644248d7817ea42b19d437b5189822a2dcc298919916de133c2b690cb0dca4622909c143013200925b4cb73065a2da2908c3f90fdf20ec3f785048def1bdc37d85bca41f15548cb520d89a20494278c53f09e116462bd84bb0a821642905c56d0dca460a3ddc7bd0f75482642087df904a1f7a903c5730de21c341c38739234a1622902c4c10b2d480e3b18594a1a716041d590d2a4031d5c2ca51ff8af647ba8fec30102a547ee1c683c4a3f305ac1cb45858a5e12942c251958e2e0e841b4836b05aa46528e1c4d1238547de25391f580ca37d28f9c09b004947c6054918ea3df05141d690c8a3db0e541e451eb8e261cb28f4c4b908fd479e27f841aa3cb01940a951e387ba3ce28dcc5810722434a401c7b70f7220ec4028787100646e40c25191a32204bc40381850f1f1ef43c751e19e560bfc76651df860a3e528eec7ff0f0b20bc3c251db8e2e1cb28ecc7b70f7220ec4028787100606142a58588a2ef45dc41c51738b020e9c8b951d78afe0e7c86451ada35a1e1a8eac71b0e3216f28d3c78d234e0f028e9c0d108f5474626884f0a39f04d48c351cd877e3c0a8e5c1452191472626884eca38f1c4439651c5900a200a8d9c57f0e2246ca8e1c12509e1470631686a122dd46fe08682d8a37b04bc8c340958afe0ecc33787508127024c0048094a3771c442bf83b30e9946e627c8588a36f19d433d85bca36b0ebc3a651b38cde1d2a8d8c7110e99199e16890488cc3198433385bca35f057c04c804d231d45f62bb917ca35b20ec3fd43978b020e5c0a28190a2fb16243fd883b0f0e20e48be40c9828603228d5c1750186063a8d4c803234f20143dc51a58ff6468e41d8838a34315dc37a83810e71467e08a817ea33b05dc2c090d306d204fc0a282dca3371fec8655199824a05fa8cbc5770dea0e2c39c5195846216f28c9c3a3028a434a8c8c5330b11463e091811d004946362bd8594a3170ffc21f51818a5a133c2b69180a31343dc27051878af20dec0b28184a30304648c05185883a1fa63f487c9906e1f223f5c82f0fd5460e2678527230313848bfd0f721951e0e3f488370f0545f60c285030e7145ee2f5874aa2f320143c6483190062014418517790761eda8bac13d0dfa0c828b9c13921a544ae2bd912a835700c40d551718a7a13ba2fcc5f90bee148a02ec1a10bf20172088c5b10b6a044416f516f8b9a195236bc633013a094411941bb861e17a40dd40a5814a15aa170c1a50dae0c6c17081d4903b069440e516d8c5645a28b5c0550a4545a604b8224a2cf0c6c29141bb8332076c0dd51658f461e428b1c1a50daa0b723e1c7f90f8545863cc8790a2bf092c119515b8d0a456a404c68510114576201802485c3005417050b98c5642e28adc6250c85456629e8522a207173430d405d80ba07520bdc043220505e60bd8179004942ee3d3876b22510aae3d582aa902f067c85d48098c4a179440441b5833e06d2404c6430b3a205c4198808836b174c0da51578bb245560cf81b487eb0f541fa51538c860aa440c88350f5945462ee81b1833e06c240ec10d22651dbe3b7881c8f3320cc3cc41af833e08d40d7514f833e01142ef81b4a29b067c0d7c03d035d1e760cf85dd007a06d23b4c7990ed2205c321476b8ed61e72111c6290445452e31786310ad5452636c8730a28f0aa43d5c79910661eaa0e9c5bd004a074c2de80250dfe051c19241b7833e177436a81b7001a0b728a2c79b0f4b20d43d2514382e20da28a0c5dd227b067c89e513f833e06da89ec03d036d44ee15c82bd16d944e61ea80450bbe0fc21f9c3d5008a177c1f95137833606ea89ac19f0ba606c23d1c8330f4520a629e84f08f8320a43e051338daa0b7a898c19f035d44be0cf80450bbe06ca896c63b014e08ca405c76b10161672895c53b0b2544a60ce804b0379449e3bc912590761e1a891c5eb21b544865b18a490182348a88fc6d50dd544760d2816d02e20b7a88dc49b0bfe427288cc0490bce06f288bcb730c06303288accb106762b12889c21b0426174c30c5111814e15aa3e6c8250f99443e2bd8541097a164a064c0c92211188e36086218c46167c310510d8af6134429d8522a21707940ec8e0aa21305ac0c750eb8afa43aa883c36d220b1c8438f85bc888305d4012443b8882142c21d510387aa13ac2ed83f4a203067c2ef81b68e8b1d143b346358c6e18d42b550ff889615ac31a8480a1fb15140ae50fb82da05bc01250f98a8a057a87bc7fd21eb20dc3f450f3888a115a878c44d09011f862bf85230e8215aa3b8c7710fc113f628184fd0e7143be38b90ed844e0daa875c3ff08fd43a61ff857b095e11ea873c71d0e9d439638b8730a1c715fc37e871d0ea609ec1b550e18af20594386818706cf1ce43c688051085058637f85bc82af0584287815686cb0d9c2b48364a1bf1794315865e82e704fc0b98196a1bb06b430a8214a1b7173c30c50d98b52167c86bc0b10ca9435632586530b79434e0bb8190a1a3022421e50cf86fe4312866c68b0d0e41ca865c5730a4e15b42c450c982d60642863d0c706760cac62450c795760c9c55050c5826a0612861c56f0942115a860c573095614cc2c650bf8ade15cc25085330b09026e04d809f0ad542f62da85a1217701040db50b9833a0d4411150b7821a0b7285ac1990355) (ReplayFast.packedGroup 6 0x1a643b88826a527032405780fd01524424948c13f00494a3e299858ca51b143c884528b8bb60fc2944c70d070a0d9a943c44508cd4a162a98466a507171485a528182e205fa93fc5870ffa43d48f4527d8b0e43dc270459d800e167293dc5d107e149e60e1828ca4ef070c192524da49a1c1293ac5ff083949ce0e1821a8c7318e4119524d89fe105a91cd1250ff6163291ac7110e951986330874aa40f111423251e98dca13828ecc04307e1460e32d8464a2d317441f6515f806a00e4277515b828e44660298522a217050401251018ae64762401c573100543fe2a2924ca1c7059491c50e18a5248d24f9c56d230520ee2989206906f15f487f4835807a4402419c3a121c520be1c490e0905b0a4c4f948258afa47a20d5c5cb035520862df915a903f068c8af4819833645a240ac1e32215088e0f59118833b067411141878af2061a0dcc19b037116362b9858c837b066c0de41c183360702112c19d044908860ce822087c70f4c1f143e587a60f921f3c3d307cd138e26784e288cf15d423344e1899e138226ec4cf09b9139626784e48b1715cc2c547398aee1ce20c5c5790315060e2bc8182831315e40c4473b8aee1cea39bc5770e6d1cfe2bb873e88db15d4236446b8aea11aa232c57508c911a62ba84688f7f20d43df4793906a1e4a406c83510311f5641287d48efb20943be4505905e14123fcc82f10591fce41b87f28fa320dc3e845579076155a3dac7b510411fde3da88148f8b1ed43e247758ff21dd23fac833103d1676406859c8aaf1fd42ab47f38fee155a282c7f30a091fc63f88504a4e31bbc5b4c70d02ca2da20dfc19b037d16162b98584a4df04d40c2c5790309161e2b98586a4db006c16f523f82d604e40c8473d8aee1cf2867c579219d1bee2bf86faa407151491f51bf834a46fa8b8c4d122e148062bf92008bef15ec90142e18bee0b828b6c19d22d903262c080c8a2131604884511f8bba447a899c1a52265439e2bf90e6a1e315f487843ed87aa0fb236dc4d50db5044e26b81128367067c0d941d5834207522cbc57b0b2d164e2bd859289e7134427944ef89a213ba227c3d9089d0fbe1ea83ee87e30f541f8447b8afa11ea2ccc57b0b31102e1eb840a8467068c119447d8afa11f223cc57d08f111fe2be847e890315f424047538afe1d4a3a5c57f0e951d3e2bf874e85bf069416f42dd834a0b7216cc1a505b10b6e0d282daa16f069485b41958b020652864c5812191063e2c0818e832316040c8474d8afe1d323a8c57f0ea1299e1d18a668daf068c36b512d834644b20b9c58102e549ae05780a924d300948c7813702b148d624e9234a4cf15ec260875f0b2d499601c808aa4c705ac0a283ad032f16040cb51ef8b0247ba930c4010a45497e0678177074e064e2c08192a39715fc1d891caa4bb073c2fd525b8066022a8bdc5ab0c3513b626886e909d91bee37d917a8cc31ba43738660a4b305fc094812124a9495e32386f6a4ab02a401252538afa0ffc29151ab8b0246aa928c2a30d391f261fc90f308321f243e8524f8fd2105a869c13921a516262b98588a49b12fc04281590a3e10fa925c579025e0612924c7b70781491e38a87130b7949162b487308f9720bc3e552418c9a4902921c657050d490632385bca47f04e40428158a3671d548d94c13890a304a5b5c71107662daa2cac57b0ebe165241cc83b0aee20e439c523d8e1a15dc1c386f50e7145f68be920589f213dc1b34e0f8af648123c3c83b0f0e383a8dac6fd0afe195c1d787529c1f1c442bf8e0f17a61bf48da523b8afe19b43a5851d01a647a291cc5310e1a0e248be51d38b020ffc25991d2a46f18fc39752358c0a019c1ee841ca4671f643e344df899e137a918c5810a861652605c6010c0a302a917c3f9083548ae3ec8778a3cf03045fb519187ba105a3b6c49f17e9001e00387f90ed9431638b90c4a31315e48c844f189a213c2862c3a916d53cde2bc838b2189387e0ff8e109c1f15e4862837716d52dd609e8bd28f7b18847a7477f8f7a1dfa5b9ce551c1e077c70f47d990761f624f9c2a1053e27ca5b7c75f0b212dae2bf8b6a96db181429a806707f2124420d4b6b8eaa19bc3a74823904a208a276c3e909d90eee79b83bb1e592da61c483678aee0d9a577c399245d299e2c0814502ee065a402c7610f1b0af41e3431f863e2dac5b68b6923f22bbc5b7857b24061d8c2a18a67025e1e349178b7507123cda3c6cb6d16d247e457781650af22dcc1bb8399030a2dd43c686ef0e1a20144218738863f2db45b48b6f071a05c40bf803b0af6480c3b187170a0e0f2c2cb809b020e02d218ec31d0a420c7a5b8d1e70e092dbe5b68b6923f22bbc8c48b6b02ca2dc42b98b7324562dbc533812f245e2dd437783890e1a0d9e1b38184a45f1bf48d84b6fa4562db45b491f915de46245b5816516e22dcc29883c90eb22dd41c4870d22fa15b45b7922d824a48a2915cb6d072a2da28c4cb7323120d0c533518982e205fc8c48b70a45304f429f815aa36315fc3ac91b0a44f17fc34e51938b02464a912c0cb02112db65b9833d16d945de8bb83c0a447021487c52218af61d94902521fa1ea20aa90ec07b00de009290dc76105960f3a061c58102d6063c06480c301fe463c0ac482989a220a23d8c8370f61486626783dd09b9485e01980b4a35f)) (q (ReplayFast.packedGroup 6 0x46129b8cadf0a6634a29b7d3690e5e1ccc38991df8bba1baa83fc57108b64a542705059847a090c7f64fc79f8e41648ef9052a0b30bbc1798fa09f8f3f1c82c907ea6db4d5c9ae536b8ca202d29adc6f5107320e42c35357a6ae0bbc9ad53698bb2096489f53678dde1bc4502535d9e564d7478d53658e2e0da29b1c3dd09bd4d8637786f1154531be37786f118dd4d7e36a90b6a6bb0bac76c535b860a3b2a9abd3571e254d6625a8596a6af0bcc76653558a9615241b3505985d641629a9c22706d908b611685bca6a300ec095534f8a8246323d6c7a50f594d36255858aa697022409e90f8a6930fac0949170a68f195c364483990721fea9a2d0e314f94d0e8d69326a683002c04644558a52115299fc0e118354cf637e932aa6770d0c616533985ce0d7299bc39510094cd65ee832d18514cce86593319e6e1fea997c05124b5439e16e801b001a02d21c9cbff0eb21c4439785d50afe05c41c990e706d646c431681a30a261bdc996c3d90ad50f1e16383c6a65719bc3a85329857a0e3c1e353278ada161a992d1ad21954c8e612833717b54c861ee9060a63f432c98bc38525e305943fd912524dd4b8619f831ea3cf05941c4870d22f9471e0e182149803183c30a85bc97ff1d648e34bfd8baa1baa5fcc6ef18512fde15a831e97eb0304978846897e708c41b54be38182060a5e9c2b5078d2c260b292e094ff0e541e347c58f8a1e5a339c6790ce616f2472c5d707e1030e3a5874d0cae0ddc8f3846a80fb29fc061812500f905d60ba80d7031d238e2ff85350dde15dc22283f90cb611943ee87df25da21042a6873680fb29fc03e80c30a8613bc8e885db231a13442bd8723013600fc05a910f07e1030e53f807d0a8646345fc807d0ebe2ff403e8bff14fe150c9008c010dde14ac5fa85710186045437284e121ea20ac38283410bfe0cb418f8bf317a6022498b40c380fa2ffc53f854324023004377852b0b262fd447188e525022f8c3728bf7161204e4061931f22112fde38685770ae2133c03e816507121ce441e90f50fe6137422283dd17ee12bc5f95289826a4a2298fc15900664b6298cc0c125454bf62b890f3252a137290fc4dd243e1c1295fc7dd107e4afa976c7cb0a0a106c0969318a3cf1f8c3c7818696eb4bf40c146c1a38a162203eca7f0d8214fc09284ef23a22ffc2ed91e7063e2dd49768a7f0d82049429f815d00fa0fc25bad1e7063e1b0453f812516ea2ffa98ec71d0ea54c6e28e843ea63301840af5317827a057a98ac3ff08f12dd60448a7f065a2dd487e5313a38a162a988c08502ad495e32692568aaf11142ab530f807e0fba986c52102b54c2e0608186a6130fe4903524f8ada149c24c83dd249d4a860668024a52f4a5c2704bfb81aa036c01246c18d822fcc5fd8bf90ada149c5fa849907ba161c95087fca60f0e943a94b7180ce18145b848258ce22092982c1c500bd4c0e8d68586a357020c0ab50ff827246ac064918e93d311ac073869c8db70b5436d47878c2e12fc164843b043a010c3b6c5df07e91b063b68bfb17f215b42938a7f0d8201fc04289e917fe1e1c08a86e509c243d43fe90fe8f0f2ffc4f48a7f25022fd405a84a101324be45f1856d0a4e2c240b290e30b0e30043fd87550f0d4c0609b815aa5f304e488452e5818203ba87fcbf50942161a360cbf90ada149c97c86170d8204549728a7f25f2185c5fc86c117ea151421f8bff07fe2fdc24392ea8d8329fc2a2815921fe04e458486c113d14bfe3ef8800a5cb120c97252fd8a02119a97dc487240d4be618f91e786822ffa360cbf50942149c2b685870ff61f648f387fd0fa2449453f854525f212c45fb84450182119c280818302ca2f8c38b90f308b60f6c31f843d0d821cba97cc4a10a4e15b42c387fb0fb2479c3fe8a7f0a8a10e41ed92a1a58a2ffa8f3c3ff23ce4a823b6cbfd14fe15145fd8bf90ada149c3b689e909562ffc2c392eb0ff644949408be302b629fc09e813917a62c2497bc38525eb05949375269827649a2979c65b08d611a428092f18aa6060a977c3ff09911db65fe8a7f0a8a02143b68bff25d60564976c13d065a2f4a975c527022a49fa061c13901854ba63168654a5cf1c443aa92b4a5cb161c3fe90f509c21b945ff52e38fbe210439e518587ba15c48c284dea5c30e2492552df807e0fc296ec46524121cda96dc0dd22114b6604c80b4a5af20f487a84e0a5ab15042c952d3828a0eb40c852d18a6e1b7427983db0e061072967c1cb0dfe17ea966c03901194b2e33f86fd24694b1e0b88717258d4a260b29288a5931f7c3c552c78e5e1cb42b585d50c621952952c53325494b1687a86e509b94b0e2a98456a5830eb493b52bf88ca4af62a88736a577155439c52b9845e0daa907c09b01693cde89291a3241e3cda95bc7570e224ad637e83af0e994ace29d8598a56316f4331c44b0cc611e2406c80d10214abe3778736a55b19fc23e47e98fd21372955c033016a004c04652a98e1a4a9e377873888ef18d423b844ea54b046493f52a187ee0ffc95052a387f2119a950d28717ed4a7e2ff8b70a217051c885529d81a611f294dc0d3021143de87b84dca53346942c45297a1ea1ff42c4445587ba137c22a92958faa1fb293fc56d24fd493e26f90f50ffa161a53fcbff068629fa413c57107ba493c26f477188ca) (ReplayFast.packedGroup 6 0x4c2e1c4930aa83714fca0d54a18e2215fca4fc3d909a605ac2b5549d87aa0f5c042854508714c862429320a93738547188f8503ba3f3aa4cc20d2269525e09e8522a6874d0c0c2424d849a19528c4c72f06d252541b64db392820f744a4481f813a207a6d0c0c71b37113423d4d7d83860e841924d798a8648026a6d1a5247927ae2be857b13d6353460e84911811353624a84a7180927ae2be857b13e227bc24689ea9a8715242aa9188812f35446a18d4d012e359a6bacd791afa36841218d749afb08e46be4d799b6635e411e8d9aa92b0e3c36b4dcb8afa15ec08284c89b73002400980b49b17372c6c58243049236e26c5cd79048e362aa49c03f2923175c1fa548f9b1e373c1218dbc8ccb19ac33285bca91b070c191548b9b0a369411e8dc6a91315f42bd84c8a90f06940d1836ca90b18f42de42239aa2355c1218d4a8337066c111532f82064cbaa41c1a3046616cc0124d7d846e35f26e5cdcb1b6609146be54818ade479aa3fc27706d951f68b081b8a8f7234c468921ca8f305949255273810649caa35c5d3041e00dc0d94209841251aaa3bc5a90ca951d62ae855b21d951ce2f894718d6a440aa37c5ad03a20092a27c72d289e1cc2a36c0c11a85320e6418b429b270e246194d719ae235e40ed8d929ae307840f68d70a8d717c46dac05103a936562b690e2806b00d40474d879b6a361c6b881f11b29361e0f281d91b0d36d66bc8db503be364a944c6f5251151a62db8024a8cf0e0c1c0837d163551962b691e6a8c70e245d14b2b87160e1c595545180925142641c3851905518602481be8f5b15f42c087aca8bf03f49d947ad813203e43d6545d8d1a516e2f28606a8b3012ca285457890e20e2a2ac3831725514e2f5857d0afe18b43508680a8a317a40de40978c56025aa27c6510ecd513602585e70379512e2c5858d0a8e13d423353278a4e4c9a981c56f260551265ce8b99090e2e5aa23c6070fee1e823d6c04d01c5025e04b87ad054d45968b28224a88b150c8c6544385f20bf47cf5441a88207d40f98e42a8833e8c0ff8e06a87f00a485a543d885644e23d6c7ad044950ee1cd93aaa873030424a9239030d50de1fc848d08cd50d615d83c499d733ac672848d1a01337e24f8cdea86712242478ce299bf124c2528cde99d7121c24c8cea82ab013c0aa9410a5cb122c97254318a5e12342c3542f8a5e1632404c5bf101146b627a85010b0e46b40c2542d8926196ca15873709ee13fc2c392ff08c950ae42088430fbe471423284f50b0d4b8e32d91830dea4b8a093c53f00f6049c0ac5429824a14fc27791d10bb602bc05483f1010a49a40ac54278a5e129441c54258072174421883f0a84718042ff8ba8a8433d4478686931e95507ea0e8ae5065631b2a0ec32d06862a72a0dc12509dd50664118800a82f0b2c1e55415801e007405a5413846a02d2a01c5d70bb61cca70ace1503e207940fe8dfe9c2b500c0fb81df1c29500ea018e02a22f37dc77281dd1da9302e18f8c0b222e30b2a08c0350121503e07d810708f550363509102a8171c443975409932617fc4af5407a80e50244b0849f12b55026252849912e9501e4c7895f091e25f293ec52724f950163bf8806a687149c9a14fc18eb20f227c4c2d117dd3dee7bd8fc104763e22a01c1eb1eb9405e10591309eff500c7bf9017046e3e427bfc23b047e3dfaa01cff11fc609147b64eb585fe0bf475a54018bb206c29ffc53b23194ff62f68700a7071cd49b09382a7f714c42c453f987360f2a330c6610e5d4fde2a38586812b143404a53f58a1e0e6c86453f38ade161a9f8c56f27df127c2c340dd81ba035c01253ed81ce39ca9f5c273042d4fa60d0819f042d4f9e020804509dd4f9609a86f10a620e2c9aa9331a66216229f1c60d0cd61b329f0c55108c94f7e0ca85670a3e120290ad0d50e5d484e9dc9215219205ac0c9812924254f76113825aa7b7113401253d98c62113a9ebc53d087d4f5601d803f09dd198638892570cc14f4e2e68216a4b343ec92c4441a77206540c9814308814da637b875087f70fec2ce40c5818a032c0125215a1924ee40b5850f0286064c2778099007e00923a7c03d26d11d363a692150e9d4f4641a8216a79f14cc2c453cd810e04229e5c7f70f2d4f263868838a78f143c28f843ca64b4c9493753c58b8a42d48b081bca78716c4375538f810e4e3a9cad3c3272a0bc41768ecca7873a6c78983031d951b4e3ac86d2a6df00f49b753c18ada4a5a92ac0af24a94efe3e283e2a77b08dc80a53bb827e46e29dcc13f21914ede03593b58eea204a9d9c47509914ec62228468a75f194439753ad8cb61cf2948c1432521460e24d844507f2460a9d5c0cf03254ea625b8596a74f195c3a552118aea48429d2c541097a16629d1c5ff1e9d4e860708192a73f0f7479f539d8b6219529cdc16d089e15aa9ccc16d02fd4e5e0b5817ea72b3a741758e96a727039c7385391846609ec38d8752a71f185c25f843aa71b02c489f538b846e09141218ff8a03f08f411f901e8293042c0a453898b561baa9c3c0412363177489f4bfd8016006c09546d397fe1c448d8872f0da62ff29bec53126f94e16328825aa7071bd455053818a9216229bfc73d234a161a9bec52b0a722b6a9bdc57109c14de62f785ed0a454dde3408288a6eb15b427053738936))) (q (q (ReplayFast.packedGroup 6 0x15bc29890cb0ffa43d437284dd06820f7457f934b168d32169168aef027a478c6428d351a4e326c37783890a561b940b2870d0e7220f487a937b05f20b9c3d94c858ade325408a815702b615149878c85020a133264ac5310b121ff487a8c9523ce47a46974c95a3d232528f1c1710e2e4a041c691fb02460dac04e824b286a02d2642c56f190a479c67d91e31a5d321664a8c8523c712648f14c6598ca0cb45924c6598ca0cb46354c658ade14c42c487fb0ffa449487a8c652a82231caa1554187260cb46394c658a624f94aa081712502466408a91e918c9551e1ca9434aa8b100ca834ae395c60d0c530554399464bdc6395541a1c64f9461b553f9a861ce2a9ec56f279d2b8e5719532aa7742dc8b185a30b621954398553386860cb454f4ae395de54cc5715539893254de1c493c8aa670e340b887172a660daaa9ac2c523f540460389010aa670274940803b23f6092c15d80b495c70d0c5718aeb155215bc87155318dca4862a97c12524d2457c0ac5467825e2da2976c5ff25d94e461bf837b18752ccea339391166554b64168299063d54ae22280c103064b24233552985420a6c18f5523a24a468ca91535382e21c5c9a9510d8dfe10148865527824204a4012552582e20e8487755238706548695385552495547e89291a3030e155495354e7a43e0cb42ff8c46a43f14d42b883dd0dca487a9bbc44507f2539a9a8d35102fd3fa67c3901f1fd143b61d4871d1d05415637886ef18953a0e0b890ec9cfb3a2c73e823d1d053fe62d781a30b6a4dda7f8cff11ffa41541ab905a9fe3547c7fc834f1fe1547e1ac8351209d547611985a1227d546e1eb84d30a454e6e00d84d727355466320869aa7d3169c2d7861927d1545e2b78584aa2b15fc26887110135440e88185cd28ed52de13482650ea549a6a0d853f2516470a821c50f24d1404606582b7038a042402f840709853fae06581cd296d3dee7bd8feb048a08dc8084feba08608fc7f555138a0e14540ad530d8a1a4c32a88c13b00bd4c1606584032609543e7bf8545010a02bc93585a70b5e0fd430d93c6aa1b0f743029098aa1706940d08322aa13144c26a82df064552de201805e9eff02147bf94b6a7230dec9c85507887e10e4a82c5d107e9540e29f94eeaa030134019808e930704944c18985231d27c642f89f1016643eaa7fc1710742539251bc4a3093e122451b54fd8b2a131c2c947e9899e15c43f944178fd2105a8c2c49b0bfe4612a7dc6ef29f3196c39e94f7a4124ec2093d41b2386049c94554f5827a020c0af48a3875e1bf409e9276914322844518024a9e704ec03b8158a9e308bc11380b4a9df506c8e186e925bd53b68c691bb8a1a46ea9e1c5a1278553ae24c8a570906127c2438a6114b6034ca74c67121d5539e377870d0cb64b72a72d28100765382a71c541095e164aa70c71721de0dac11780b4a79b12fc9e654df896e164c285850f08f6159c0c754dd8ae24d8aa6dc14302160092a37c5af0342068c2da8681050d29ae30085ff14d54e461bc837d165102860509390a6e714a49b951858a524612413c529104d0936319824ca8870684a374b2b87022caa675ccdf19d550ce2499432a4fb15b493e540d8602510a75ac2e51d69407e11b901ea6e34df49b8532f840e4cba80bc5eb281906ae01b9016833306640d551b9827246e2a6cc53b09dd535e2a185f689db14f427654d38e1a0df495354b58cb64f8439d47b386ba1ecc3d89179107a52d2a67d1a7030d4f6e23f847d080e4f6aa1dc585094a2004411869ea2b313448ac4465891a0fe423244778ad6028c23b542d888a50daa03c70d285947361dc91cca75705ac9d54f6782d650ea47ec76327fd231e1ce8fc0812f533c04b921b29764e34a6b88c707aa0f5c2d685a50a7a3d9a463d21b012e1d64a6980b129aa53042d9801f046652eca0388fc812f169400880b129aa44fca6085b3003e08cc90d94bb271a03942d68105020e03f41e783c529ae025c2598619043a0e5446340978eb20edc1ea83d90b66134c1eb85ad0b4a1a04261853d22e210f48e4817d0c361c8c2b581d71b16025aa6bc0110b6e008c2d2812b0dd652b439854d58ec6165c08383cea9a70f641eb940f08f211ec14183c491fb16b42d986811de63d147918f43048223f2a68c92d132a4a2448954c1857653329c6c3d50b6e1694a0d921b271a1c5ca5d94c0a71b0f54a0d85b70b4a1bac9c654cf85760f3aa66c38f07893dfe2d685a50c3e385430d48c7803216b40ea85a5002244fc2db802305be16cc00f8233102a0c7c46388cb05a23dfa9c6d4cd002216949c654cd8b6e008ca65c2df26d9532629d91c8a98f0f641eb84b701a611ea7f0c3d507ae16b42d28541097a3d9e21b8439010e186a47ec8f1120a196c47e4b739fc22dcc0f581f71ecd53162be94a4a987127c42d54c18dd61cc284fd09d20661a2484f527f8a6249faa5fc6ef279152f610581b2a97716cc2d290d6a97322542ff88869fc339547f081dd1f75526e4c99409865a244a70dd409131d385625f949c902b3854a4d88151eca07bc70d54b787aa0f5c2a2843ca96b0594a59c38929631ce4a57c503030952b62b4817e858f0b1c1e754ab8e2e1cba9ded3bd1f1952a62a283d507ae185c86854a78afe134c1eb94978dfa525aa52c3d909a6528e0b887170ad5) (ReplayFast.packedGroup 6 0x1d8c2a083ed05862b7456182b513b50b0e3b1859705861afc397856902fe00ec5fe80b485970b2c88782c515ba2b0c53a86210ec60fb4a86469f88ba17dc3b1854107da0ad415d80930d3e1fc464c8bab1bf91fc651f8a2515b6277a34fc3ed0b2e14e49ac86bf0e5e1c4438b869f0dde0d2c3f84a29a58a1f6a4edca750c4254323f8c12f14521fc45b48dfd00ca2e223f8c4cf0af2275c4ed89d3088a0fe40b2870d0fd21fc2514c12f16d22e3234fc59709061a7c9ac8baf179a2b6c5148c9980c637f25e6c12f1932290c68e90e319e52ebe4f18baf15cf01946fe4adb87ba01a47254ac180d2395a4d9c0931bf91a7e3108bcd19f6543469743eda8060fb222ec763079d0f1e2d085a90c350d7e320869e843f557c10f42cf8e2e05c41c6957126a1087ea0e83b703020f1c1a18adb08ba26cc4638ae7043e5334553421f843e4a2454e421f87121c349538841104620fc3e581650af220f43f487b10dde128c1ca882f016e087c0e18a730c020a8c870869f2052409c56084510852409210fc31d050a0b3c10f835eab2b10d4310529b89664a6a631c6e5065a318aac9c0410cc1564608682dea5431bfc37c90d489e713cc41492a125bd532e2db94caab1f169c2da8654ab1b35d404d558b8e2a08ca488c32d1221507647e941cab13037c02f55878a76474494594d8ab0b0abc90755838856457c1f8558182fa15aaa0ed41d18d6557e15a955eaaff100c8ac539d8b464e72abec2431f8555ee3198232aaf301c40e4821288bb551ca0e41d3834a0b4c0e9445988b2151c22e4ec1a0be3b041818fa6aaef00f489f86e90bbe13caabac21d042617c486d527b885249eaab9c5df102d55c60868368aadf05c438e836aaadb0ad41e253ed9bfa4fb4788556b85860f3aab4c2af18d5559e0e28216aacb03042335563809a022aab0c5dd04a606c2aafc343068229ca0a0c31d064a050416f555d839a0c92aadc24b0eb9550e24d9542aab3176c5f1c03f07e90c5e0978be2862b0c5c18a8522aaab14242b555438946288aa9cd13327294a862ea85d709e5495e15783c4a2e30af41e750e382ca54e2677c52b0a6a33ba54dc75d06d92806201843e8da7121c9f943c7865a0f1a330c5d9227d0f1e369894f078e0d0c50092570cc129fe3b095548cc321e443b856f022a2a4490d89a70942438c551866124fe2a6a500d337129d1d7604e80b4818f031c95043c78da6253c1a18a9d0eba29fc553838d2ab21d84500871722e20f1c374872f09a204a453991550ca22a240d48d8f283d29fe1c487612a862a241618a7eaab35564553838d282d55661c487610162550c54455578cd617eaaa4c5dd22a9505e3b09416a83f026c9b546d3aa921b4ca0f5555871e505aaa9cffb1fda090c7be5551880e1202a0fc30b283d19863b0866117fd553e113828aaa931b4c4a78343266e2a72aa1c373072a417a3aec75d15cd55063779466a53b12e4338929caa730fe4a95550f844e0a1a9b0c67108fd4cf606f80248da70cb43694a95843a1d3c36748058ade1622369c5310ade253c3698a950686294452b8aef09322994377880505964a04529870d10721d845b8c37707952016298856f14ae12642c387ff0f961fe45778a650dde26845b88a530e1a20125b8c761071a28041e386dd16e2293254ac94f0da60d0c99b8a94a407070c1434a95952a53ac54d85310ade4cf45ff8a0115464d84901533d90f24cf2a75c5310ade5522369c6d3068629443b094eb2692486c5778a650dde14c42b789a12a1e1284529870d10720ddc1e38341149953ae5778a650ade45c452994eb0e1a1bbc2988805900a20e2a75c4a129d62682369d21b0da5543e0b8838d29c11b4e99b86d2a9d312c4a745171871a05c43b08a010e2e1cbc1b4864d05aa1baa369c56f0da620a48b883d506864cf643b876124ae2a448718aa30cc31c4433046d38a6215bc1a189a710ee21e43b09257152205948718aa30da619b41bb94391531495e3b093288c9319242de480586ee2012901c56f152254e454a51d787124aa2635c39507891d761cc875d2679313e1bb878c8cdb19b4388874b15c7495c3974a018ec2476a4a7cae32a8228044a78cd312a2313c08a812521fe3334a878a1a989f15bc91f8c4f2a960e8caa14c4f89321284657920314352806196813923ae46e48fc923f06ee31ac48a8917186e31cc2b785310dde1c3441c84990942313c500954da1fe480aaa1d54d18fd550657195432a8133162438cc4aa9b14c41bb83b1297e336aaa4c6e521ed536e0b590c903260264a6d5543a3f254ca571cae319a6550caa5954f2a921b74aa68ae319a6550caa5954f0dca5526298856f195e04f487b95491999553eaa18ae32a9604f4aa881252a9d55465718ccd0dca550c5718cd32a9604f4298856f0b121ff487a937b022a553a977c43d25de10eaaa7c545068205740448b9eaa9b4834666554b865a311aaa4c53f2a5d030e06080c2aa872b8caa0c3431571543e250927ea673034c14650f789320f7487b8586a22311f424083ff099931962bf871d22220daa5d5c9df00ca2eaa571cc6515c54b5e9bd82f9267134d61c486ef0e1a1b9496b87389a4f126441c4c9ba9e649aa64ac0a90a8a488c042851f0276410ca83950f0342067c0838212990b12645124c6598ca48b46428b5d16b2)) (q (ReplayFast.packedGroup 6 0xe2c1c487db15262a943e895251a5d28a62b8852b07ba28a485041d3868608bc559848b01821bbc4428c95155e2dbc9a484ed157253e41c5838915262a940b8871703a5325629d822f01ca1034a7e422f868608bca718aae845f0d0c1178ab522b6325455c422f868622147258aaf269213b41178aa502e21c5c0e9882f865a2a4a117c53b09a21bbc4408885065a20bc9388a93016e04b487492530df208ba725c3430a7613448ad8ab9110222142bd840d0a6a17fc1ae8aa502e21c5c725856b025211342259527080e0cb4549910b0a46443437c85bd0dd253242eb873086bb1bbc0b283890e1a4a9c41e883f0f621fe438282fb05d20d728adcb6f0ebe12d455792b3093a2ad41ee83ed21291dc619e8770a2af0a6ca8c51278ae254c264cc1c3042d3256377876c9713126c8c84771843e17ac1a189ab221e499c5578ab90bfe126c3b88ab3192a12dc64c8ab48ee3443c55792671572126c2ff844507f22e2455e87110eae480491b850d274e1dc25c4d10f155e0fe4222849b0bfe196c5c487708faf128c3eb8ceea247128c06094f8a227096c871c63f08b5409689c902507e11f3626e87ed21ea1f34415924c98cb1c7463290e186d618ee31d844ea14f122c8794c9987ba3262852c48b08cd428624e8445263141be377882ea0af15041ff84af087108be225910d0b79074ea4383a1232a0da41b585a9045e074a81cc3d722b9409e3af93aea04b175c12d47d781e61dfc3eb42318e2e0dac87782310ca9074e16a81d2a02318fc22c4ff98ef203ca7dec09b089d392e29d93d52b0d2e369238b8c9a6b18b486b4d2f99de01f2695c6fd075e1d4a68ec6fd075e4caa68cc0ad221533ee0608de499e719c43654cef8946190422d4c9fa24e03ca64ccf3922d23d023a5c6fd0e95325625b912a98df08dc7d046198b9a1862635c4450fd10336066802498c702a4057910a8197032c0e282b70dae0a22626c6e923a12f3637486530e612f2689291a32a412ebe374864d0e612b8e388875515c646ca5d5c32d18892e3e3888755275d033688581c900e20334203805e971b1cbc39686e721a917ae10f85ea971319045bfc0b100f92b6e3ef87ec95872b0c63e8383193d2b0e1bd838919ad29ae885957e8bd70cf41a18ab6843f087ca6b85ea944b16b42db87012a3527c60d08ff8930716942d6861892bf0f64226918e9223556c15792d9051d1a7e0b78563027a542ca8d915b231d17ae10f85eb12be244408e869f02e2476c38b916323111a7e10f8911024a17ac46383cf056a1a7a488c5eb1222087a4afc5eb23d91a7e08a869e92230f3c0ab817f2a2600cc081855d0ad2483c12b872e8c2b169c2d7861a8bd7244430a82b50bd524462f5821f13e20454535875923c60ad434fc34117922f0c5c7852b0ae234d22f5c5eb18d618561a0832d16fd17ae635821f13e2048c08e83b70ec2253c0be85eb00c2022403a86150e2e1a7c1b681a52a7642dc05694688d3f048c08e8115034602740128983230a257a30ac3b70ec2253c10f8a6b13e217ac0448083099a01d43ac8c6b078a048c08e91bf29a2318c488801d015a026404e86152a86415c171906e8c2b133439493870c2a082413f93db146e427c2ff832d1899185610a9123051117ae1e2838f18d6087c4f8812314d61d842f5854521f2145428d851f0276526ca838c950d3e4bbc30a860f12220074923809a9223048c08e89108bd71d6410f83c518d627c48df8a6b158631bc1bb8123023a0edc3b0894f27d22b6c26694d10bd62894056809926da564c89f85d3043609fc38193db171128960129043038a057c2859511016e037c51b86e51a5653ec68c45eb899a4fa4091811d022a17ac0568099013a2e34ac9913f0ba6086c13f93db14492e36677821d042617f42f887050c3220ac2e690f51ef64dec61045eb899a4fa40129043038a057c10991130436142c3a785eb2a22037c5124adba71a02a4012904320212b0e1e2817b071e1c8c091811d15b643e428a851b02764f1ca4d809b0c2a2b0c0124adb8eb21d849f49575270e177405686eb29a216ac01281c52225289651b90a7214a1a2481c49f1843e29ac3b094ad02ae05fca8980330aba05b44f886dd0e622894907825718d6318a4f8c21f02fe15740ab80332a2652b44f881032b092b0e2dc86ea93e3087c0bf816f02da159c0ab8033295a4a041db8761129e27c456182d915b61cc48ab94cb171a1514a798911922200925c6d4230c423ad47de4a2582ae02c4ac78a2495b71d6410f83c525021d841db894f295a05fc4f8816f02da159c2ae81570066544caa4872915b6483ca68825b034609dc13c90fb00a601dc24084cd284618845c4ca37213d2b6e0ab834128f52b0e0ab8033261a04f40ad950b0a16151451284cd28461884a80808f08f6014451b8323226642824f8c55d02ae00cca8991ab011201d4907823513e2169c2d781a1033e186410a49f1899a05bc0b6802513e216942d68e1b094618647a04a6ba83614fc092919929de48b41ea934929e6244487d4a25a71a02a490e47bd8f7a04740e189db864a0c7437c82de8f7b04f4986927685870494a0d8157011200e4934421fa83a087c16183430ec617dc2a086830fe229ac3de47f1856a11723b6c5ff243d1a7e2158429043a0b2e022876c8587117434f82cb0bee) (q (ReplayFast.packedGroup 6 0x50e419e921f28d2508c1648343157a2ac454a8aaf271e4b1430b84bf0e965564a498ab5016202bc36586e500fa0fd42ef827b1ef52a562b786ef067a22044428531059253ac24c8ab52a6e2a9438b80b1015e2ebc92c913f2af220ba3a5c087059202bc058861709da44fc10e4699a8721d2c19e86990b06074c535c34315611a66388833d284614c41a18ab10ade127c9f987fd10021f4487a8823236a2abc0438a6b156a1b946be832d01620f6c549807d0c821a642fe843b09662a545594a6b810e2204442857f26920cb454986fd1fd6545487d8a6b02fd46d619e942306862ac424f853127e6200441187110bfe0cb45498b7f093e190434cd1b50d312a56222845a8e9750e490f833d28d2508c1a18ab10e962a54557474b8a621d54388849927e61fec3ec923b15660cb48c48a930cae1d2a982c087278e4c12a34c94f197551560b8948686bf0a5c1af5439867a0d0c1a08a68a85308fc777542383a632e290fc33d0b06499c90f50db890e3d1a6d0c6fb0c33186486d872a819b368406653078dfa4c1a9d6c6ef275907260e4805ea83b0dc414d83c0a8330434a9d53e9894a16329e6cf11077e3cb28b5c13d29ea1434a8585092356020c16480b1294a048c08e80a922d600929d3c7b50f414e461bd9454a6c70efc77f532b87f250bc3fd87d925f54c760e98bb2a6330e84aa746c18d821ee2988c04122614c261c19390824f14fc093469da8321a7255fc1d3157d1b6e37386daa5df078ca2843b987720ef47804a95810e12fc3aa82c90c2e2a5296bd52710514b1616493cca39b473478f52ad80e63fae0a38feaa50f06940d18364a4ef500c1fa5273808255228afc6e722bd498605b92ac904b034c412525387f2121420c524d822a46aa91bc7e30f1e060a90fc1d31975112e2258478a2d755e40e4913f0c26086a02cc05922d5327e64f8186a43b169401251e38f760f02416c82d2a5a54a44ef51c382ca4c2a8d9c2990781469e8d38184a3131214984515fa36e34aa893c1c30dfa0ebc19251238a620e0c377812f2a46350c471c7fb11c60d9a87ec2a50182533a82ac15f02b60c940e6803494d74d24535952691c7152c2c447cd8cfe34aa270c49b0f99115e0b2837b2871087e243928683a7087c0e984570a86164c19e84e1283604948e883d50bb6560c0ac813d02fe53bc0b7934920860cb448544e1867a138422b81d30a86087c4718c7b1af216546688ccd0dde0e2482a8cab0a6a0d762ff835ca0ab443ca718a1722463302471c21f067a13840e984570a86164c2418d790b2a33446669055097a12dc65588e31981415619e84e1043e53fc6c9c32d188530ce0b8837729c92b6e1c58d9289c30cf487e821f09c241548938adb065a539c61e4adb843e115c87e9127067a138482a910f29c6552c8868adb065a31048918377071230cc8aec17129c92b6e1968c4a89c30cf40e984570a86164c10f813d02b6057c08a806109c212f4a7a84c122bd13860e98457027a150c0af806102b6045419e85710a56087c893915d15b646248c286e509c21f9c8d194ff23ae31da8c4c21f022a0cf42b8852b195e4d8c3f391a329fe475c63f515fa2d246148c44adb867a43f410f8adb143d457689381d308ae0cf487e821f29c64d2c8ae918929fe46cc8af834113a946ce1a08b98a3130d045cf516986822e528afc6ef22460e241a08b8695b71b9487e821f067a074c22b85430b26120c56d8cdb0f9a32cc9a5915d86822e8a56dc4bb096a32cc66483dd21422b6c6be515b822a4a02893c1d308ae1d7ca22510d865a27ea87ec4571af2074a3e6c57107ba17fc3e650e9888a42926bec52b0ae2137264ac7111a552eae3bf80f295870e840e182b9051928a637f92609057135437c852288af0cf422b47db874253822f5c24f0eb9115e10f81d30fb6087c0e98457158617ac64a8cca8f6308d490745eb9586087c66b86ef03a6115c2a28d7d0f6217ac072852b14521dc4044811526f643d441587050bfa2eac3b392ef02f6476a5d5c1c30572086a561c21f17551ec610f8bab0f62074c4518a29843e28a23d8c21f03a6115c2a28d7d18fa335c56187b09afb1b7437291c319951ec638692a7107a43d43d8816508ae074c10f8d7d199614ac96b4d7d865a311464ac1250ee228a61a08b9c88af17ac10f8cad093a14d44a6894b03a6115ca818ccb0ae20f7437287cd09ba17fc3f38cd30fb21d54850866d1985115e2f5821f195a127429a81d3192a05c438b9503199615c41ee86e5145213741a08cc3065a1fb45ce857d188a1f5409e8457088615ac2898d7c992b087c66b8cad0a6a074c63e8ac30e1a4a9c41e90f5065a311464a91271995438e37e83a52639325629f812524d2457c64a47cd8a6a1f3264ac13d02b917ae64a85ea9c9704949884d2fa8360f54a144c95867a087c0e987db865a0d0462288a3173917ae19e85ea8f0f0e847414771827a022487e476da1c61cba2f5c21f1432335c10f81d30ee2332c3778787129e1db4656832d0bd6488a3c3cccb0fb632b4042834126221e1c5ce47db8dde487c19683410bfa31145ce82c924e51dc64a6894b285117ae09e8c4483a7087c2f581d30ee108be3ab859883a70cf41a181d3157a4adc41741d386861bbc1178ab3088a030424581d3156a15c45148aaf16de2ae432d94f908d2) (ReplayFast.packedGroup 6 0x6526f9c4d907ba4c3c6f9559b8ebe4d62accc2db272953e61d6923e9fa304949404ebf891253e275bc1dd03de3f42756cebf1d6e3ab41768f949d6f0c0c1758eb69d7f3e8475f82f120a5565e720841320cd561e00f8011016956162ed92dea1671a3434990b2a9f71224a7d5583871e495aabfc19f0342084aa91c4a129be5016a0280f2aa37546ca9142218442451489b5575803e00740099258906314c42ff858510621c1290ec19f243a4552ab8c6d505b5557e0b28135070a062a27dd23f02d64e5c9dc84faaa9f16fc2f384150d22181aaa5c5c303360f8c3df879a8233172c3df8118a8d33b3411b8eee829f14dc280814f0835357e0ab815f0246145428d813b28d135766ae8d5f0ad5527e2c0949ea1ff43fc9cb5543aa764694a69553b8a621632a98c7d9234611a2a97c16b25b2063aa96c0370369548e76481fb1da9548619f83411519064e0b58192aa3707b40fa8f08aa231c443ab872caa030edc19e90c696eb1f648928b74a9bf15bc250858aa44b15d42b78556a4130edc021455382d60e449dd928109f74d4409494da88c713ec23187f288d71bf43a9446988d611a427f92bc8a070344a6f446d892a48943fd95112a01061e0c481870a02140c2a9855508da482439f47518ff61d4208cc11907c954560b2837b030d53f61c194fcaa1b19fc64a520582ca1c34902858ca9fb468c89294fc8ea306240c384f90ea148963ec9125244954062c5858d0a8e5452a79c36f078153b624a94e7a50a1feca7354dd80aa052291cd23928f14c263ab94ec96674c2459953758a4e4dd299ec5272679530e29494dca96703e4a80530b8a8a53ca4f4c49713d1496605792588f9312143e4519da50e46728dac4ab298546b61c481650182125498591ad2369421629784a701825432841c1652346449438694b2a103421484186852101532e09a94caa9cf030424a94e70b1a152c2a384f5030e4b24ab2547fa8fe0da2a8ac4f9246d54462a5858aa46f030491b846897eb030424a94e70b160ddc3fd8753224a1f6432b8bf4a783149c17c82fb2781478e8f18806a9cb3cdca72550d87f246d2a85c37507814d5627c84f726a9541e24a9284a9fb061c0c4855509f953be253942ea9cf12542c592850ff552be33e8480a70344948d1873b0e7a1554a57510187061edc3dc9101234647149c084fca9cb1fec2c548178ba6205a8eed1dd02a553869c395930e61534626b84d505b9533e01b91b0a96b1cf427f94b48f031b744f946f58f021e1489287ff0de953368e291790deb4f3c2a5924a86cf14cc097838b0dea4cc46a1854b06cd532e37a8366a6274c4c421547b8a4e51ea942c7d9224a03040c481870a024a12983c12f031146a625591a8a3d314c48f44c658afe05c438884d10ad60e94983867f18c920be1a1882ea35346a42c652238742488c8ca4bc9a8860a32471cd43025e14c43778bc911c529b61a4834714d9526e2f98700a91b1844a46527587ba49d22f5c03d0bd5523630585bca65b134c996548789561632a3dc6dd26e951a687d856aa7ef4fdc50884ab195d50ee09e948ca84716942db86eaa7ef129c2528a1aa78f135437550d18a8a43428f4c56d23d14cf62b684dca60b0714a88530385320a7c18f52f38c2e10da976c0c125e54b16a0c836881b3036499e52bf8a3a017a911c1cf05192fd69118bf4a573181c1f1929f8f7e20425fac49517e948960609224a52f4bdc24f9302a4fb0a74a8c523b80ca4a7a912cbf524471404235521f87521d325e9c39517a546d63c591250fbe1fec9fb8466a2d7046493e47518a96161a1ccc6fd07321d428b4c44516eb03045ba4feb8e5e1cb432686ea904b0ffc4124fdb8c1610ea7bdc343155d364e32b8c949afb4bfca184b7f9c9a3ec40ee8fda824f0adc91240cd8bfe50ea021c699067a15e40668127008614d45bf8cb9196e150c6bc92670b26133c65f8cbb090612dc3778cb507f2196c97692be999b1b942704043819a0cf4021910f03a6329a5d7c515027647ca093c33d024e3dec5bfc0cd03a5049e34c853f027a049c206952e86bf101429141278d3214fca7a833d0086443c8b440cd867a03347bd80cd024e160c021833d29d6364a066c1270b06010c34c833d06be250449f8cb706822e5ca7a91ab0a160454091811d24fe120c24680cd19690d7e298856f0b06010c24c833d0d32049ca75835f19a21bbca9b8c7b01620d045cd94f522d6141c2848767258d0d7e2c18043024e0cf434c94eb06162ebc1af88a317350d7ea758ccd0bfe14c42b784990b0e2004411835e824f160c021840d2a061a62021c33d28460cf40938feb1ef61a646be8feb00860cf40429469093e0cb40ab811516fd010e04284bf0a8a055c0af851f2a0e010c21c4feb8d32392e09e92229afb392c34c4127867a3fac0938d7c9fd70cf434c808322d1049e19e8ca7024e32ac372856f0a621a640ab8115252d049e34c813d024d3dee1968c3e96ff49fc621435f86be2dfa662c49f198935f61968c3c975f4b9c6214a9582f24ae4012474b893e54da2a6c49b2306196c22283f90fba4b742a685048d3350e434c874b0d060cf41a1888511022af455886ef03a615bc24f85830a6254dc9f98767154a1ff43ff91db250243d43fc86dd02f60454057937b0e0a2ad42fe85ff24b24c14557474b8d32))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3c0e986ef0cb6293cb0088410fbe4ec405b9109028a0ccc53d55ffa67615045ea910f29c6164c900807d2bfe0d2460f55ff80fa120caff9603069230c20c9c26f04da064ab01d6032c0b04bc060838308d20622b01c34906622c5c8f78bdeac031cdc39e870d06ee0e048ae8bd123de2c1aaffc9f5069201f28b0d16103354cee5b7933b15152f568f28bd4a7cf0e6c0c951e58a8217da5eacc0d23ca2c2c8fc832d17a947962c18c0d03a6300a37dc53723c91aae9f391b08c331c4437d918d269e143491a86ab0c3157f658a8b170bfe2c2aafdc1a1033e085220bc52907ba12141fc8416a10b3b940fa8ec48ea3030484295070ea157e62d586ff05be0c82afbd29f1c2d1f261ee87c8aa5f135c268856326a1484e1cd9212a9a305aca97803b02fd199e1bc8666982753441b64c09981212346094c099812121c60155dd8c5a1a9c32a4ec7abba3b1c31f95e2aa97174496f4ec7aa963b1c1208235106a3c82afac03f241d57b611a95ecabe714fc8e4544783d6511aaf8c03302064b62aa5cec704760904aee863f2bc63c04af881d7041608341008def1e4a3b7ca23c5e7082600ac2e3954b03361904a2355f18c7e57740d795e29df708d48984ec7abba3b1caf28efb1ddd57be11a88349df70bec77d55ed8ba644f2af5c2352bd300dc89855e7846a06aaaf2c2352281578e7638ed704823b32af0c57b0afe1d9aaefc4db1e7d576eaed95dd849250a2aedcef7047a3c9a8b7c6b922dd52f601b94bcabb300e447255d58c124ed403655bd8ee61e640cd5469abaa3bae77595bd047251a2aebc40d01193baeaea8eeb1d8e090c77755d58e9e574eae995d51dee08e479355d5848e08ec77746d98db20b7aae9ceeb1e16090478055d1867a345aae7c0c924a957362878b24908b0e0c9c0478fa4d20fba234c78f108a1e2c3ef80c10cb611a227ec83d0f121c3427e918687cb172c1f287c58f8a0662ae5c03301193ce679c94c2a75f1d849d755c9819e498aae3c065092203baae2c1250a7e0572ae1c70d0e7556b6ad69326ab831dfc07a806121f156fe298848d2b7e50dc3ec87df0ff621042c38549254d56fe29886ef0aa2151c41c55a382722c92a02c56d25754b460b59198a57b16048f78a24a2d304e40709108a13701cc92a4465a57a119279cc7e70fb24622639d0b706d131c60468df498b31d8c2cb414fa5a204540a98703029d311e20683dd093a4c3c79c4c37891645a25c0d4050b152c960679108953f04e4884826b247d245e9cb81392212048c08e8bfa873b0e74623833d18e118de31b844e922b0ddc9d5439d873a31cc48a8b2518b22a7c0978917186e49c46384917871e245a1cec39d122f316454f8c71069655b45c049158736245448b84fa98b33164ad48b2498b3426c62c5129a086057a84dd09b0b060edc4a78c70a137074c6384fff8a3a10e2212c523084a057a5bfc1a503420c7240cc5e90c56568a2cdc7990f4644a42cd8818834f069c7b181eb16fd069e0d381f716fd396e72d90b10826426a713cfff0826389aadeceeb1e0208f476455bb876603843a985650ad2120428f8196a9a3534485b86d90ad556e604490f8ab6f2fec13b93b8a5b704ec96d40a5a25a18cc0528232a4a3180492854db8bce18a485d54cf89aa0b7a82ac13d20a9525e0288034a8c3074c66c4297905a01f414b8b9f053a275214bc295052e286a816c9c303a6284a815c33d064e280a814d029205a1a14815510d8afe525a866c16b115622a487d5079a21a28727decfbd0ad541b637289b0851306840d18288975f04dc5d7501f8a8653d27f2cfe5219a41a4342906a9fcb41b483a869120f13e767ce938b203e3f927cecf811f3a08ec7b7529f83e6079c7af5225821a42dc1c682de9487009c2e0841309b60f9494f8608948300a4a309161216928fe3ec91a3240e13fc39b4a3d8dde20c250bc03b29b526c69128a1713620e3c51e42cf859e4a0251ed15d136128b612e83c49417127c2c549ff8eca16423c6c39b0f1927261cd83c48f671c340b283890f6526c652094cf139227fc5059225142e26c429895b71486475c42191c5145a4cdc51f49b1948228f44d8812f2b6e49c452155b7a44a2bbc50b4a3d947a4894a6b8a16a99f27fc91291f9142d4fbe15783ce947f15bc9f78a3e8d830ae40e191c7299e086a237c6c10781102e09e943b269601d416f85ab09aa1b64291856b08de102aadac0b729f556ce26a8522ab630ecc91f55af8a86164aad6d5310ff54aee298929929a544063db91011006468c27b92baab570e8c91f50c9828a4322acec3ad2b3956a61cd923eab4f04ec03b90f8ab4b41ec7d0823f1ff5481690290830ff5489619e8a4093ff27fc1968a40a39b121c9f992250ff50ee61dc91cca90b0e3c11950bba1762062750c4d309aa157c2b0948486033a8474e83011e553a8617c82fb1d415686229841107c53e7e11a8654895b1a1c23084ac85eb0bc417a8ed8869f017478f834f06b23bba7c9c5d117c501761a783571de1016e02e81d500b6148a75ac4312b413a9675a8ea51f263e7c17a8f8c9f270bb41838f929d4b3a9475382ef1d551ea6184830305e241423d0c7a10f52568e0de8005044911ae0a2846b0ad2065aad0c5d10c3d567e2a085989367039403289b2a7430e6c9d0439f873e3f02acec14501c2) (ReplayFast.packedGroup 6 0x5da478c54302724af2459c11523d122364bf888d067a25120bbc58102ee4cb2446c925111a23c48dc88b307262604a6b897d12fe4f94487813d071a1c5ca5281710a320dac5168324924b0d0c4bf48f78af65292478c92513d225ec47b890f15de26041ea88f112fe1bbc8fc9467116527a64bf89e9065a243a4f4c0230b6e0b7c4928aef13021364a11897f0dca47e44f488b30ec651944be49e98e661d3c9ae4915841e54b247dd5db2bc523e61ea941a91ef0f5419588f1a8362232477c5610ab6148a476c37b19451926327864882c31bf43b341418daa55c4899814100460582475c4430cae4442474c11528f5239e4f4922e91c30fe41ee844524a648cc23348058e1a4a9c8d293fa8c33196c7ab44699c0a078c7af410b962a042c7b3807c82172454085925f0c32568cae488e10e1a20142b7849f08d24d6c2988533151923865e8833114f92016541832b17ad186601a86192b462a2230cc32b100904fe249865b2b59042e0858c310c3204fc470803511ce568c41248e7865623a447395a3150523a6ad18a8491cf15bc91e8843238a121c2c548e1a4be568c1958a7c827f04fc30c482586562a2209fcbd5027e04e4064832b10ea21cc92a4619ab92568c53d8f672c01042e085861917c247e499d4619a4be1864ae48bd08c33245401a8619100b57245ee46198e1a4a9c42191c50a6220145eb88eb11da05148fc910917aa01f405b8c112b7e0d24601954d1505042e378803524be2c5430c882502160f6447c949f11c223a447691d30a621c1c1c3856f28ae23c2412c6f111ee23ec47388dd11d614c438683870ade20e4243882511dd2c5648189050217568c0854619ab4600d4378925f0a6a186458a810a8c3323e4a4f88e111da1c1c30c4b1591ee2374475870d0c330e1c2b78d26821703240b5817f24b24d440858b248aef57348c640358aee00d43b18131864e01f201ac0350262186403e8b0fa7ea17da54dc33106662a3230cd2312a0115de01a857700fa0cf45ef4577806a535c5ef834314f5153619689f488d3302c53d4131806a11a42068a9b24ce186458b8b05162a57f429a86f1161a2f4c58c93e10aee11a4a228597149e12dc098854d161d2f4e3ab8be71e9d186630c8bd2983f0cc403e4bd388d2103460b8bd300fa1d8c9ff95b518492f4e5e98a8d06622f7a5e9d267185a2f7c5e984688c3315e493384690b0614d4021876329ae4ea42cb92ab026a1bc419b8a8b150a2a0c2ff854d1e9e18645474bd3a9ae35e42a1807d1862164c60b8bd3096e4b8c60f4a9b806a36842c18a9b160a2f7c955c1d317ad2a6ea6b807d15360ccc58b4a9b8a861654a6b807d1af20ccc618928915362fba6d0c0351b424aac52753e18ec60ccc03e52ab8b062a340e98a82a3cb2c5c19b8b049b4347949558469081a26cc6d087f100f94aae3b18da100f947964fa89a5066e27926d0c33118170d245ef4bd386fe0e0c5f04035806a2f4a5f3c7111b412f4e95b8c3126764adc3b194d723f20e545478b1908d24aac8f28bd30796302c18f8621057601a40498e568c470fe4247865b27c24aba01ac03500fa1d8c8f64035806a188c416c33d1519188e31187632c01188e234840d105a04bc01a858327fe188c5f38c25182e56d61ee930f1e7d4aae234840d03021d7c93395b500ca4aac6fe4be783a649c45f35601867601f2a7bca4f06922c5a54ac0650f9315c43e4482da3de00d458b869f8686293a311c71702e20e849a882d306d100d6a6b807d23de00d4205c33d162d00d62a1859529ae102c234840d181656bca228623063e01f409e854302b6057c01a812300de014489882cd105a3f3c0ed8f84806b11a42068c0b027a150c916815b02be04540308035008630b46129373182d102e09e85430af6056c0af8123023a01d42058717294a0e84a2a8a948817150c09e815f02b604740e1901f2b5e15eca84840b0dda048c2a185952b5e535c030807d0706120c2bd8583241e1c1c39c88410efa53dc07b82a5185a074c60a440b827a056c08e815f0d3e102aadac58329ee26f2a71c145224d52d61d993aaa4931be416a8320a3370af48fd4c2f908a466a5f4c5430eca46325eac0d122112a06841924893df125cb0349eda3461f6432d8497296911a62348a810b0635e45ea94d713da3064b018d7916de30bc5f48c1893db2a0423494d700fa2f54a71910f16de27bc4f695b5267630b2adacd7917d127b603e8c1513da304458682a50cb604e491f910904d60a0c78649efab5e120c4f78c1513da581c60849efab5e120c6bc858303a630b42c189ef2c0e307a5ead10f17aa2dbcada89bd2b562a6a5eacb6f0b062f5460a960103a630b25eacbd5221e2dbc2bd83b7054a2a6c9a582cd1a9e1c5c940809b024602d2b03c383030d580e0e98c30953705c438b92812832048c54d5601a2e62c52adac583221e53de4f681d313e92fa6a7194f717e22fbc5838be9027248fc88483772b6953de2a185930906538c03e933b18622c5c60f837d0e1a04e432d91090e7602dca7b55ff865a2c124f7c9ed13ce27dc4fa89ef03a60df4a7d89bd016e4be299dc33d00f911a6540846917ab535c03e4469867a30320c3c65b08d203040c34a81a6762a045ea807d0692303299dcbd5267657fc2a0807d221e538c542859309062a0c2c19201151a)) (q (ReplayFast.packedGroup 6 0x35e41a9833b110d0d4e04a820906a616943888757231a4ffc28692351a6a508c3954353a94235e400c888d003e038c0088019011a260c3ab8353109621b444880c129723a521a9c353082e0d24434441780ca33ea1a9c8c1109e22e403285ff1cad082604a8011003e082420b926706a62e3c05a43538ebe2234235944507f2160c425888b112a2264248844529a6074c420886d0fbe4634233850f06a511ae446846b069218161fc897710d223042428bd288d714dc446918d0b2e4ffc2878483221202dc1a4897710d223844c54417882e0252104c0950412105e19e89688413082420b888d0a5e1b4c3fd87d9285a02dc8d191250ade025419e846b12320de491e899f29424bd4460446b88d6498c460446ba3ce4b9c4cf4417882e025220ccffb204608ec83d4417867a25da104c973132622341fc809507aa1214235885f098a1814104841700ca104c447841901ce0ae4817441990be2234222899307aa007c00c90a51d221f7c071884129a656c44ca4417911a264c262848510be004400c8c71090a11141fc84192aca105c45b44198a6a0f543ee87cb08320f74a0d8984882f04e4242844507f2119c1a9c0b72211082642f8485088a14d41fc861f082e106c3e387d923464624233956529a6195c05b88b7132a0d4c15c83b31bea0824146441790be0f54032888f283626142b886e5082d187e42f83d521220f744c2861f00ca506c447461f87aa42441ee898500220064726941b0119181642f8993002216b42d280190c3e234c047860500ce3932235c99303a622dc5928993028a50221e8c993118225a424a837b0ea1062e0458438812b1a641e88857012a2554446818b129a1254370895908d6211c3fd91a325520ddc91f446b88d6233a370d4a10d31062e0c58d79012a233c442834b12a9062e1e88857012a233c4aa83d50b5a16940c58b6f0b2a24f430f875f0a7618146d990988d330f4442b8095119e255444688ab01820d2c4428699129a35e483789588d330d2c44284d307ae1254a73884707120e143ff8959121a1f2c8868b6d0a8a24f21e8c09507a2253434c8757119e25541ea80110b5a169400c9445274a4ffc442893d0c3e02446d9860500d2391a34cc95507a2253441d857b0d3204e42a195c914491a66446895507a225344ac8095119e00442d985ad0b4a0064442926712a23f8430d86810c02196c49e809100d239521e8c955111a0f44370883b150a1a62370c48712811a664aa89590dde1c342988839070e239a235c34b11090f46a50883b12a902564aa888d012a215c23588850d3225341e883d5271e24f424680431156211c3fd86e12346256491e88e7ab922432423c3d5264e506c4a446e180862c521e8c955111a025442b846b110a1a644a6853112a2124c1e886e1115616343fd912525ee228c48646e18dc20f46446809510ae11ac44288470d3216cc4aa8951129a14c404183d50b5a256434083d10cb6260c72d893c8dc3223404a885708d622144238699129a2544249895523761b82423c69912aa1d9ca50883b808622aa370c53109a60f5c886890d294222ac98b858c8d3325542bd8543203e010c45581391af22892235c95508d60cdc486446b812a215c4aa91ef1156052c34c4463a9b24e1ca6443d1911a1a0c7f0894d092625544ac870d0cb64abc42191c527e625021a9c3b108d5025604a818b06a61c440c5857f07b2134c2b5858312aa2504008801903a643321a9c09512a225340c5888d07aa0f444a4941b110a43043fd912506a50f464a8894d092e4c9c3fd912507a222141a9c31706a50f4645195b1121a22ac060955e86a75284455418b92a222344aa89590cb61c3495788410fbe210c8bc849707a214041a98165071203040c54353911a25544ac8011003222ac86691ef121a0d4c4a043d1a40e25021adc4970a6a17fc1fc88e686a70e1ca7d80b7031e04e419b8884812b2554446809506a62dac49e853509220d6c32885950ebe2504399853b0dba25246d992fc86b70394ac3435392aa2564377870d069a0f542d9801f129a12542988bd706a608cc1ad893d07f22f542a3856d25ba252432b941b0572221419b9467121a22ac1d6920286b714c424a86ef0e1a52a44428941217e15bc41d87fb1072243451f83770386195c15c828686a714c424a86ef0e1a211c1a6857507a216dc01182350ca22504222856f0da620e4a9b87fb0ffa0ddc1c388ab0fb228fc486949f028a1c8c0ca80b708ce50dc231893d06b60d4c30b82df20a2413c82686e110112f5e24a89590e1a0d342ba85b700462504222856f0da620e4a9b87fb0ffa0ddc1c388ab0fb228fc4868145032a02dc233846306b60d4c16f905297ab1c3441c943106ee0e1c3fd890d23460ae40e192430e6d2dae1ea83d717a902565b5809512992f562a084bb25e502564a0888d0eb6164449e849107f251144428bd3115602548c64bd382ca04bca954b6b92aa223424a8531150a1d542c387fb224a347448692f7162b2dac4554a858ade2502516c52721ed017678f805d1e290c5e0b2831693d31fec3694981890e15bc41c43579e5a3bf41ab8f1c92bb4c4c91e4789888a05942ba8b090f121e2c3f487df1312460c4ae497f80ca37924bec37d12f71c3432d873a928b059499248e180ca2382492c57b121f05c499641778e2e) (ReplayFast.packedGroup 6 0x481a370c681118a196c6ef94a48c0b07ec0fa8e02891f14bc8c487d913d111961c194e686af196c23243178c0648ba0c5c71d0afe243a04ac095012224d40c58955294a02c46ab83751201062e04a8091298224d204ac18b012a23020c5c88d012224d400f80190302038c434946d2949025604881771269024604a80910316266418b88c106ae264c41d88690c0a123c44a4605873e267c86087fb234648f48fc891886af2234048818b1332025418b88c1073e267c32d85b30b5a1a043b185f70a8225a49ff898b07aa3cf41ee8976862f02440c58095111a0c5c4c988fd29ae1d8c9a78895118e267c386878912ed0c5e04881650dc2267c386838922fa15bc4bb418b8122223404a83570316225418b89930c0a1a66463899e8c0b14cc58491250ff61b4c4bb418b87aa535c4c9818b0c0a2464577899f28364e344c588690ada149c8d64605a9ae264c0b283d5070a04d49a1941b13150d5e048878d11810c5e04a8091111a1d9434c8e0f0b2218144b4418b892a12344348e1512d102461ab83170fe2024404a876103a625cc00880190316383c046895b11162b9c42d4357862e1fc40488095111a1d8429881651ad620fc097927106ae4ebc5c78707239a25e21abc34d0b6616dc011801f04660b7c1ab483f8ec235ac796834d0b66007c41f823310ea3bf411c82bd1e2120fe9d78707239a222a18bc7f10122025441f8317112204bc938875913350c5e18b883b812e025218bc88d108e124c048883f10761fc40c08095003e006407184c91cd6030442584932a761fec8419125062e1d644354847907620fc04887f1111e04bc04a92710eb2265241fc83b0fe2024404a888d107e211c447812f24e2265457783371225211e0b284932a761fec892908325ee0f241bb924b10f22bbc44c483f912204bc93888c7133520ee3f8809511fa008ca1187630e5a15a49a847f1812a4e341ea941b0122060404a888d003e0064071883f29ae1fc406083d528360d342db802305be508c73882e91cc91fc6435885f1b2a26c2048c095111a02443f8883b17d222dc37088c5109e1d84423484f890e22c2423c3d5283622d45f488b70ada14ac38686ef189e20e241fc3d5283616dc2d286eb17fd20ee04a88c70fe221b429c8091012a2234462870d0dde20ec41f9267282e22c445b8377130120fe3b0886d0a72213c22e88b7092a16343fd91a316e24aa241dc2bd01291fc63c680908f8f3fd47f382431ee91e3604a87610f191a6604a876527ea4632048c0950d322c3c45c80950d321d8c9a789830fe21d8c9a788af0bfe535c43680110032226c0488ac086b7124c1ea801109a6008c1eb801f0032506c45a93270ffe20043e58823066a22849c6884f24a22db432d88af06b623123a8c0110046007c00c934b0e570cb44504699911a1a6445b88b90a621b84462870d0cb64abc42191c50da622c2370c8c701291a6624794a1012a47e42c08699144a1b841e2818d27cd1b8604a809723f2160434c8a250b5a1b8400c801103aa16cc340872b031a2442395d3e701291b8604a86e10d32527c1ea91c90e460ad49fc46e1804605ac9a84699a7ea0252247d5a90129115e3b38618882f1254249886084131514a7a8f7e812b082419e809487a3160409c923f076628920c5d10f07aa00441eb80190a822dac25d818a86b71514886420987a2264c4468209090e25da104c09507a2264c4468209082e22541ad898b21961fec89291bd1182468c3ec856d0a4e115c4cf870d06fa20e48d084ff123205141d68195016e119c222897688af02541e88993111a082420b889506b6262c86587fb224a46f4247441786b6262c4c9856d0a4e151420b89992952385446a8869053e12542c38807092a1a6422b88c08d3305ac09c818f016e570220bc99309264c9c3fd91a312fa267ca538919082e123ea5088c0882f0de44a243d1911a025410483d1112a443c5b78d7910d226644cf88f113de23021e8c09504122dbc7f08869111a266424b83d10eae267cb0288c123de0cc448c43d1a69e08221adc3d506a7506c19d889484130254446820906a60d6c20b83d1132625a429788f9112a4fa43fd9125234646f44be88c12942267a1e8c35b11f20254104835306b6123c104898306a6386c1e894a10cab22dc30fc1d312e5123e44684170a62124c2c687fb224a468ca6983491132123c0968333068e21e48938870891f461ca50886c882f25844cc898f0a6a123447c88912a8616344cd87fb224a46f4a5088b886b702541048353067a0d6a1e8c5b30b5a263c44689950d021d9c32d90b086b722344c989991316124c99387fb100e468c3dd897d133e52841e888c110d20deca0e80b112010d4e104809506a6105c1ad91ef11e22464198889486b7187c4c1888d091e23c432a94d30cb620fc42087cb0fbe208c1a4884b06b6221a32ac3491131123e2d985a50162195401a829b091e57444b586410bfe446c083903a891f0a6ca69865b1082208c247895b09125462247c48f244d187e4cc91ef06660e7220bc5830412105c45c899903a625d220bc353012a223420b8969133e25f442087df230625da20bc353111a105c45788c5091e4ddc45844178b6608242d683530d02260c20b8043111a007c00c80e30bfe3d2c736865b08d7030443544178b06074c4ad4353812a))) (q (q (ReplayFast.packedGroup 6 0x167ca3b471ba6e24df4293852d15c91c6638c871b236e4da2445c1b910f356449b64813869e3c4a304d05f0c12414a3b9c1a103460a1a304c3591ff50c4e1898e168ba7072c192431386263f522e0cecd090f0b9478943f38bb24f4a189c1f71ebd0c3626b94ce8413531404642019846306c32d8c26837f2a6c53d41b783ca51320a8c215082e0c7a013cd9f0ac6158426a84d702a20dac1b682dd06160c4c6c880271b320efc0f088791ae61d3c6d48247036e24546d386930bce08220dbc8791ae600f426884d7035604ac17c8d4683571454283815e82a3367c26a84d705be367443c8d7309a20bbc8ef8dac804f21e46b9825310f235cc0a89151035634ec43c8d7302a24e1c6a3802703ae08041068d911b4e01242f383f31b46104c24387730f3206fc185830d036e36721f9c879106a35ca0a8c1ab10f235cc6d6815107e6075c100820d1b22369c2e087032ae6369c2f38d3b0092368c01584130c12203c40987990eea06fc195806c87e721e49888d7282a306ac69d8d47004e21e46b984d10a2a141c0a8815d0ba6075c100820d1b22369c02485e70b821c0c5218da307e61034aea45d3835634ec0a888791ae6067c2b0855f09a21444289912f1b46136c53881e703fe36446d385d304ce17c413494b7111636ac2408ae115ba196c56941ab90f235cc0d5887904a635ca448c0392921223e2e281df0bce181a446c40d0125222e35c86ad1d41221e02380e700d521f635d84cc90f30bdc6cf487190e236241208d7290e3092411e8da890db141caaa44ad81d2114c256486b8bd25164430d3a70cbd217eae88cbe90af129c2558ce490a713442b5483b8a5248623f2c7e50946127c51147e5944212ac67147c1a0e20bec85541b98372503475382ff1d7906e6a0682f705f63aaa0cec1b9228a0672256c83b08221f043f284ac9043104c727480d8b7e1794410880d0c0d213e35993b290970e0c88041198e3a487a016c02d02311b8624d86e0908f0dec902446b806211aa41fc07526090f9601883e49077171cad047f18ade28b222ac4d708a90f9e2e583e68c331c7c30c47d7a98e02323d5c253293118ee12c9400814f029c31d478d8512488a3a8c53524751cae15d89108dc314ac93a46db892e4bb2336c29d0fad19063aa866c8c3f128c93e44558a2a5422093c57108a901c603881268c331be436d45c987062b6a1f3c03107cd141615291a7078213e48d4448d839e0c92243c15100d911ae2e593bf03311196002800328fa42d222bc03f29264f5c4724417882e076c0f081e91f09105e20b81ed03ea3f3a20bcf5d03f63d921e8c48714710f2e2e4943e873350841cc86890d1a3d221cccf0b0d0a3c22154c54500fe0562104c2a90f5644da0c5cf571e8e1a1c7aa41778b4645ea04ac67f2b75023604681770302223400f80190316082404a839900fa529405880e328da215a1ccc7611ade529204ac18b011a05dc04a8399046a561a1ccca7f008508260468717124a08221abc717204d08260bb80950412187c1db818b011a1c5c0bb8181012a22341ea8011003e0064a52804301c64daca36873110d6508c891941b1095082604690c5031702340c5820902ee060404a888d0b66007c2d680190d020d5c1db87670086038c1cc8e730c3211aa1ccc98f1336218420b846486af08241ab8095129e25d21abc5b30b5a1a04104888d06ae115c4ac43578b6616b4340808d0e2e05dc0c0888d003e0064a528d670cb60e3c741890506ae038ca36886a86af22342d985ad0d02359c32d94bb12f219046b2420991ee0232048c50d2469023604a8091079624e43778399011a05dc44685b30b5a0f4448487630ec224b449886810a62124c32d858d08da1fec42987d9234654c41ca82bb06ae02dc490828d0412070c43e834b11950f4649c93e50ec624b21e5c3990eb202321ccc177012a010c048891f02ee02544468853073224b424a94e708da0e0c1bf86571272325448443998b060d6e0e98922811b02340bb809500860f42046c3d106b60244046892d111a0e6449084bf21b6248a1ccc095012202344968177111a0e6443e83d51e7e248c1ee941b12510e66491812f091a0fe429885750da64cac3ff86571ad60cdc28289090dde0e6449c408d86b648841ad89ff02ee0604048888d003e006407194d71242214c0608011003221f4046897e86b70254048835b012224c404a888d269e24b429883d112461b4c3fd91a30576231c1e5893906ee4eb21adc35b12610f460bb81810122223400f801901c6214c0608e7286b724844c193a282ef0254370809102ee21f41ad8349123d0d6e1ad809107a205dc587892c82ef05dc1ad46e186b645cc1ad83d1012224b46bc88f087a30d6c1e895a9012a024437083910b6e1c5c8ce46e190fa0cdc8fc890887a30d6c04a809102ee247c1e8834910f90f46048835b02ee02544468139247e44241bb80b707a22484adf94a112710f461ad854523de0f421adc0950046004400c801f0e5602541ad8623867a22aa1adc091114e466c1ad888d117216cc04888a70b5a062c370435b911a1e3404a8091114e1fc40c588b9116e124c1ea941b116a4c9c3fd91a30fb223143b3862306b622bc3a8889a8fe302541a1886c8f1b024447b88a6830f125c0c343ab87564eaa3c4c4870ade13dc27f858725fe) (ReplayFast.packedGroup 6 0x3a22303c5e910c251420dec1a3220a562a000c5e70c0e203c40887990f7e06f400083e281ff013407f4d65885244e2155c6970555223e0f885c50bce223c40788110f321e4c0de80012169221e01585c3110e4ed4a2e4a219442215e250885687a30f445184d478bce181c3fb87a09a771a14a2d4d358416453a12ac5d904aa52f2642d165033103fe07f808e9443288424f8c84944328c42528a209a4f175c96f4d1d867a445255fcabf14ad342e20684c49a13021c9c7861727a1341e1c18cb69a0b00ccab142cd846a0b3267dd59720ed33a6a198ce9093633fa672c49b145d338e4a78d32957f2afc5624b6593562abc0338a688aeb2d941a4857499c3296424e8a5699b74c745e34cb79a22074c69b4ca3867a2d7a648cc5703a631b2644c1d3145d2b761a48b5115ba2d6a63fc343168131c6a308cba98df2ac40e98aba98d726dc0e989ae96cb0cf45314b2f9916074c64e4111822215aa52eca5914ba0f7452b48ed965e31ac4768cda94bf297c65f837b19212cbe59f8b6506fa2cba635c383071231fa52fc383071231e249ecacb14be074c57247c58e1a24f441e87c498ab48f45ef91d71609313e7638f26988f078c7b44b95abd244c40208156891b1bfc24640698716532a031c06313aa01a4508406380ca018c5ca422da20a08b2611c39b274203849ef45d38dfe174a60ec6e922bd25be32d896e97cf071c4c04b1f963e407c57a478b97ce1e2a116c22d06d52036342880c8cbf17a432f4a4183ba29022a9d1b90aa530464ba93da931f0edc4c7484f8b3e4e22256c02b09590406080884e981707acaa740a184ee0282048c7570121226e014889a829f14d40a74c0989b2311a212c545084930162068df2936710344d9475189521d425d7c51b175d13f61c484fc9807068cadb4be98dfe2fa25ffd039087d072e0e5831c97d3147437c92b090d711844354be78fbe2daa5ebc1c3056e085a0d3c1a71be92b86a948ae1052630b25eacb6b2456571a592cb2516cd2f4e05b8b6a86bf15f437f835e976b35f45b5c44516d52dc68ea875296db0a94540474d87ae0f644bd47198e321d325b5c48525452da60d081a3050915d619d8a62818b023406245578aea155a5a5c569289d2c961be838316612a061c18a80962b12648c8459d85224d1a099c1330b392c3e09d806f02bd2c266a690ca883b180c20e4ae1aa522f2a56ec3dd1691209e1fc8485104d29fe1608a7e95b7175c21d43bb87763c4204ac3b3012a0384290819489b73a7479084db1e552b4e3888752959348d432586f6958306d412d4a9b8f3a096a542c67f011a46da3c0c1150f0129fe32786130d9d0d5e1ab803481eb019424880f494e3124466048eb816e23aa4b6c96d21c9290e09d815e947f428496491c294731a4c7a04a2da222132227cd317290d13de84187fb290e13e427b8b6893bf277c9a64a25984a27fe1968bda93df0a745c0497b890202324b7c4932a6125b688f825a86bb25ec1ae8b4b12de25b44f4d3970736285a1aeca2d18aa27fc64489e91a1627bc682835d1362342429890830ff6521c99b8d0686bb28945168c5513fe32244f48d0b13de341490d8e4b1a0e3384297835d1a1128b64ff8c8913d24a246854a2593fe32244f48d0b071227bc6828ac911c634224ffc97b13fe2d2c9dd91b902e24d424ffcd0913d2342c4f78d0513fe53049f28c55071a47ec0b8871725020dac091955a93ff27bc68289e91a162b241b382cf18a91f063e0907105ee0be47db92731d8527be68489ef06862b224f7d4d712f527a64bd8aef1a120cb462a497b92f632da4efc2a523c5276e32890e487530ea48ae497b867a34223e2c38912f5154e2a98391250d0f9e3e283e6836b00f40da4995834a067c752498fa8720cec19c8a7692ff50e4863497dab0a506a3e3c7c712fe08f44be497f92fe3e624c2c0af010a15149358d2f2a89198633091b10e650aae155944c93071c5c1b649818cca0a1a4bfc7c704723e0a4becff5046e406a4bbd55312ee31bc8114977a0b208e47c5497587ae0f6423c808c92e73e744b989750472091c7bc49759f0e09047b549739f3a4e2c1248fe892d702744b4c6d72b161cba4b0c66b0c161b324adc09d046520ee2b8883a900b2a744028aa2929b1c4c373872c9293302460e8c1109323012332c671011a19924a2c65127b924f62ba8c6a92632fec220492d8a7e1aaa3dec13d0f7924964ed8325021a4c32491c49b07ba1162490c86d0bed20d629885868d5720d4355491597d60e2458846ab8d564722489d26d0465049e222812692233d2479d840f1e85243e0b8836a920342140f481db1da90246048918c91f3143c8c648f7a7fe5114095434f91e20d3c470881d05f90d3e1a788f191ee3c4c47882f705f63b2c9398f1a91ef0b9417482e305ce3cac76692731d3923c678982f91d35239e2b7895c91cb05c438b824b06d50bf64728ecd05fa3a72472c2f705f23a5a470d1e105f60bdc76c48139026277c24f89d8902712ac2508bb4869f0d3c1809133001a55221a7c0412b22168c8aa405d80ba0d3c40983511dd90bfe7cb88e105fe0bf482e881d1d7123867cb82e5209123560f981f91f09234e1c0935a919f1feca6f48cb85320a4c4f048b18d0e1a3c78548af915e03ac0768de0915f37b40748e62913717140fb90b49133)) (q (ReplayFast.packedGroup 6 0x3cdc94487fb29be560c64741898e9604b44639583194a4bdc89288cf1a2d04b67fa818103123e6470d8189073a1d2c05688c7095614c42c687fb224a1f648d1854f09ee1b6c3f795831212241c61a8a91055e15f41e283772a3e4e0495380b70cae155488881850ace04b40bf8425231e3d645bb47ef8dde2944a9f454f8e9614c470d8189073a12ac2c687ff0f961fec89288c70302560c61d8165055e0f141bb8c5d29da492c0c28c61134e04b4280857d084a2e14adc82c318a631a42ff8b888313231c70d83b70312253c7f993e51a2906263a588c70312074c65b95832512322a0c4c6f1026a02b446385791c3612ac9f285312a7613e43fd9125066a495c1bb926f0312058c2a780b702fe1fbc1fb83372b062ab449b8939172620fc8c7474b9fea386c1db8857118e1d2c5258a47140621944348367136e560c68e88431466471424f9517264e289c50089b08e97231c0c093672b063224298874b27ca283c94b8a348e9728144fc89fd0ade1d2a7fac76327dd28c669c9289194110960eb82a30c02353c2128f0890af28c452447e590ae1f9267ac5431346463a3f2c7e519ea12746864d19816634627f9c94f1a1929461bb9256948746645289502940329448cc49c9855e27224f1c34106522c9a4e9d36d237e06e24ddc0791401268e03a8a428f07268c4f189e1137655044e946fb8f061bea7f4d4b30519395e7df81f31cad3f9e285851f02bd3f367e6893c9fc332dc5b04fcf8ade15b41ae4fcd86563e627cec94f169d3e6ea408a32991332245234a31929e28c27b5c49f1ed53e666488b22991332244e54f6b8ade4f22528c12526923daa4d3ca9d14a2269c55184f7152132364a78c8c9ed74c2c87d42d9a37e4e6416c4eb789423daa71acf230d2e3c92710caf5147a2c0a623ce211c6a3adc6234ebd9d7a2bb2710ce351c2207647104e359c6a3adc7c54cdb99b62bf27c3c94f15993e1616e936c9f0714cc09791dd279d3dfe5ef933118613de65469345151d3dae2558b4e8d3b1a742c44ebb85463aea7b3c8ef0ea53d9633f8ad6955b2ab457584f915450f5e2d283d69ebb0f7c371933c93df12ac4f7431780ce0c5a7acc407107d1076033841c9eaf1bac7524e5b8956396a75dc585094a180c34e4e1b8ec255aa498c39b126136b601b921c884b18840bb93fd084935ce34290369a7725ac4bb4b71838e09d45b84d1d941a48f4501466d891219b20f1c1e31ae506de0f281b69a13075c6d642c985923422447c237111d34161db8d1c971314a45c4482f867a20ba675d5011d75166e0ee859a99bf337c67547e581ca1f92407c4d71c3507f60fe880e839316fc69d4147828e07224a2c2b312892fee07c8d048f1b1d343c64985a93a26124d9c14b1365199e1b7866697e703840468bfa8e431c845f94f4ba4f2070c31c82849d970e0c7654f3d9d8e3cd2425c3831095237e94c923c9017237c46d880a9e2b479c95d8b169ddb125465a4ed98bea1b32765c3c110971edc42591252346152c2a494b09c73432c4d843b1876248fa5bac1c7042d1d467638f54829f12a403287f90f961e140a787508ef338e41ce466d853a030422280f30cda1de42a58b749d47074c56b47c98a521f22599cea32bbe3d622e4cb330b913b0e76180192b953b0eae58df30012005c0268d988f8b05943e24eab9d5626aa753cea715713af653281d315a13aee41790c69d732a9491e8a929d570d0c50e4ea786863362750c1d306b939b67368cdc970f2bcca318b869d37041c4f84c83a05a28722e4c5c91906312a595d06d143917262e48b2a92634ee44984b2b96562c72744ce8915d13a5e136831c9d2b125c9424e919636534c5934e8b864e0e72744ca6103a62b32740cded1e0a104c7844e71a2ee534a736cb4303a632fa637cc6f14a93996946859298d731ac4d04e5b893e284a72ac4a113ad33a66f18ce89c9f0f445224e4d891612846614e4784a21a0271cc32d19b138de79083e51d9933ae6758cf51a1a121468f4e1b82da15aa70ac10f05b133a68348e390826418266fccdf19d131ce0b88c729be7004c9a04d9f88e6029a340c09d242d11a634084691f992b263298ac89acf12845cb41ef83de3e0471781f720391efe3df8d671c5d166e11f859a8a43148495f4d9d9d1608ec7404d679b3a406a605cd671e010f2e1e593cb18151d2620684cc8b37166c3c883ca809f013c88c41b7a28e06da340c4691b3e3e022dbc6350be61d2434043d78b6e0f6454283d68fcb12a43f24de5abee4a7c0ed8e049bc7378c83184151c6d378e20784111c75378624e84a1175136a66d490729b67381471e823f1c4505060d281409b4336848354dada872263c19f8aba9b573fcc7cb823f20b5368e2868ffe8627368c1894da99f3608fc7fb4da39b46077c0f58e049b4f39dc11f8e809b473e6c71d81dd1fa921ae0ee886a9b433fd411f8f989b3f07747174d9d81d23a1a178d04b1f320bc475d4d99a52244220cbd291032d1efe3df8e3901d6378a6b3cd671ccd364688583229b13142c2404d7d825e01948fe4a958a5a2a5240cc0ed1e451e8e3d188189ae7451c9774d6781ce37ba0f7c1ef1c0a07f47cd41ef83e207bc71d446988d207bc0ec8e1692f7117c443c40d098d21862f285e91fa90f5e1eb897a87e310341f8480f8826221a3dfc0ed01ce) (q (ReplayFast.packedGroup 6 0x89401a856d019a479c01a856d0b0a201c3bf87ff0f0a12944f3810b063e0a8c03380f6821700d429387bd14fa35f48b540cd819a00d42b682250b0a1fec8d1873502160aec58b832523f6479c5f743258e6a042c58b868317be31548cb8bef0e0e05c4940838f25890a9e7e388e91d590336a1a80350ada08943778a3d0dbe1b8c36e80e5094a0edc2938377284e4f249bf87070e16196439883952982202c31f8bd10f5e033419a82a6844b089490d83c106860e441e08325006a15b426c8735149e4f9442b82cf14f50e461e08325044a0edc01a85270ada05ac1cb83cd134a29ec25385870ff6468c91e833514fa44ec1c883c4879b0d0c1e0c3c1064a00d42b689f5151a01941e68b1723ce3e0c8ad8bee879b05ac1cb832b17bd0f0690d8224864b089490d8325006a15b41e091e7094e53943b082bd26520f341ca8bd087834cdc2a689e4864b56a458b95a9266e57fa112cc2d006a160c1db894f182900d601a82248617140c06780a9011a39946cc84c11d350896112832515120c2c5f683c123f22bbc5898c2b17f2519a1e0cbdd104a0c961858c29065a2f741a087bd063d0c2e99a822523f60ad418f83411851089603e833d185103260649258840321d4439921281a3034401a8c2081a303441008b11044a45cc543422581a20804588919317b6307c068820116220e4447a88f309f503460688bea82733f3c2c440d181a22a1c1008b11027201f48fc9322827303445438349184903461008b1125f248fc09c80b706ee089403e80d113620c2c6038325183612542048465078256e49814465844a0dbc03e44098f6e1ee43ec91c528950c96100916916210c2e1008b1125f24cfc06889b1044a01f4a7787fb0fb2129c297820116224be405b923f286e15442a3830b184e234c1d68bda86170804ad88b1081a3080458892f9016e23d4479954d01a2301c1ae8fcf176a306a112c2012b522c42100cc2526760c2c613820113624f945ed832511c62a1c112807d068e0c7c9a58c07094e550ca7f8bea844b08044d8832529da306c2be8c2711c62a1c9f28bdb044a2fac940838d0e2e048c6ac920e864b309c9f28bdb030224541c1807d23f60d045fb4201984e010c100838b2a8e2f6a100c04304022892112cfcf23cd080661388e3150e1bbc29885831c9608947e7894904010c2e57789fe8403309c9bf921b0401089661288f511e60d0418f91ab024604740638f5924a901b6148806d036d088620c8239048e404a08fc97304b601f2002d5a5000a3f0c1208f7c800b08f412490128007000c1d08004800704f40019229023e0e54afc4003844a0884a8184010b5616b42d485af291a000c37f859f064a0c2c359925c864b1bfc353925c8617199436342258b56000ca818401044216b42d485af291a1bfc358925c84430884001825711310886268853f027a540c51495e10ab61cba0a8c68b0d0e3ee47ef81dd1ca5001609e848c80071bfc2d585a9134e04f429f84d1000624b40e783250646001451493790a460544204822106c2244a110c5af0b5a14fc26889731a4e57cc2778727023e47ca002c6ff027a134429f81cf06460c941af857b0afe35c4002831f02a2084c306860f010627ac2658ddb072a1d9a002cd8b1aea0d8436b40038b3e04f429f84d10006001427895f30e62156c51491d8800b1bfc09e8005039e0c8a002c1cf000a04b4001855b0e5e578437f813d064a08843068ac106c2207491442218dfe001409680030ab61cbcaf085172aad001629f84d1027a269c00241d983b240cc81d8687207907660ec86910d1641020eccd73206906de84f868f0d2a42b2036c68d0d2e428a001c2590ca204b44d3813d0a7e134412880032be626fc81240038ca2269c09e853f029613443948003000b28a4934400384a208d42f1830b1b9e363c6de8daf036e377c31582210be2365c0ec913721761e6c3cf8d450f261e943ba87ad033208946a08dd900060014812840d00d9088628b86ff24b906de6de8d8f0bc6514c2fa8ddd1b0e365c2e28a4108ca350411087ad1b9635146ed836f0d2e06da4dfca290ab6578439649a78a7e4f5249cc5a906be113a492c2411ce91ef61ca87bc919f04b415a8f4a90af3de4527483f907e090c1248f0a907f3b241238ed68f030bf43c088e0863b04f4492831c8fdf3e1c574412d816204b23f2c00d004604346c840c581a603123a5c7e51442288c6728a448de355c48f582da8a9331649a784c6884b095c39942c3a48e4852157c56f1a2506261968a3080d31524034412d825a06241578ff513922d7a157cff5025a06244e495691f9a2724ab494d7065a2c8a0c4c189025a386c46395691392560c37882af16c623045938b311a9a1092157ce1b025a062446382af2ad22724ac183c50de23adc1bb82c30e9615bc590832b14b11d2e377853127922c6c19b8a528587386c37785311d6e278c16193c9065a2c6a161c56f1f9e0b0c57b46f196520cb45b346db816e3f3c5c0454f929e3452212c4ab117a43049938a6314862d6a0c4c12d03120abc4e4845d139506260c4812d1c360abcab489c92b060f144df89cf139a27444e08377138e1bc42988f6a83131d649f7412daad23fd40c4812d118e31b469b9583251232720c4c12d0e96231c70d8189073a31d427b9583187106263a5812d0312) (ReplayFast.packedGroup 6 0x2a34098933a837f1c4401a92d1272e472c86980d1022a538416c935713e5051e08580c500ce24144818917151d04c608580c500ce0e7c9cb890512062a3c09189308217051c0df839300fa04c40df814721c60e94085956e8263051c0df82a317be0e4c09842a3837e051c06282a3072601f2151c03502e243149408115066629ec1ce9199095649fc06841bf828e0a8c58b8325037e2c12151c2a3062e0c7c0a3803507162f7c97b91250ff6537c60b438b8e220b6401a834b022a049490580d086974e543a791410e610c7e5e8832d17dd0c5e0a38317037e2fba18bc147006a059418b8aef00fa0dec1b78504862f051c577807d25ce0cf461642a3828e0314546832d14f606fe577933a828f019c0628a8f028e30643fe90f5006a06fc60782012a060342100c4d910760f74927930f060e3c820dfc0671632031454781470ff644944818905140203440df8067018a2a3c9858903120a4a040bf8bf121f64bdc154813d17c106fe01a8067028e1ff487a811523d230c20a3c067006a537c60c40c5ac0203141a180cc818b031419d807d15de019c19d807d17e2019c01a81472a7a30620a3c067018a47e458c87fb224a51e41bb833f0545042e13183b8818b580403380c5118e0cb45f040c580ce30c40628bdf0eb21bc47c48f1c819b019c1c98c30818b0e4c033832b17c1019e0628035019a051c03380d1037e04940628a8d067e0c7c100807d019a00d41b3810b17bd080603380d1037e0494062833b1519031699d8201006a03349f2806701a206fc0948125018a0d0ca9082f7134a29ec18f83170ec22a2c27b810b14f90c5e3308eda840306fc7968761040206fc03380d11e5613ac79093871d9a1bbc0928035068654845458e3707ce15bc41842018dba1c0c47088171e4906fe03380d1037e55dc9ca41bfa502019c068817f02da44cc2799244819b033403380d10722293c9068125125a4a04373922d2b3106168ed888a82a71c5cafa40c5819a031444e806701a2054c6978a4e82a7033418b80c5830a58040a98035018a051e5f79481182d03160a3817f02da02bc01a818506ce054caa088e311ba2f441bb80c5069506160a980cd0e6a00d40c288570ade2a0a0c2c14702fe019c068920d02a6051c0b6892d2a71054e940814780ce03440928147072e00d40a98a7b27ca2a320a9c06701a204940a38397151a551c0214147872e0e2c0df820100ce034408a80350a6604bc6a194cd0dea054c42180610e76195c3a69259006a238c09783670a66019c068873506760cfc03e831f058a0424241858d0ff644940c2854b07361aac28581471efd0e6eabc8bde872f019c0688125019a293c1c8c0cd062d0e2e066838b072201f403380d1024a53da1c8c0cd00ce0344092838b149e0e448f2953525c10e4603380d1019a0e2c44f8125149e0ddc0df820106562c1415d957524b20734142863905190e2e1bb820100ce0344092838307120e2c03e94c114fa2f441a5c06701a255d4467831f06962fba0dfc0cd034a068c44e81bf07120ddc1cb4201819a0e441bb8201034a068c44e8389072f0d9446e439180ce03440908129037e0312100c06701a204a409080c4837f019c0688125019a00d4439889d11c623fa099c16b25a205fc43a88730242573a066c20100fa04cc03380d1019a4b440df40cd826653e406682018266019c06892d1040104ceb0091f900ce0344099816b2742023490941338656235a05ec531297d019e01a8067017a05c426c9281022a27cc36e90e50e9e4d4405cc10d26d9019e05c806700fa102c8b980bd872204cc0b580bd006a149c2b688df25a62f7a1c8c0bd00ce01f4a0280348267019c03e80bd006a15b478a40bd97de019c99d40b9806a149c2b685890ffa43d41c886dd26ea045494080350a4e15b4033807d0b121ff487a83910dba13741e99375005e1ffc3fc87fb29fa468c89291e7185e0e0c46d8bef00861bbc953870513ce155438587090b86179405c80bd026606121c8c0350ada019c03e91e707220cf45f7439182e2019c03e80350a4e15b42c487fb29fa02dc61786570e6a160c87291db0ece193435e878d067a3dfa19ac3a1091a4652167d01121c908962b693c113bd0336416807c80cf0b3c11280cd00ce00d42b691e717ca0e34ab6831f06823032167c0cd059e04f49a590f92bd21e0401a42cf866a0d0c19a8225019a00d426c8d95059e29f219ac225019a00d42b684d923ce0b3c5f7431786862c5a112c0cd23f2019c5858b17062e1ff487a869f006a04f42a288b302b5033611280350a4e15b499880cd044a0c961968b16819b03341048552862f432c01a4225819a0e3cab6831f06822f7a066c0cd044a00d49998b0702d613641cd95a927724d42112c0cd161200d2066cbd1006a15b48f38b0502d6236446b84d9126256a4006935080cf0c5c18f832500ce033401a856d044a16143fd91a30a4e0cd491e956d07364cc45834335806a27945e884f7160a0e6cab64317864a019c06680350ada08942c287ff0f961294293833513ca2f4475d831709ee195c5ec8c2316090cd601a856d0b0a1fec8d18335247a2fba192c0cd071e4572033c0cd00ce0e348ae410b856a47ea033d1f9019a0894033839502160a8eab6831e821726f401a856d0b0a1ffc3e584a50a4e10741ee8b0c80cf)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8844f940b1867602c4151819f034a060c43d812527290a8e058800f0b72067c2d381a50dd6060c49389330dca482c110c2f51e3502c61b780b084274e1401a41a98e523cb2058c19f034a1702007c1a9001e35e4058833b067a224a104c71d28a902c609a80b0801f04d400780b1816206a410488a9044224fa104ca9f026a220419591ff1215003e05881a90412084c0078291054622f40c1801d11490a8e19d82a2854f0dbc54042a38546224c0e98888854716e40cf85a7034a4db4144d395024a1baa142c2ad006900761b78e70801f0a14010800f272e23dc0b5857b033e069400e88530e464db200ed12b25a216d400e844f08e644240a29500850b00840b58a9f26a1084e09a8957067a2672104c135034606941bb83650412255c49b866706f6246c86488c28413068c0d281a906ee0d9409a8209123a0e1c1c4890b23fe22a2104c1a3034a0ddc1b2838307020df445291ff120d06a609a8209129502c60d481a3033e084c0a381351296068c0cf81a1034a05f44c1892b06de0a8c3948285016200d414c829305362174468898d0d461ad414480f9042d02c60d1819f01610a8e0d1819f12ee408c01a80b1a70a02c44c682a510b9096e43685928353067c0d18147042605f40d4825a850b067c0d290151f020bcc810425b833e06949b6422183a6254a109c19f0346051c10987291329084e0cf81a51d59082619e899083530084007817f0e5223da0a3c25b12e600d209ac135033e06940d483c3028e0bdc1718f94835304b401a81a3033e25cc4bb819f034a08220c1c71728a9051e0cf81a51f420b948294135826a068c0968035033e051c15e8972828f486c007801d26d504d60d181a506ca04b401a8147026a060c120823d05c604b40cf81a52b1e3e420c1c12d006a068c0cf81a505c63db412181a903063f8a09ac1a3034a0d944978fc1025a00d40cf81a1026a51bc142877301a611d442887c718b212ac4954135826a068c0d28365025a00d40cf81a1056a23240d48f971ebe0c445bf8906826b068c0d28365025a00d40cf8fef1f1a04d40d48183856a23220a3c12d006a068c0cf81a506e6051c0c18f8d047e3fc430482098e524db20c1c147025a00d41b981a3034a0d940cf835905fd051e096803506e6068c0cf81a51fde0b947b74135833e06949de40ad815a00d2068c01113d102d67418034812f02c401a408d903a4524ac840678022151404291288047150c2c9810502ad007e10d8817042500663b082c68023004404b80b50023007c00883d5283600641a18884803f0cf400cc01107aa007c4c9801906a6255200fc01107aa506c44a801f0676255200fc69900220f54a0d88950a66082449a870d004624648fc88c10712420ca6687fb1086163400f873a804700441ea941b0656225200fc4830cae25d200cc8fd0023023400c8011096a019a008c0230032160c09a8011133e074c4bc4011804600642c1801f002225540e989408023008c00c8583041200441ad89348023008c00c801101a20cf44cc836f16d903462c1886903a6216a011c01f01a2188c4604019803e00440688135011a0a8c00c91b5090625d432b867112a222e44cd8c2f1311006606882a3003e04d400c8023133e0cf44ac40239f9e007c10491e7123e24a403e8c2f0ff6195c0a394fc8033007c10480d1026a22ac45388c506fa006200fc011016900660688135118222d445388c5116e15b405e4011812e02341ec929d026a16cc2d287d70ece435c10480110046007c00c80b1006a520c3a840b58022007c09680b481a305ac01180d126a1058e9b78004826b1c44046857d09a60f642b581632942082411088c705460a9c04685bb0cfe0f5c4ba8d2b016e120c15887fb224a060c18f813512190c7ea8a90cf12110ac6a9d932713150a9e04680110046007c00c88c111560ccc3e688a0854719544c94221a8465442100c2b1006906fea72839c828f02dc3a6413384923e2a098d0ed0069042e11084191fda090482240d18022008c2dd8bf325f1033606293631e25031617182e91e5501f67e7858a80cf19c44ba403580ce0314085807d006a2a3c4d283930756051c527403580fa05c48cc80d1006a4a0408a90cb0ffa43d48f480671862042c03e80cd0e2e5154940811d041205c48cc80d1006a04544f986dd02664954a70834d218a305c9b6924f28324ab409841338dca27d203ec10b0266279c06289a500ce27dc0df89bd02ca1c4401a807d13ca0e1499280d1024a0b641a5407d8216019c09989f715de01f419e89f48267019c01a82010266240c69780d121961ff487a8c3123d204548d5834e826700d410087110546034486587fd21ea04cc01a8aef0eb202bc16c8661054d04ce099820100862fbc01a804300fa1c4415180d10a4e15b41bd836f1e5a11bc3aa8ae10f0253848d542a3824a48348cc86e7223a0d2a100c133018a019c5478a8d00862bbc1968a7a828f010c5464133818a019c09982a3151d04ce0a380670266240c0df889c828f019c48294a1113d04ce87f8035018a04cc06890cb0ffa43d40a3811523d22c5a0a3c035018a04cc06890cb0ffa43d40a38b0d04022c2a18bc3db09be137408a86dd02fe524c92241338266227469742a3a96a293a0a3c545010a326a098cbe5181a434c0218b0a821703140858147037e) (ReplayFast.packedGroup 6 0x8c3de834e81b7008c8f6802307920f3c378801f025a0ad412f8551061a3ab47e382f3024a175439386eb09aa08d2011c1830046160c63883908047036c0c185830a860c2c0078e8b027a008c3f5836f067a056c1a78d390a922a0414c80ac8fd70cf465040238e2e3a2c0c1857b00464a0409185a506ea35543d847d7a6be19520c1c767030506fe587831e8307511479684e50aa60cf43eb91db295645cc2ea81831a72344c5b1856f06ea4f046968d2f09e2292400184a1037d1f5e19e836f1941154e65d894f19b108d611a85528fa708d44b44425846a256a0a9c23502a500d621280348f93239401a47c7979a00d227dc4fb006913c62788034825b04b401a47b9846a4b623dbc2351a751ebe11a8db88d0308d434047a5846a4702164c23505911e8e11a892c837b08d40de479f969600d2116c22d00691e6e4ed8034894b129401a479392da00d23c6cac100691e1e54d80348f0b29fc01a4781928a00d23bcc23512d51dd611a889888c708d423140a5846a029214bc235052d1db611a957a88e711cc01a475d846a45ba3a6c23525d11cee11a95dc8e3308d4af84703846a534237bd11300691bd65c780348dc708d4a4c46df846a44f2363c23529091b0611a86c08d6708d4ac546b1aa1e00d2355c23528291a9e11a94e08d3f08d4a0c4699a63200d2347d027006919ce11a95928ccf08d49ce4661846a563a32cc2350eb90f461e880348cab4d4c01a4653846a5472328c2352205193e11a946a8c9708d489a4649a8ea00d2320c2352801028611a80a08c7308d49c3462b846a439a311c235258d187611a912e8c1308d489645f7a1de00d2162c2c50069178e32580348b8308d485e425984b200d22dec235227d093e127803484a7094c01a425784ae00d2128c251006902ce05980348497092c01a422b845600d2114c229006906c611a81b0836708d40d942c1858200d2159c2b3006908ce11a82328b77194c01a41ad835a00d22bbd0dd0069141e3278034815702ac01a439187222cfa161c2c3006912de22185650ed91176377814c818f031c608430b86160b1c50d833d14910e46156923086171394163802386163364689910f19f2265c0118d2d0a060cec57440238ae20f7419d8ae92b5e008c24184b7022a348ca61929521e50c2e1c8845d015e0c2a22ec043055a29841a48b3e829b12141ee8571099e1f2487987cf0fa648443f5814d29850e46021910f27fe15dc1c8930f168e4e7c5a74391a7fe2d644c383910b2d0b1e27294d5025a00d42bd94d70ec617dc9a78507258e16ec5248ae919f201944d98dfd1be611744b4820b058d16ee27294d50bee143c2dd94d706863a222ddc12d29a1139668684e5076e338a2dcc2b50aa116ce1d591d08b5b2fcc26945a58f0e00d22c6d52500691396669833d1a65138e272935509c5162e1d0955c855b0ab4a7c80db055a56a43bc42ad81b62cfc156876316b90ab606d8583055916269cb8123023a2fca06dc58901ab4be49cb80d501b6003c1c04503a41a506c28195848b130cf45b1458586e22a0211bc0270b0a08e411b8d7a8b0b36c411e8d768aab336c5808fcf179e479c5c845538076483a2a8c12d229915363cc87a2866b20fc7938ecd048a3c02008c011066915260088cf48193004406445038022280227dc0111a3113c60088b8c8587004416140d98022036206ec01101b913ae0088b70837b00440de44d3802236620cbc011032d13060088c1c845b004411644b580222fa2252c0111591122e008871888e70044324446580224902227c0112251031e00880c68883004484d441d80224a4220cc0111805105e00892d6881700445d7411980220462204c0111abd0f9e00884fa87b3004492a43d780222b8a1eac01118c50f4e008864087a3004495043cd8022285a1e0c01120850eae0089526873700448854179802205e21cbc01124b10e56008844087270044600439180224a4a1c5c0110ce50e1e0089246870300448c7437380221bda1adc01121f50d66008910486a7004488342c580224352041c0110b790096008802480cf1f44491401f80ce020c16291ab025a007cabf81c5063f00448f84067825a02bc89894d7001e34bc033831f178a1e045e34067801e02a40578067118e0cb40078d2f24360c7caa38b7d073a2deca6b831f06a6060466d8ccd0dca15b451e8bb886a70cb40078d2f24360c7c1a9835915f62bfc57e8af10ada1b947258aef1c410d6600890fe86a70044196800f1a5e486c18f910f235e2c7c57d8aff199a2bda18fc2bb063d0d2e1a58fb9047a40321a5c24904823dda195ce5703ea387a18fc1d7025a2e541e2921b03ae04b41948147013a52142d085a90c360c7a194c3c5079e1ca41c7839513a50c965ab81d31a510c7e138841686230ca41a08c48844f089c01a430d825a23ec01a42ff881a187217ad439131e2e82179cd8f05ca3702088c30d02210b8e0968035058f3cb476d823d1df90ac66c18d850ad50ab67ce8b6285130ab414482b10916125468642b19c9e0ab651b82ad0926125c51742ad946e28ac151c4ab19fd0a2668f83d109423402110d18d1b12152209acec71e8502c63288034801f02c409a8953016204d400783431101003e09a80b1001e0a24110920d0dca251a144c5b9033e169c0d282888443067c0d2920d128e)) (q (ReplayFast.packedGroup 6 0x10615e82bb00821d8c15a826304c2193e241828921d61d2a15ac2bd05760ad40208763061a1c0c1e1812d1d8e193c32886db0d161c643d2828e8d17379434581f30f151946328812c8db70ad4320812c8ca31904480464f9dce1edc3ea81db0c9e3b5a186c81309ca2ecc25189dc80830ad4096830d0c820c340d9830d057a093432887031202010418682b505760af41e18291025a0954330915d0e9a1d8c3ac83e70f061cac1478cdb099a4d2436d4651861a0ad415e8651025909567798f23047a3b4a020c30d07861ca409682b500820aec15e866722ba222a020c2550082055a186c5b906191f5677381e71bf11ede77381e91e91162e7698f4304923c8a28ac5150a22135c2c5479f8a16143c02f478b9d8a079c6f347658d1e556a186c2bb061a556c01d82fc8d331a646d547219cfa369c12487208e7f368439f824104923dd239fd007047a3eca397ce0104823832390c9251cf91c0e1e1825d03b20ad41a746d185123572363c027047a35220d9c5d511c101062ec804103650d2e1a58da8803718cc18f400d80360034a09410b821625da34cc699048208f47d246999ee209247fe468f806600ec0ab468b9bd608f46f34535a3b61ccc058864d0a69042e3a7810a8cd33cb47aa82491db5174e13a81468b3b174c8e381ad0105155e05393d9028d14d636f87b6819f003c05480af019e134a11cc2370e9e08e2297c6331f3d13061008698836f089c0db44858ade282a0c1c68b030511ce2978b148837157c49c42ab80361f920f2c1e505550abe15f82ae824f1214093401d86fa007220cc6a528bd0da6007838686b306843f7431f8d8e04b203dc3a1250e0d641b4872105aa020a037c07b00de0d6c18f817e87fb069436a808287f30d6c2b543ed83ca351a1f0c12d0f3d08b6943822c87bf1c4426043cd8fda1f541ee8571214d06463c5930682d319a440b40078ebe4ffc0c8875f288a05a470780070b220f3467083ed14ba419c84a83df0e2e0dbc52943df8d1e1cbc14c86bf20610f363af859127fe0644707800707da2b7479f419186761d7c2c88e0f000e51140c88583157d06463af93ff0ebe1644a22858307da06447508ade83231d7ca22939f067a2b3a0b4c75f0676383c00394450b0631aa0b3c2b30386215c4c08473035a051a0a6c75f000d03c620c84d2800f001c0b3833d01e1001e9cb803b231a143c88487b9016e2dbca228ec30b2e120c292935927fe04540b48007032228cc4db8a3b10c6219c1ee814d104e049c79c92fd0da22022003cb6f26b24ffca22918d0a1e442405b8169099e4e5c01d87b90b2e120c29281150d06339c513896312ce33b42b88445261202c41ab868f19fa1ccc0038c86832306445738ace8323530c3f387d916d62b5c0328c0482d326c456f8cf106ba2f5468d4167825a1d9447c870281e32dbc22e80f1196232f43af92312b364ffc55d8cc7152a333a08fc00f079903c608f81670dde11749cb803b16de05ac3af85952462566c9ff850f0a4a214455a835d198232ac884819100ca0fe422280b70f720ddc23380b10d1e1f743f187df0e0e1f2c3bf8841083603c439f85fd0b39059e3af930927fe3342003c7070dba4dec97e907f0fce0f841ef87d90aae43a49d8816702d20ff432e80071036190a08fc75f272e00ec8c6850f22121ee40b5918d0a1e064488484d9272e00ec058841904d64dbc08f445d96de284c50e8a110a6a1d7c918959b26124ffc4d58a15143e11744d84239804e217411c82411b6d21766d8823b1b91216e0ef8e1890af16ac2cf82b917cd21465388caa8b17017c01241b787422dfc2c581b706c9212e2f88ed89077103c20a8e25047a3822031c06316c908fe43880271b9208fc6bd4831915e3c1c73580e71be920b67838f0b08a63c1216bc88b13a60b5c9b64825905a20c44128e02906309141238e04905b38cc70682431c7920961248e2e902f1014405c60d259d1fbe04c805700491fae238863685eb342417a47bd9d561bc619e89b68bcb08ac14342e59b7e0b946bf45519a960b946a94155a822055488c454f83da38c21dbc1210b590e461c8839f873e286425184e4873f128424f8a1a872332e472d8cba871b13946628cba867f0c9c19e8b26864b0c941ae430b9942321ca748c9285e714cc91c42c782260092157c6712671076638b890e836f0b4c012418f883a063a036c1d900da1a4c0db41898bf6020a0c1c5c3081e179495c40dba2fe4cf2011c02315d6036c530839f15722ba41998347073a538c53a40db80462bac06d88c71571036e745802315d61c445778ae91a564adc33f865709ca2b5423680431369008e574953301b61cd400f81830312008c53040db8e6a0b1c00f80da83071cd400f8189030629820c4c735003e47e406d41838e6a007c0c18aa923ce15bc56641838e2e1cd400f85a503062ae4425838306ea46ca0c1c7350b06007c1db87ee8047008c00f8183136a010c574418380460cec50d804319b1036e55c833d15d1008e01183b7003e160c3f7812f01b6060c8f39271055d060e2a78d3881b732346504023803e0edc2c180232a6a1fbc1a1833f1795008e4da83431491007e011812d058e007c06d8fd123721c5c940812303060e741c68659121d060e0c1832d16c5060e1968d39266634b206dc0db055a060c0c4839c8307) (ReplayFast.packedGroup 6 0xc0c7c742e585da0bac75442cd9e423ca46f78f251e0207f473342398dd21b9c0018082840f001416641bf84ae52aa07fcdd11baa1a146e940138a861654ad78d79001e140c3478239024604740df82e5002600940568099059a4be407f87310fba1c4c38a831d0656131c10390f0865702249a58393087a0b2c3c5431d8a3a3f9ca1d95e70f15081e00782390d1e0b9407f87310e2a439408e812300260094056809925f235e41368269063a1f5207fc00f00261a3c08e8123004a026497c82390a8616540df80ad059a027c3b294452b5e35e42bd87250e9e08d420584090a22009cadc8207098e43c438c826d08aa17246bf823d1b85004e2a18595001e08e434781bf05ca048c6bc95af002604ec4d195a70e76113c16684c7292e03fc12b87310fba159438988ef09023a5ca4d42e5801e1a3c11c8543037e048caad800f0472152434785430b2a06fc16680ad0ca256bc091844f01fe525ca2287230af605f4172856b0fd60a3c195834e85cb003c347812304721524aa494450e5205f4ad785430b2a06fc16680ad0ca2131c1c0873b089e03fc54f8d790a26157c240826d22ba415404682e48a9351143918729001e1a3c2bd8549015a027404d864f047d08e6a2286a70e461ca43478543037e048c2bd8239015a15243c394f1069d08e632c82390f610a7614e829b07111a9e34786a70fae1f76872808c8faf1d3c47046a78d1e4db43a790e5069e1524056809d28d11a3e2a1857b02fe544c98681570d1e1a9a3c1c19f0346051a3b1d0e10ad51d663b1875885cb157c2b0848106da09b42e482e48e7700542039039098d1c6600792810e2e45741d0873a87130e244d888550a063aaa232c7310e5a11943b343899d560e2450c90cb0ffa43d4293856d0e32281c0b88a1d073f467c8f443898b060e7c1c4445d81b25544012439f88ba28621c4ceab20f2284c3c18a1d1436287c3778a19073e53e42b7853127e2270c3fe953721ea281c0b89281233204541c4445d88ba320a3c1c58323fe320a39dc57d023a00ec0b8802512be02746094719943e28648f388df138653e44fd43a7874e0f9a1c4c9b123d22872195c3a10fae4a0215fc17f27aa0d6a119c23304010ae63ab940a856737842c8849913b906be3af8732800b0ae415981af00090af606c8c10836700f43dc4005800a1af4159838911f5018e9c8833d1649001638c8005057a04f40d986bf0d72018c15f82b305725714a49843b06561f042c8873b06ea378a375c3a103b106ce38c800503661bac15e800f02fa0ae409e8011069d1bae00282bd027a00cc15f82b3001e06e42ea93950f5e00341ad801122650016002838987120af41308719027a09740d1809d05660afc35986eb0e621e0c94083811fce017a3c1c09d084a4f0c4d394128dd70af415982bf0cb2269c04e87190dae19340b886bd056601ec2d586b31fd50e2612e825f04c60afc1c482b28d87000c37542bd857a0ae417a46b38e2e1aca2c8cba91caa2e92031c75f05720afc15987dd0f5e496c15e85910b2e1afc36180630e5f36cc3978249047a38aa361c5970d861afc15982bf0b224ffc98782b90fba1ebc92d82bd04ba1e0c3f28063800e018a3f2ce41049239623eed5af0d8a51123eac5c9084a3cf21c4c68107111f4e05c8f848f6f458c9ca478ba1ca1cc42e483b50e2a109434c41eb83d63d6a3c1cfbf1f5e3da470894471f851dbe9b2825f130507763b78fc903ba38a23b7c1f703be384a3b1c7631fae0774721476383ee216a3b0c1f703be3872002c00505651d667d18f6103d6381a39dc2bf057a0ae41c789d48e5752ac3e94719857a0ae4188c31106720cf41938b8286230c445d0832d16f11bc625080f70efa2004a6f438f9ace2e721c4c719051d07a60f481ff1bfd0ca64eb8af501822e9a158c33b01a31ef406888c71371034637889ab06521bc44d580d113520e3c15840d180461cac06889a1071226dc29892a9108647149f889ae8e57034463546238ece35b46b7862281a3212437880d113551b1e02680248d4f013c1ad4551a9f2273a0d5c2532bce00f426884d7035604ac2a8464fabca094a321c4d1059515462b1817e879f02b401243c98ede190a05cc0b903710f0e393885286531d848b842bb8876524c22b8403072d0886705823d1c5106166c682431b7500663a78329025a0ac411080190786199c00787750e5a0e1c2ec83c303090ac61e28041079108861108041056252541e242b18db6088611093290dad08863a782e280331ca41e785d5025a006415e8f9e80330ac40bf85670ac6006439483c9292a1754096873b0e4e191c15d87b104d600f41108a2d0c9e0952158c0190e520f24a4a85d5025a1cec393803b02fa18e40bd82b10c62191c8a5892110da14446e68027047a15440818107281e10e466f8d828aa31ee43278a2d1b050ac609686390076006439483c9292a1c9c2ea8f9f24361ec43638dcc80331ca41e487270baa04b428485170ab215740bf800f0d4e00ec0bd82b10eba3e7c90d80190d7e1ebc9b58437011e10245fe894d244a1542158c57d0a2e15ec28483c9292a04b432382b10206041c21c8cdf04a90ac62be855d0ab215ec14494891b8e0ac411e8da48e070d6410d460583fe181236dc04128d204b2345c28904a91946ad38380856b394c71d82411c51))) (q (q (ReplayFast.packedGroup 6 0xc1c927410bab023a9200dc0710259006600d810b003252aa096c321026604b47d04133826655f2190d02302664112171c63b2ba504b61228f26821704b400d877900360b8c2dc801b025a042c00d8779025904ce1238132839705140e583210df2020a187d069200a08f47d840c5950a0312176c2ed200608f47d642ed849209047b9406380c62e1a159d4c90ecd096e176838883fb21e40bf41c78eae165a0ced3b903420d641ca41858b3e16ac361415196e605440d340c586e62b4a052c351061e0672038c07112ee1b5ca478185014a1b3433880c4814b02940c289770dae523c25c80c5814e528a052c9770dae071c06280191c8e1964623803f007602942ea84f31d4a0d841dd8b33173502964bb86d702e218cc8ed80a504f219ac1fe9364814b25dc31986d70e2e196401d817100e2071c0d1948f0d9a4e541b0828d1b3e0acc2b5407192ee1b5c31987170d421adc0e380c5291e16443e080a506c216bc14681b9063e213c4b085a909a24acc7de8c4701a601c20e3c0c512ee18cc0d181c70b9a17c404185a10daa16bc0dc41c792ee09cc13a86cd038e14d40fe825a8a6b349c25f854283fb25dc13a86cd038e09cc0fe82dd85ee3e2a0fec2431f5e38447df8fc503fa39fa062c9770b621adc0628217038f041434040c592ee18cc2c881c3038e14d42d182dd018a00322d8c9770c6616442d793e30b6209d4366831f037116c69f1859112ee18cc2d8853587fa14d22d8c3f3018a1a022d7c06f0a6916a6335896110963fa20c2c1851b99168632085919f8e01bc75641e581d607922a4c131141913a65358cbc89ab09ec0a344c3a2c2226a220c013004500062e18000884b09cc0a34409807e1ee21eac34d22650cae325824e863f173c1fe42f18676008a11bd139059615248ac41198e3a1d5c39682b90baa04620c4c5d701063e7c1fa86bb129901be2ea806f02ab07147cf40c99aea08dc11a406f80de175431c80c902aa1ca401d87270c8e05f40c4941f037b19646ba41898972523c7de406f80de18e439481a312ed01be03786390e5225da037c0c9007617543198425013a06f41fe936b003205f403d947f021201bc675415589aa08dc0d18633010503262ea832b031216bc39486390cd61b3430585ed0bde1834427948f09d21c9c11a897d0a4603240aa83d529ba04220c4c727007618e42ea86a50d6e0624178809d2b190bc635b86a50b5616a401d941302fa12e47de85190a2e35d42fd8425039e09c463941898b5e16a428984d7046e062404e944285df003c04142b38a26062212dd06720463a3483b907d03fa39020e2c5b1038a44742b1855d0c5e178c06587b1007e00f40be81110c8e0acc266934904b50ace2d8911d29b2096e9e18ea4819718cc2f18111020e3bac2da81c502da0f640b8862d019618ea0e2c1110bc618cc2d0825b020e07148a586df1ae9071608885b504b603f40828107015205fc01d85e30c66135c28a823707b2071431d425b82fe00ec3178631022200642f1862d0c8e0034a4487b910a628b40099350822318c431782b304b61d3c088425b82fa096a088c111056616c42d0912b1ead04463178631056615ec40785b10b52168488e811100f60b72172c0fb02061e7a159c6310bc618b431986470b420bbc98a86df05661a2a169c2e505e10ace2f185a10dbe18cc77582b70c8e0bbc2da82d302da110415942d38c8e178c17785a10dbe16d44c2952f0c66452c1698d7485df1d3c2da86470c5a18bc31885a10bc618cc177880f04aa031e06380af0e95031e66f80c70e950bbe2bd857d0986337c36f948a85a70adc04b86610206041c159c3c70575031600280c50152025c326872a818b042c04b4071856616444ec84a7176501ae6ce8e86805700f477d81d72bde57b4af2819f28d20274015806b00e2009418080c5021a3c4a035cf211e4a039407e8105059a37bc13a84091dbd00ae01e85bd28d20274329874f2bca1a3c2d18efb03ae57bcaf6819f01ca0c7c7828f091e160b4c07e81051cc637b474080470056511c0358edd0eee09d43fb81c91e190b4e038802505de0c1c77f82d31d310c7e01e85bd28d20274329874f2bca1a3c2d18efb03ae57bcaf6819f048e3cec7a4831f00e2009417783071e323a7c169c2d3216d0c7e12380e501fa04147378df9081207f418f82751ea11a3e7958f53048e3c3a334c6d91d49194601d94128c9f0e1c39845e58946128427245c185023ba21e4c5bf0c5207ec2f383c90f41165601980990d8d157e13d82790329152e2a590b1215e1a2481f454ba16641143428693208d1526286931a8a8700fc32c416382c6004a1e2c0ad07560afa0b1c12d02c61b7c00d80190cd1058e00c85a1025a006c9ff94ab084a058a18fcee7048e3b72111c2232b0235246a782431aa9010637386e90105006e020812d0db6006c2a18335007a0274940865280371b6c020809d078a04b400d831f0b820cd22a1d2810dad0d8e392856a814b15a42ae856306c602921c9d02907261a4c344908a87270e4c844451da22e2dcc34287611dad131e31483ec8313144426a818883eb393465c41e9a22e07d40f444558dda4b02204c049082600acade806a87271a348464069a9ca152c034432b89a24f1a06ec0dd09a50c76815907885db0cec3de42eb875a1792172c2e51d66) (ReplayFast.packedGroup 6 0x6418e4465803211921c7c019071d0e2600c8388910700647554881803241e217ac01905e90e3600c838c8aa700642a9439180320e4214bc019052d21fe00c8b2a8b9300642e440638032018a43dc01918fd21e600c8ea6905f00644174875803233aa439c0191d7121c600c8e6c90db0064637486980325122433c0191a11218e00c88ec90bf006452f485d8032217a0b0c01902c1216e00c95e08e8b00643a248578032250a42ac0191739214600c88a89097006446648498032254a422c0191295081e00c8206906700644414827803221fa40bc0191101204e00c8c4a901f006448547ef803232fa3f6c019172d1f9600c8cb48faf006459b47d5803232f23e0c019187d1ef600c8cba8f3f006465c478b803224fa3c3c01914391de600c8a188eef006450947678032331a3b2c01919811d8600c8cc88e8f0064559473b80322e62393c01916711c7600c8a148e33006462046f98032330a36dc01919a11b6600c8c7a8d8f006455a46c38032310a353c01919951a8600c8cce8d1f00644a3468b80322e7a336c01915e519ae00c8b9a8ca700645d0464d80322e8a323c019156118e600c8aba8c63006455b462f80322a4a316c0191579188e00c8a688c3f006464045ef803231e22f6c0191549178e00c8c7c8b9f006448e45c380321d9a2dec01912ad16e600c8b408b6b006459e45a980322c722c8c0191675162600c8b428a8f006452a43b580320ed22a1c01919b913d600c8c488997006466a44c18032335a25cc0191889122e0bf939502da05c4899402ba8d20cd401585ea824f049c79c8685104d119e21d801286533d3c7a3840f1e7d02260448012853b544415c87570baa122a118ccfb0d7633a2021d0190e8e408a009c013053a010c2d44013801e0f5c00942098ca24a020a6d2670299046605b819680870a74193829d00860cf462840a184120462021c0430027004c2c88cfc80870a742da8043256e472c050823109e9010e00c92b72396010c19490e30cae4adc14e854319ce127c24288011046455c04b4329a3960a741d784671692321c1bd832888cf006495b91cb00870a7402184670b110ca62608f1e8463472c3888329169208c451343298e22472c2a1868311461f3431083290972132c30084931e8113d600c8a570e222b1402189ad0463030427a40a18032472c050823114ae151c38885430d0616e44d644f58f9a12e2118c4f52396150c2de8a27245a08c471c45bd8e221a0c2dcc4ab1cd61f3426544f59cce130614e8375012d119e072854309ea432c26086e50ffa43d414e834726ea493457a40a18032472c23380a114ae26b42a3c043158902862a18547014216e4865922d136116e62a38543014208c63fe90f50ff6449414e89c52a2a28249168171073e26c2050c0190dfa150c02182312502025c07d80a128d1151e14e85430a8e432c3fd9125098254542dc8c868a8f540c67844f5938a22b46978b4488cf150c25585bd0fc6201ca43934d09ea151c233950d097116f62a184ab053a0a945d545b982e220ca118c115024a482c5a24013803208c4009854284630a7411885b582963412118c29d067a2b1414e833d046216d4643896528ca140c67845b581aa0a7419e8b4887770a6c1dd4231853a16d411883a7801e0e9a2dac019002516c624f80688027004c682829c8883006400384408b230cf414ec0190b2232ac658829d25a23dea2c8c019196216c42a190cb0ffa43d48f4829d022a4e5a14ec5b9053a431414e85b9026200642d885430b6a284465394df0ffa1f442b784cd195e0a7459a866d19de12e44f7844324c10a7600c8b35196616c42a185910b6a4fdc0348c3d195e16e45088ca70ade537c3fe88010b1a1f44411866d053a33bc30f84b911d6548a2c8c5b90b6a16422dcc019166a16c42a18c770b7232cc8f3856f194d16e600c8c770b6a284459a85b10a8624ec38883d7195e32c429884f9187a34ac3e6865708da12e22dac019166a010c65845b18032004c5578343196113065a495a3144d08c6260833d04622d222d7c349004508c611885a9867a33e2118c0190e6a0abc2a1876723b652ac2ea81710b524824673849f00d231441d082308b53003c19e83271a0a289c62882a5044a06147658cf106ea13c2260d0c50981035e97c92db272e035c1c045a18c720cd22c8d281007605c4002915d29e20e84a34898326be1e6a260c33d098116261a48a568983150c67e89650b122d241c185910b42289c6978fcf19e2149c8658c2f26621fec32b8c5129fa02dc1d084c106ea3c7a2d0c5a10ff653f44228f37016e195c6288ac306722eb22d0d4df19cd16262c48591803244522c4d5ab064e31422a1c019195a0cf467b453581660f3a279c58925f112e600c8ca9067a33b2247c6b50d6e419c720841120e1065e0b58196858f0d6c16342158ba608521a9c17106a507d600c81f509423bb223bc01912fd0eee1ba8eca872b00645c1833d16f10c4600c831086c302b407080b309a507269db81c8855f0abc1bd8383067a3292157c0191a0e0e0c1bf83770e2e0e5463a8c330b4a0d8442f8293053615bc5e78d3903860abc1648d2519fa123ca1886570ff62b0c3ec8bd2872b00640218c3286c30dd400c8623000a3c02190c16b02fe11dc01d84d28267048c08e80ad01b255441c0412d8fe2)) (q (ReplayFast.packedGroup 6 0x3ca2089c23b022507267178e171c76388c2df823b098d066e0099139098a0aa4167845f0c4a21843038e2f1c46197c3da823b0f41060e31285bf0ed2066a07ec00501fa0a74016821722720b2404b41138b7e0fb207ec005053a00443df803f013203f43a7819f0bbe1b2c89c82cb0a7a10fc5ff851f080605b40908113082e1b5433240fd800a00443df821700e6135436540f98bce077c9e240938946125c5d840858b861c443984073805a0a6c31d80111e023b340398c0b039237bc40c80290d760a5c1288eef010a3c942e292830f221e5c3cc87f50fee066c76f82811e521a34a2e897b21bd0216016829b1e0200440398def10321aec14b82511dde02cc0e4863b1d9a49ec79081990f22405ca398f290a9a3b7a039c02d05363c046aa801100e61ad40428e6701d6565479140858d6a00cc18e956280e7021401680730026024c16a816310f9021601680731e4218ec7668f250b8a0a6c78081f1081a021405683e503321e5c3fb945d1e5203e439484da81f31a8c6ab8d55005a03e43f587252b0103e679192d50619021614d8e47031101ce79280330c763b3414d8f010022349c4488e47081a10ac7778f231c6a223c0758edf1cce06842819562805b044404b80fd0312068c15d833505a2044404b80fd03120d8c0d182bb066a3b3478081f1020a38d479180cf01f2018479082d50026443c042807303060e5c016868a8577025c0578efa83130b8c77540fd8222025c07e8eeb0c76313a07ec11106c6025c05780fd1df60dfa07ec1a3012e02a405786330dae35546ab82bb0d7603f486c94a303121fac16642bb853a0aec693437f866a025a1b1c0970c963bac19a86b50b9a14ba0e4c63b08d251cc0f74111820e3c8c07d8e67020637bc04b800503921eac76681111e4e313c131825d1e523b7c312868710d5072604b81031bde03ec7338047020e3c8c072829d1e4a1874149841511f63b34793826303ee00a40e48f288663025c0658f9e822304443ae431da96615143d6803328e21854392840b26f10a6e10382568527175c04b81111f3d07c676681f11e49060e04280730c763cb408180f9020a018404b80cf221e0a6c1498f231d9a3bac0d1839729263c84178802d8062172c733840d0d461ad4a748f291e4a51742308183102229bc57c8bbd177615c40168f8285ab3c8c790840f1e490b46693889100e60e5a118c48f04610b3e71f9065082641d2154ce171fa6104c7ea429d887633a40094235a2560b2a064c1470aae0d8a03dc16310e901be391831c802301ec008806f019204c409140c980de004432a801102e205fc9af80110e2e1694037c01102e205fc01d80c900de1dbc3ed935e80df00440b880c902fe01bc2d040c9802205c40bf803b0e2e476c87282350d7a196433980c8846b00448ed82350b860ea40084235802205c40bf871723b6216c11a84d109ae058c9a840d1a1961ff43e880d08247476c3cd85c281a312643f883dd0dba0b3a008c123053a034403d800f00220b443bc87770a060aa44d8887f0fe2004a154c17f26160aa41ad4011801e0b44008829d01a204944d886e5022a01ec3bc937521ea1ff43bb852b05aa49fc369839107a61c7218ed3c31f790b66af2873082470b54388829d01a2003c2058123027a38549ca82d5053a0344388819f007a102a03dc01105aa160c984807b109a074c42c429d8022052c1a4888280f701ec14e42d587120b4619e8010856301e4009425b822a1dc400941bd87fe004a0c2c00f07ad054e2a0801280f701ec1d78880827f567c00940118f0e004403dc16305610046523813f139e01ec52580111f362832008c31d0022163203dc01100f61bd4524413f90ca225427980d0802301ec52488650f0e04fc46583d7030a28340b8871702a6280c1d0914305aa2254068813d0022123430986c108c9054e3c38153066203420a9c185141a219403d8a49027e0f5c5258291148e45cc4e78f370ff6432c4d884d128361e8c0a9803f03790616432807b14921e1c1eb8a4b030a280c198923d01a2210c2799179239e273a0c2c86500f629241eb8a4b148e225406894f91f36273a09fc07b14921e1c12d8a0d027e0df41bc8a4b25ce280a09fca470f0e06140688533027e11bc2b78a3284b7061403d8a49218a096a0c2c18514060c9c3c34185827e0614506855100f629243c3858525ce292a0c2c07b1492291c3c390c52b56292c76589ce827f0dd43c3407b91321a0c03d8a47113a1fec8928185027e0b441bf89ce85a3280c03d886521a6035c16c8a0d05a20a242648f1686ff280c3c391cf0a9106165238683113a201c3dd807b0f0e0a6ca85878706ee48fc4e7837f1406228c19c89e0827f1a0c03d83b1139e04fc0c2858d141906160b2878706f6291c519856f100653ca09fca490f0e0a8445189e080f7292c2e18a47149221943c3889501a204fc51d80d7139e01ec4d8894d241a1ba41dd82c3030a28cc2d88a0280f7291c525889501a22194524813f1476035c4e785c30ada51942939331141a280c0b891db295606142ea807a827f0e0c4e792f925a202dc09f89b08707196c3c3838327021fec44ec4851465226e249896f0ff64a3a44cc0d1112b0cec3c3424d800a0932444c541086d2216081814689d300146794019803213a2159c0190565096e00c825a863b) (q (ReplayFast.packedGroup 6 0x360658107001a0274359809f0e6203ec040858a8197003404f80810bd6162c006809d282600ec01f86b3013e1cc439580cb103e182417194d92785032e006809d0411027e00680cb013a1b5c04f81070411032e0818680813f003436b824d013a1acc12f91430bae0974319875d04c2098c0d18081005a37d421d8013013e004403280cb0b06058c732837510d9032e00681a3013a1b5c12685a30baa1acc12f91430b3e11940c1862a813f05c40578515250204341ec8c111f7a146c28b805e801b0204006809f000a040c06581c50eba0cc414985d90255032e04f8103001a020439f80cb01fa034a095c02d061e10ec09540fd861a004c89c80fc825737d400984131c4e08f47d440fd83de00b204fc00d01021aac3d780fd28260d6c04f81351e8e1c946ae40fd801a020401e8254801b041c10380fd0d7e09140068155035605f42ea85d70256058ca649350825700ec2eb84cd099213b41ff90d1025506ae07e86bf02aa17542ec81b882230b7c75240fd81fa57bc47d40fd91f6041c0d5803d01fa15fc38887b081fb579400287510566491408385c302c600349a840d3a00a4274120906881971eac39f40c781a612cc18440818102031c06580050e95032e0408013018e0044248849d02c6032cacd820c8197058c0408013018e004424e84a90f7a16bc68940c78102120c00280cb0cc203f431980a904c61acc119825d04be4a048a1810d07b2031c172859281fb03f40658081002604442e685d7020600b40d881b308223eac11e90008367088401641b1907600b2088c0cb000a0cc207ec2b70c82032e04080130196044489c86e3020603f2088c013110a00b43978411082a0d2caa582ec81fb00b408882b50366104412090008197032c05486b30e62177415b81b081f70adcab040cb8102004c08180fb013a098c01686b30e6256140e4800503bd020624180810022001408180fd01960bf207ec48301020044081830d005a03ec8878005051203f4875430d8f5657bc21d42fd9f3e1d7456d428985120dd41c6849309121e7a144c375071a1f9424f86f881030394241800501024b54144423f8946125c106cd03158e082e1a487e481030394241808105fa120c10680e504160ffc002823f0f721024137826b01c200cc6d181d90d322b4c4314081800a020410342fd890608340728005040e020417e43098cc21dd433383ff21d611ec3a687a50cfe15942eb85d511121192040c66107fe00340aa85cd0bae10ec04085951b36504a17ec4ab0946120c072820b07fe0034355823f08121654135802d20ae0e440ec8371191508fe11f857d01ca120c23d87210aca03a43d880330e5d0836130826321d5082e1ff857d040e0bf4105820d046e143c8c542fd840e082c106843a85c71b14264826104c64442168c4af00250b3e30686130162193a166c22b0529064629b86fb09bd03d606090a103221f8c1de877f01e90b262c1800710d90aee7648de701ce3972154cdfb27263c3a14ec54500250a6e2039588852f3c447a386971e9d0a560e281468493181446a854f1c1508c67a18f450d123c1a10cc41d0abd07be71382411042424a0e4c1c9082a103c70482491c9107260d982491f563eec70584ad1cf506ce7298411212d044620a840f1c92090471240fd84c623ea039c379070a19b2038c27109d500b6088807101fa07bc2ee81b300e60444231802d0f560a74083803d001a07240b1812a83df1b7c08841c9805a01cc08887ab053a041c01e819f0f5e066e1ad817e80e304442ec807082ef027c3f54111805a0444134802d0222098c0bb86ad189e17343a64177805a01cc0cd4111822205dc04e865105f9066e14e81070432081a0bbc1ef02ee01cc14e85cd00e105de76681ef005a041c0bb81550baa199c006819b0f520b7c375862a8337091403981c900e605dc01681071d3a00343d78661048a00ec01287b9013e28b42a0934f087a14440cd41ef9d9a50a479341df856e18820bbc073005a1afc35c829c818b05dc2e183c7018901ce01f81110cb201cc62741b3810a3cb20c1c3a521c6098cab74111805a0adc08840fd800a00b2039c5d700e300b40028154805b00ac01685d702aa349ca49853d09a2003c3a780710d6a01cc35d87250e52115c4dd85170136105a035c43d002500b6015806b01fa0cc42ec85cd1e5a00b414e81ef03061c9477583310b9a176436b827117ae4a0434f914281fb01ac0158231002612fc7ed80fd271e0a74a38801a80d701ac0088def10323c02035c0110056077c122806b036600ac7c081c51f3e17548108295282600ec1848eb0852b00ac6d8800b0336408a122c5cd0d6e05520efc74f005506ce35d81de81fb0a749c7864a80d70a5c072829d00d634f469f8e410d763c9c412823b007a388c04e86b30f6101ae14a80e5053a039c79680fd0d763c9c122806b03661092035c06b0bd639da14bc0e5052e039460581b327d651a20f8c1630045077e00890231c82006c07381b31d19066ea4487250f61060e07e8097005a041c01583f3066103f607e81830d8a12fc016819b042d060e07e86c503061aec19a8ecd1dbe37bc2618f24830703f40c184bb0337004c89c819a8393004c0cdcdef1e4a104c790418381fa1b140088c0b007a1aec79386af0d0617ac3dc819b081a072476f8f250306) (ReplayFast.packedGroup 6 0x35846b187830116023c095802d0bf10b7e0fd8f4880db01b415a42cf83f63c9215ac6cb003d017602e836501ed046606780b3015a04645c0412d8eb604fa07bc12d0c3e0d0c07b413f813604fa14fc2230036004a096c33b01ed01c61b980708213014404740f7863a03dc0b182de81fb19fc06340f7863a03dc096409d823a0e0429a809d021251a207bc317001e091419885832196201c3bf806101fa032c0bf803306b601dc03a84a701ee0a9414f801f1716061415a87f0825b0c7407e8327025a0cf461c4159859e007a096c317025a055c08a920b191d04b619a83170ada04f407e80cb02b204b438886fd17ea1f34649412d8b06432c3fd82af194a53b411294fd003e02dc0028c0b025a0c2a19ac317027a0564a7c8b3082b3482ca758115053a056218bc00f01fa140c19e8c9681fb173c28186d90bde03f40068335022a02cc05683c102b20c5c30f4335819617bca6f87fd21ea173c28186d923d2187a07ec5cf0a061b6412280fd06630e0403a834e81fb149c2b690cb0ffa43d407e85cf02fe00cc1ad85ef00ee0f740968f20863b2aac19e85ec862f53ac14e430f849a1ba4399430d837a11fc184c671003d0bf60de9360856b1b7415a42f1801e140a176c185003d0b96002801e85c708340de822285830b0400f42df85be2a9c19d85e285bf2cbc596892b09e50b6e0de847e85b3004ca82822081cb0394aeb408f81ca023a162c0e5110d0b0e0728d0a857f03943a4408b81ca022a15ec0e52825090607284c881c70394071420781ca2232084c0e5040d00460848010840308040084105820a0042055c0ab0021033e0678010814b090405241cb96fe072a057c0af1e45048e00681228433068c10c41138d26044a0fbc1f7079506e63db81b8806b003401a42ab801a1f22010c02105550ade00684f0856b00341f042b3801a1292156c00d0f35084e0068212852700343c04289801a195212ac00d0bed093600682c4835f02c40d74245801a02b2121c00d06ad02c600680b0847b00342dd408f881a023a11ac40d07dd08ce2068620802710fc0094223886e004a110c4390025086e1f58012841b12c400942098852004a0f8c42b002507be216801283bf108c00941c98842004a0d9c41f002506c630b80128357182c009419b87d2004a0c1c611002505562188012826f10d40094135884e004a095c433002501de03b801280ff01fc00941118a7a004a087c4030025041e2008012820700343c940fd89b20c5a07dce910b51034e007844e80f300341614071834201c2022cd2f0021007e00f807902c6154a01cc405295d008e006858c803f007c0698757008a00e401140d381a61cb4388801e81a7034c00fc01f05e1034e38880d306664ad41ce40d381a6139419d81f081a7034c00686dd1a5a213c9e189f3281604542dd83fd0e9e3ab2069c00f001a1c443e384f10cf6031a065c00d010d031e00684a5281502a6113836c813f004c25e8010813712ec00940978dba5442022c00d008a021e04b8010808b0ab400f855309ca0cf407287110302344ca6f87fb224a011465091cf2a2a0e743e69120808b003409840398eaa052c03c402b80560b2c89c853d0bbe190c0cf800d010e3594210809f229e1b9c30b860f058a020c1b484f110b6093c02285230072159c31e8743046a170a01cc19f2272021c04f914f0c2e0814307800d05961b9c2ef808309e2093c0158039008a190c42d8635050e0b2c89c853d0842190c42d85231aca08d43a240458bbe0da4321885b013601140cf839b10e9027e04385df2272067c006914f0c1e0e1c12c8730810f00e4015801b229e086c0e1887480f30bc443c4039808a177c8aa800d050900ae00d82cb227200ac29e819f001a0574985802d826e14d2015c1250595006e00d8039001a1e3c03b802b023a003c1e7402b803600e43c78077001e066a00dc01b007200b41fa85db005601e4040c7dd26d901e600d8039005a0fd42ed83ef084610bc007802b001a02b40408079004a003439890e50b463a9408782db11de0c6c14285768103006c01c802d07ea176c04090e50b4600ac9328015022100b60158039010200b40bd928b09ce021c9328015272a4a048994087801a003c03c83c4805b020400d802b0e6243940438829005a4b32043c01b0fba00ac9b64081801a025a016c0150cd1006eaec842b112221d4007853d001a02c41e8801b010e0bd200dc00f09a200b400d402b801a0964015402d8af615642ad855d0afa1b42015d1390056453c03c817b059614f40cf82be805734d489c85df287a0b2c321819f284a003439987310ab61c441c38235005617cc36585c2805714f40cf801b809e0f12006c081001a006c340400d801a51a4015801b013a082436b402b8056003441f802c805700ac040c00d28d100ae04e86b30e9e0b6200dc00d0056031c01681c500363e7c2eb85cd0e9e003404080131d02032c12180d28103031c006808101521db435992810e9e4a6c04f40d39bce104c76840c7815202043b692810d66071400d8f9f0bae17343a7800d020a088c05380c700260b5405780cb081e3c141218ed081973b541218f08815f3b4c1218f0681031d3c0068eea80371d3c0068eeb0e9e003400d86a30d761ca439280af0152068c3b692810102005415e809f814e088a040c0b907b1))))) (q (q (q (ReplayFast.packedGroup 6 0x176c1f8418b88ea09020c4c20d003d0616a5180f682bf026c00f415b803e1794255836f0f3d04fe00f85e5095625c209dc01f0bca125c15140a984aa02a41d0935e80ff228c3e0407780fe01da086c1bd089504163af813e81e3089c0a340ed826203da075d59b003d03a63b0923d0e3101de03b802481a7089c07b40af8b2601242548152813b09e40a3408b853a02240ae4031874e03da016c11109dd008609d802c8027041c00940178a961b2400f4011803e090467f849700910006089803700620124010808b002a005c0088001015e179404e86b5036d02be089838f016602b45d984ab092a007c5d886a9176e30445368595053a034a008c04903620ac400f85e5002212ac24b805500ae0a6c67f408b8042044c024808b0362007c2f284ab0f3e0cf4687408b8042044c01b8049071e022c04e833d176d02760088049006e0e3c1dc8001006212842f286b519b62f1c416818d069207bc0af8a7280430084057808b001e027414e82f4813b14d423383c52ab20b2c05c408b8166022c007809d053a4c0429a40af804200040898049006e0e3c05980ad002e02bc026807709a6336c2508a6d176d02be08780151e123544024801108ce37b41ac805508ae3b7411b8f0b03ee3b22010c0b30042005415887030021008605795fb00420b2c08883c48043044c02484670112008400f85e509561e7c066c33b15950086057846704060224afd853509ae02cc12c806d049e06b408980ad0062012401082e304460f140fa86370a3e145c08380cd27860ff416387232b010336180810d0199008626b85090a1a143c08880e90602008443a40e9a23e213c191805d06a606141c38321076902be02480af1daa3b2434b801f01e2084a057c0b32bf60874158835b0a6a0bdc0bf810d090d00c6024859701d23c440068001019603b40758dfd1ce600cc0188f4f052e02bc00f825104b21e143668efd1db6041444785c080633c440768dfd006e083ca128edb279a3cfc0cc85cb00621e543e1815b07c606c42f2415b893a129c3cf40e9831203a4002801f02b6021a074c2e5001a165c02484ab094606240c58f550d223d3c1298edb01d209a41088ee903b62eca074cdfd01d209bc7394189801a095a0adc18b04c61d42082c3f1065101260248ed305ee3c8a052c37706a2076407b4049801a094c00682591e0e0034000815b1de63d0c0248203041e3b8c7a08105079101260ad8ef3031200dc79180111bea0a0c1408f311dc6012405241899e0e00340008f231e8a09640ea806d041e08146fa8ee3077e078a0adcf23001a093c17b8ed2820b1a5451c40f1801a09440368215000102be14b86cf003d00f60d8801e8003003401b8087007a03c408282a5003e00040038bb2800300dc043803d01e20414152801f00021274057410590aa1fb48958c090cd503c601b8087007a03c442587ed181219ac281820723ee188a078c087007a129c00082a5003e02be1498188807b000401b8113019600f405680b3015e1e0c0a38105003e056c11380f7031203b4078819f19b612542508bb108d62bdc17e837b04ee3b3a0cfc11301e2336c24a84a117622bdc27482fd06f606ac13b8df11d6a3cba0c4c0f706de3c8a0adc0370226215400080cb007a1fb4a6f88070efe0e3c082801f015e051c3c180b3015a056c73580ef04f63d1413981e31dc5056e05b84d30cda030417e873a820b00040578147006e00f405980ad0196044c15281d5044e0e3c13d8279043239ac798866d0182018c33f873a815f00dc01e80010196044c31f8251015e007c15288550fda0e3c242856f1da63bcc3fe87d10dee11642238449190902be01e82510002084a01ec001019600dc08980af05320e3a000c0370c7600047938f43077e00f40898855071e021c32587ed10d201b424f8308807b18ec7a1803d010e12743f6403d8c76192c30e89108003067c01b8001007a021c325861d048e0b5201ec03d1e460efc3f68c090cd6140c311820723e900f634a849d094e124400f8bb32b362ec2000c037000200f40438105022606d47a083bf071d044e0a98592820b06d4792403d8c96091c7924001806e18ec2fe869300da00f408280870312187413a82471e423c8c76f84530001041601b863b0bfa01b4082818904ea091c13d82991e463b7c0f28e66820b093c7778ef3077e03b4075838f1bd6056c730403d806e18ec2fe806d047604140438113007a3b8c1df80ed01d60e3c6f48e5f02b7058c5fd403d815a021c01e8281002201446d6808b0f3a047418041139e463b7c07582811ccd04163148112806f00dc0eb815b031204143c641d5846222c478686951ea104160eb863b0209056e0ad8104836f50944164105820a06dc76e81ed1d8906de0f081db1d91056e01b81d70655041601b808f03ae06d2055c033027a0e6c04580aa811f00dc2f8808f03ae0a54478831f11c100464188010811f003411381d7069d00de0478f0903fe00dc6f6408f83ae546c31d808e806f546c0eb8037011e57ac12c4037aa3600dc0eb8f012a920bec787408f83ae07ec16782df048e546c0fc81e11bee3b94028803706160754082808b011e04f414e815b24e60bec7a64105806e091c082827f04ea3ccc02e8ef506a20c6c18c80ab036e03da082c10500d90c2e01b85f500da04142fa806d00a2) (ReplayFast.packedGroup 6 0x21a012c5d70ba201b200bc0810412005c04d801f0052009401c8398804b005c01280ad00520204168809b0af608240d981f1026a00ac02a802700b60a1413782630326017401f81a50a2a018c02380f702e24a043b185b70e3e23bc27d90b680c73bc479a8f331dc2536c7344047869a011a02dc02b0052009c02a8017004a020404f820903e204d43c18147042e0f9c113827b0132011e9008062804f09b404e40258052020410481f10056009401380f700aa2054136804680ab09a42e94047902a0c4c3ac826306a2075a013c025010200a410481f10056089c0a3826903d1009604080170136007c014820903e200ac28e8081041207c40158249002e00a4040809b003e0824132825d004a15842b180ff004e0dac07b83511aa90096132802b010208240f89441005600a401f8017004a02041688135057209940ce81a10af6011c0e6805506b60f1429a806f05ad01560bc8254808f0aac2e440258052009404080170136007c10481f1005600e42a5814704ea085c17a4039804a0a1417a40298102005c168857b026a00aca49825104ae02b49ff80290e52050a014c4d1019100960b180178052094401c95590e6200e4015804717c6168c2cf9559007e02041048029004a09ec0f88273042e367c13b82270452068c0478087036604d400b80b917e5005e2b487070ab6158400b848300aa13ec29187e10dda0584031820d0aaa336c2988fcf00fa20e43fd8b03250a2f0202ac5690ab6158400b80f7072a01cc1c9801f041a038c02a80590fc21c02012c029010207c401580470412016c1158217004a01c404385db057606dc6054071834601c2012c08103e200ac023820900b6559c0148229034600fc01284d7005200ac023808103e2082402d821704e22dd4ab38c990072089c11481a3036604d41fa835b032e176c2e480f10b461c042918021029205fa02dc039010e00fc052824100b61abc93b405b805200ac01c8081007e0fd42ed85a3292208a40d181b303e204d402d82710a2a1f4c053855b0e61029e18a936c80b700ac040813503e206cc0148047011e021c1138039007e52441fa859f0b46176c05280a70412005c02d82290346065c031809880b7089c0d1857f01be0a3407387531ece158427d805a81cf15fc28982e10e82042a06fc3af0fa50296040820d007200fc1fa85db29220214a0140999e0637c40738e68808f092c0144039810200ac09a81f1010e00a411582290336086c01c81a3008e09040ea8098808f020410d819b0052021c10481b303e204d4015820d045608a401c80a70456068c12880a5008e09cc02084d10bf6146437f939b2b0206e2023c0a504a2029c268822b0346037c04180470bf6146429083f8808f068c02340df834616ac020c0410e6102960028251002e08ac0d180f9014a09c406f40f98456068c13980df81be16ac1c340df810617ec37f87230fa50296002822b03460a343898083008f07441e240398346098c13d87eb00721abc9f64039848219f40b94029808e00ac0438039048219f433b84710afa020409a802909a2066c0078387008256048e84039800a0292014c02b010e011c06f8039010208240f880f9000a09a413682410cfe04042e18fd90052423c7478e450b363e9a080c02b04ae03e6a49814681bf062c08080a58d4a051a023c039011e021c24183db008e0a441428005014a02dc0da80df01e61dec3be87d1100201f45d98afd1786327c2b892c281bf021c02380050482029406f8081026a003c1e240a5810206cc0158087008e001412084810ace026605288e0808f011c0158081041207c410e802b028e524c04c920d05e902660158147010e02040f8872927d9011e0078081005604d40a39493010e0f1406f82410d7600ac0438081026a051ca4982090072011c13e83c501be09043418efd1dd23d3c76d888f1e21011e04c8147050e1dcc02b83ab23a21ca476040398056020409a83770072011c07c814705160a1c3b980ad2926015c1d581a923a103e60028285011e0ddc023808703b203dc07c81b500c601cc64a839481f3011c0438005048202040d984810aca159c12b8731014b05ec0bf404780720ddc015808f010e02040f88047028e1064605403986ee00ac0438081026a029407c82cd028e175c3528419292605dc1208b69007205ce2be83870082214c0a1c17d23a103e60528377011e021c023c285000a09bc120867f001e07640318173032a050c29a40299efa38b48078e851f9600a402380f8814b02941bb81db000a007c040820904ae07720aec02102b9077677a8ef70d0a3be20edc02b010204d40a3828b050e1dcc056949300ae0eac8e887291efa0c0c75741d783ba38040f58f76811f020410481f10056023c0f441b581c20902047c1d7010206cc043826904ce001404782410902159c0bf408f811e06d404380810366075c133826902f60904240856504ae1cc20ebc081041207c40158248811f06d40158005011d06de18282a8836b0204104802b03e207a2078cdd71b020c146e24081810e00ac0da81b70102066428380f08103020416181b50056067c05681990b46169c01f867103fa07562b3816d08b906de00281b581020afa0d8c2b70cf2031a040c0810bae06620cfc5db033300fc1f84081805600fc11a83f10bb614ec04091d0831b)) (q (ReplayFast.packedGroup 6 0x1c34014c3770101007e02b801f2836067c906401f80ae032c02894df0ffa43d43fd800d005203b41728037003e018c79b80d10db5018e06886c2803f011c007801f0ca60e7c335405781960144a6f88070efe1284006829d00ae002c0c481bd061a088405b806101dd015e065805129be1fec250800d005203b4172806300d2015c38c80370e76215c00f405781a60b94065846d2a0e195c1bb82870516015c05680e280c70a7406594df0ff61f642508761006e0124060821f0c9a005c1fb8089007a01aa028c00d005203b43f7878b05ca1f5401b93e50fda03ec3e0402985ca00a43c58503006e3f3c1ae87ed23ce4c7c03f87ee8053032ca6f87fb0fb205948928c370ade479c25082ed0ec2150c2de850300921b6ca7581888003001c06582ed000218c42a3862d0c8e15bc25091e700d2008c317401f8052034c08080630211000600380011279002e00383090009000606582e5001a002c24184a70001002e1768049003e0624005805114b22994531856f2576008a028c00701960abca7680a515b1007e065800700920bb4172800d006e002c161942f0ff60c24028801f14f202964238022803f00340e1801f2106015619e8aec80a329645328a63149a15bc95d81c3003f00a4052400b85ca003400582ed00420ee2005c04700b6040c0548070800f160c0858163000e110443640078686032c02a815f0016001c3ea80ff147e0412005c00b0196042c2c1805502be217443880f50209002e0af80cb00aa03040a38163021603ac00f805109220194728800b1d2501560a3810b000e16e429c814300aa16620a1c15f0216054c29d814282bf042c075815f000e1c9a0afc0eb02be001c3b3415f82be03ac2c181d30415057e0b1810b01d6160c52d8ea3158d051e0038163003203ac0a3858302161c9c0e98766828f042c065815f028e42840b1816682d30cdc2d4414782be058c085814702cf21ec2a341478fc6058c08581470efe032c03292e4810756cc04140fb81a600a409e80fb0211050e3eb80cb0b2215c41ee83cd09ba1b740a141618b6a056e3cf81d30995055634182be825b1a0c162401f825a007a0a8c683048100463418010827f1a0c0ad413b8d0604fa07bc683027502a605480f6829b060c00f414985c6007a082c105003d051e164801e81a3034407b4123824603da042c6830109050e0d7801e828306fc07b4007800e007a09ac80b003d04c60b4801e8217053400f410982ce007a081c0f7055a007a080c5a501ed02c6058801e81ff03dc121801e811b0d3404640fba49203da07cc34d111503c61a680fa81cf0d3443940e5869a217a06fc22d01ed032625a801e818b040c07b40b981ee0a4c00f40b58cca007a055c68302c1029e1a68140814b1ac407b40a1a1ca03da04fd4ab01ed027663280f68137198c00f40998c3203da049c68313e1023e14480f68047008c07b4081816a03da039c0a101ed01c694080f680df299c07b406d869a2072031c71f01ed016e38b80f680ab1d7c00f40518eb6007a025c66f003d011e0b880f680731a0c2e14029874203da012c3a301ed00861a683b480170134072800b01c5004e02780e4800b00940098005003e0a141008017005600a425184ab0042175c2e88bb300360542010c017004a001400f8201005212a401f802102760fd40de8111053d008601c8025004209ac05a8029000a08040258025000a00841358285008d012e07b815b1e5900e60128005003e080401484a90392005c2b28479027500a6012802104d600141428029009600e4023c615018900e600b8025004209841358047026203dc002801f04ae00e2025c047004a0084130826b000a007c00b85d70ba200e40764047804a00142e18029804a0084130826b0026005c0158fb720e23f748549087201642e43d3876b037500860148021004a001400f8201002e12a4251849709560b6c67f4029802e0122010c03f002e008423f847d05b6142c203844d046a0fc42d385db0b65008600b8e6500260094010824b051d00860108025000a007c142820105220ddc014804b0e76011c336404b805200940108013000a007c1428201002e00ac0288e791ec6012c7d886010b7203043b3404b846605540f38df48053009412f80210026005c015802900a23ed473c8f631eea17a4025916d0f4e1dac19781c080a300840128005050a005c028823302aa07cc6fa40518056005c00980210036069a014c02504020a140b183770042001400f8291005201440238a4c80a30094100828506ee0084002801f0522011c1a48b00808f3a540608ff88053058c5378349177d00860128005003e0a14100801709520b6c0b1801f092e128c3f284970946024c1a28ac6802700840128267002e001400f8201002612a416d8163027500860128267002e001400f8201002612a416d823f003d004e012825d04ca068401f8005003e0a14100801704ae004c997805102120a740aa81df007203dc324836502f20dac2b080211b6a02ac8b34021a65e068401085f88027009412b825d04ca001400f8285002e00a407b80390ba217c417f8017004a001400f826504ba095c01480f700720a14009861a80733f948408351200e401434290088027073c009829d08ed00a6012825d04ca0762013c1ab003d004e2f88012804b005c01281990002) (q (ReplayFast.packedGroup 6 0x31c31f86570049007e05b818e80230c9c19d801f005e0044565807d23fe296203ec07d256e2b4203ec07f054e008a008c02302c6003c0088b4d00fa344403f82a680fb058c00780111a1e0d1c4518cda8023058c06b8010805f315c0b18a96803f007c19e8c5a803f0cec017801f004500be2c18005005e1c44024804b8f9a038a017c02315a20014aa18ace803f160c00f800306ba00bc077923e805f160c001835d01a20df40728b528007003c90680030dd2001c15b401f80fe0014388801f241a1cc403e863f1002208c6c98024803f003c36e83df076200141ae8fcf00fa133c29389f301b61ff440088231b2600bc006807f000a009406685c700960f8c005801f11462eda025c5730f86206c322870f0c4e1fcc0b2804a817305941bd80b881df0ddc068400182aa0002075c12d0001038e0a88000815f02bc00040118022000206fc89b00010216042800081ab049c00040d3890a0002068c2250001019e0338000819b1a7400040c9829e0002062c7c50001030627c8000817f277c00040bb89ee000205cc505000102ae0558000816b43f400040b1830e0002056c9ed0001029e3708000814b333400040a389c20002049c0930001026ea7d800081333afc000408fa30a0002045d4070001020e9b9800081034d34000407f854a0002037c2a1000101ae32d800080c71a4c00040578936000202ac49f000101462518000807312ac00040258d36000200fc6030001002e2ff8000800f00e400040058002120c25584a90946044c002829d000e2b2a002c001094612ac254848302261e7c0078005027e35540668001094612ac3cf84a901ee06f406b8b4d16da3444193910d18ad001600084a3095612a4241811301ee06f40078005000e2b2c122829f00e23e4c08e80770441001e00084a3095612a4241811306761e7a002c001090612ac251912b02761e7c28180cc8003007c0058001000e00143eb812f05da1fbc3ea836724e2008c3e0401f803e001c2b7800b000a0bb401285b900a2150a005c0070002002c36e91810016015437486e7001a003c000814b10ea0bd41d680310386042411580a7039501560028001007b0d0c350403782420372013c3430995001e0038005099600961a180008017002c05887310e2a1c4c006800701960b043c18159003e009417780b502620ad409a82c3020d009600681ad0bc2006c64c401f8002052c43a400b8002052c17a40058676000600280cb003e002c14e84a700024be4003804901c20b0a005c01f0a4a009c00280cb004a18e456784a127e61fec8d1800b247a2a8419c803714ed0096002801f0a4a032c19e864709424fcc3fe87d10ff6468c2b78817004e1bbc006800100161c3407392a90e6e0ddcace87470232111432e90c308b6171c4339152803f000406a800d001e009c00280010196007c01286470c7215bc25085310dde161c3ff87f9007a1b7437486e70e0a0bd443a85fd028a0b0405a83ad03860bac2ce403d800a0094323856f0c7214c406584a10b0e1fec8d180270e6a0004003812323de039a012c33d003e1344058800d000205ac2c082f510ea051401b80a101320614012806f0dd2028c20d80de806f00040a2800501962b3ca6f87fb2346009c386837d08aa1ce200fc027000a000400380cb1f9e1c6c00f8037159e1284018832706fa2a849e482f5028a115201bc0370ff6468c013800129a600c200fc0370ffe1fe43fe90f50ff6468c3ec80070e3602c4006800f004e001400080cb0c8e20cc41386c70c7212847ae86e50dde47a441794eb267a1c1443382f90236045c0a283db1e4e007c40687470e6e54c497d80bb0e161c2405f83fa806f001c38d81390009009e01b802705da18b201bc027000a000406592d105da217436d84a1272e4bac2a14027800203541768054800b001c0028ae5067a18c2005c0310001001606a80018002002c013800506de00f401b4005800a032c005800d01620bb479382f11f9e012c25094df0ff61ffc8d187cb06720cf445d88bf16ce2d6c580803712ba03c41be870d027a1ce4ae186ed09fe1bcca1d8809011a11cc045403785da001c01b404b867a2d4201bc057024500160078007001a00dca0d920d024a14fc62686e7016a001201ed41b005602e201bc0cb000e002c17682af29da3f3c01b86dd009600f202bc0b9223e023a01ec33d064e0c4462d8c5f007a319a025cfcf009601468f3802280973f3c01b86dd0196001c17682af29da217419e83391a4a34c45e7803d8fe2036c14e803d07b6052201bc0cb000e0bb415794ed0162003400781230e62479c389833d064e0ce407c8d2518ea2f3c0d68131070d009e000800b000e009c36e920d006e0bb40918fe106de0ba43d94037800e2d5c3728b5e804f00040058027067e0c9c0038c90804f48b400580270af2001c19280b105da008c7f082af02ca13f4386836f067a1ecc87a8f271a1e0b9c3f4845109c5009e00580071945002e003800b02c1007e2be8149031206f40a6802701360324041400b801a007c005941b0b22032c3eb84a1264e1fec8d180370b721ffc3fc852701620bb42c4870d0dde1cdca7586e524fe0be41a08705101a3c9a01bc01f0016506c17280d301620314047400b81961f5c250856f000e002c00287270cae012c22287892856162439b873d0e0e) (ReplayFast.packedGroup 6 0x35b439483051ad1004e00b800d010e0064005c00b030200fc0098161005a21c200cc0110b060062016c67f0121005e0168583002e001c01f80330e221f3443a40178022008401680550a624fcc3fe800b0ade003401981650af2004c01a862d05e601247968d6b06aa0d4400b87f31dfa3cfc22882511ea900d601f92cb004200b4298800b006a03040654035807e203c07e402d8016060401f801302c200b44384033807e004c0198035001e140ca8686da806b0bc401b80338066003c00880210016058c122815b00aa15bc41a87fd21ea0e7c93f816d022a01dc0ab40338022002c0b1815b00aa00842b788350ffa004c01a85bd0a061b6c9278033022a52b201ac0110016058c0ad8055004215bc41a87fd0e2200cc01a82f1006f008419686c2806b1c443e6803e8067004405180670dba18fc042872c804300fc00985432a1a01ec010402d82a60b4411740218016056c00684f50026150c01080ec801700fc009800b0b7202542a1400b801600fc00980330b121c4401685470f9a05a2016c00b00660034009858910a200fc19685a9006a1644022920d024a506c4d386e70dd208e4016818d0716043201ac011001600cc0b0832d0b520154052803504b649fa019c03f012a00440678051007e004c26085bd000e15bc41a80d70ffe18b4019803709a204444a68337102605141af830f00f100de00880130982033c01f85bd01ae18b402892a50db500ce00887cb0026019406480a70db5002e008803f0026160c0b1803d10e2150c2de862d019e4e5c08a803b0066002c03280830db6091401b403d8022058c98485b90a8e012c29d8153007a025c051404b8022058c01f85b910a2151c15c95110eae08bc11e86dd05a206c4051803c807f00fc0b1801300964c242a183430c59012e006803f0b06004c4389201038e054c075808680830044222805102ca48dc28080c2807f032c00880e30073014402440358b720d043364027800201f2010c011070a4bc406940138022008400980cb00a200d401c86c7004e18c405d93270a8e1fec0b591a325a6039a013c011006a004c01c86c7102e00840139397023e04541bb803b23de039c41e90f5298600cc122874709a618e405b809a804f00d400980268073004c01a80390c6201040134039807e00e40908129002600d440b80cb004202ec01485470e8e05140ba80dc807f004c01a862f007e01060098035007204840948817048a16b201fc0350042004c9448546807300d40658021002605fc0b7816b0a8e02ec318912b007e536201ac2f10022008439a80cb00a200d402093270ff6468c00787fd0fa200a405d8245001a15c40b1870d000e00e439385b9255e195c02580b303a9012e008800d02fe12dc0994039802200840658051006a010499387fb234600a401c404182c601048f781608083058c4228021097213cc94485b480731cd4010816b25f24b4c07080e8806b058c01086a7017600a42c891690ec900a6008856f088a022a013c58310d9008601081630e6a011c006805b006a01c2010c0110026003401180310c5e151c043805100d221b200cc05700020122009c027004200340438019007a004c0198343002200342dc8767018a02c402d80288027004400c8021004e00f42b8800d010e02cc2bd814b00ca08d41ee80390b7204bc0578f3f180a06446ad858f00260454376946700e100e60528010804f00440068087004200649cb8115004e00cc0328039011e1a3c1b04039801a21241b0403385a2044a013c011272e047c1bb811502d60034043805101660064122834310921a843b3818f0ae214b4222806b015a02dc9d887cf0fce1f7c22d937b108218fc36e95c30141008601380110296006438d8735000e00342b7805527e61fec3fe91a30fa2021c25b8d6f009235b40718185004205ac0bf811f06ee02f40194021802215bc8f3887a8033003c122800d016600640b583b702fd006639a80cb001a0064023805b00e2008401ac0a902450086038805b008e003489580170152034200cc00d0166032c00784d1003200842bd853b078a0164376946710f5008600880b700a2058405d80df00921c9c016812101b1006639a801901960034010800727da094c12b8035050a122c04688f0804300640658735001e1344006857b0a7644ac9ff83c5002e0344a6c87290e4605f4036856b02ee00e401084fb039a0a6c066805e8073005400680b3001e091402e822b04962f2402040198e6a003c00d80cb09a200340a580190af614ec89593ff299253641e2804f0e521c8c0be804d00a600e4075883700821bfc43a403982960ac417a40198022003c00c801b00c20144006800702c215bc85f86f10ffa01246b782910fa20004016813701a212dc0be83c300c50066122800d02d605fc05981210b2a063a008c0cb00220064008878b0072140c1ae40398022058c3cf8039001a4c9c3fd87fd224a43d407287d701de1fbc38880ed25ee012402587c081df00443cf800d01764ccc02d81010f81039600881630f3e4e5c08a91e90fa9036e14e82d8802300440654033ab3a025427a923d0a85004e019801281a34724a648001022100b600080170059018e7aa8f1100c63d3a01fc017007e0af2066c0eb021d031e16e902280fb06f4071401f82d60014122817f0076007c079402fa816)))) (q (q (ReplayFast.packedGroup 4 0x2c4008823009601140b180190afe1c443e68d2b075e00bc32b8675004a4e6c31f808507aa45d200cc04f007200645b3803700b9007e065804f0102201c3bf800b007600e4593400b8096003c00f400382c6027400140078082002c0068043019603b40258007013e050412c80c68087032c00c8062801701040c0893d0076003402c818100161c440768c6d008e05943e688a31a56348466d80190092016c10080428017003402c81811fc231b401180870096002a020c00d0b06058c02c80650eae0ae4449823d038a0acc1b98067010e195c38880411ec9019e0398065801a0194025808680cb01942c181630302002c75e4065804601ea005c2a70015018e05c800a80230f34008406181aa004200ec01d0015017e1a3800a80bb02fc005405b816a002a02cc1d30021015e04c801080ab4c84008405387ba0042028c5710021013e2b78010809701fc005404980de002a023c37b0015011602a8010807f0ce4005403d8676002a01dc327001500e619e800a806f0df400540358666002a019c575001500b647380108043032c01c801080330dbc005401789ae14d2009c01100aa15bc08c400b8026011c005800d00b601c405480a080170044006863f0042002c02a853127e61ff43e8856f002600fc2be825908b6110c0c28d551a92) (ReplayFast.packedGroup 3 0x4834092802b07aa0b4a001c0030003058c00080208007005c00a80090022001414e810f0036036c110920d024a000c015916305a5006e007800b02c6006607180d700722d7a00bc1630042000414e8011002e0034007815c802f0034007811d0a690046007801125f24e5c122804d07010046008800b02c601d400f4011801a002c0b1801b28362d5c007801700322d5407180110112007e01f8afc8033006409e81630016003c025857d0042009c000812b105644341af852316c209340558b5f003a027a00cc00b02c600ec591401180a214a4029806100aa004418384dc8017007c011800f0196013c04088070efe)) (q (ReplayFast.packedGroup 2 0x7456b4003801a47bc067804b000a00040188009012a000c027800b02320ddc01d88051541002e0008877005a225a004c0030076003401891ef019e012c00088771532004c01483b31545000e8f7800100762a72000c007001a021c0058163000a003c0088017001200540018001021e006414e82d90442) (q (ReplayFast.packedGroup 1 0x2cc122930900020014269889301260a1402f886e800b000c98491ef00020014551803515d9001605b8031272e047c1bb91ef019e012c000938300ae) (ReplayFast.packedGroup 0 0x1e8007000200cc006800123de000c1b08893006a21da001c00d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30081 : (runProg 6 (evenMask 217) (s30081,get4 s30081 0) p30081).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h26 h28 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s30081 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3761,Z7613,(R u1 Z3 1)⟩,⟨Z1016,Z4845,Z1016,Z1016⟩,⟨(R u107 Z1818 107),Z5472,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2646,Z6780,Z2646,Z2646⟩⟩,⟨⟨Z183,Z4082,Z7803,Z183⟩,⟨(R u87 Z1193 87),Z4957,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2048,(R Z5714 u124 124),Z2048,Z2048⟩,⟨Z2834,(R Z7098 u94 94),Z2834,Z2834⟩⟩,⟨⟨Z389,(R Z4360 u124 124),Z389,Z389⟩,⟨(R u28 (R u26 Z1323 26) 28),(R Z5205 u124 124),(R u28 (R u26 Z1323 26) 28),(R u28 (R u26 Z1323 26) 28)⟩,⟨(R u43 Z2223 43),(R Z5819 u102 102),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3047 u124 124),(R (R (R Z7334 u16 16) u80 80) u94 94),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z724,Z4672,Z724,Z724⟩,⟨Z1579,Z5359,Z1579,Z1579⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6320,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3432,(R Z7425 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3825,(R Z7658 u94 94),(R u65 Z31 65)⟩,⟨(R Z1063 u23 23),(R Z4868 u102 102),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1866,Z5494,Z1866,Z1866⟩,⟨(R Z2679 u124 124),(R Z6805 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z4206,Z7835,(R u65 Z232 65)⟩,⟨Z1219,(R Z4999 u124 124),Z1219,Z1219⟩,⟨Z2064,(R Z5747 u124 124),Z2064,Z2064⟩,⟨Z2867,(R (R Z7186 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z492 78),Z4520,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R Z1409 u92 92),(R Z5250 u102 102),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2240 107),(R Z5844 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3151 109),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4734,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1609 87),(R Z5379 u124 124),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2507 113),(R Z6416 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3506,(R (R Z7460 u64 64) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3884,Z7682,(R u65 Z69 65)⟩,⟨Z1104,(R Z4891 u124 124),Z1104,Z1104⟩,⟨Z1889,Z5665,Z1889,Z1889⟩,⟨Z2750,(R (R Z6855 u64 64) u94 94),Z2750,Z2750⟩⟩,⟨⟨Z309,(R Z4244 u124 124),Z309,Z309⟩,⟨Z1240,Z5024,Z1240,Z1240⟩,⟨Z2095,Z5768,Z2095,Z2095⟩,⟨Z2883,(R Z7271 u64 64),Z2883,Z2883⟩⟩,⟨⟨(R u107 Z554 107),(R Z4560 u102 102),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 (R u26 Z1428 26) 28),(R Z5274 u124 124),(R u28 (R u26 Z1428 26) 28),(R u28 (R u26 Z1428 26) 28)⟩,⟨(R u107 Z2273 107),(R Z6028 u64 64),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3238,(R (R Z7383 u16 16) u80 80),Z3238,Z3238⟩⟩,⟨⟨(R Z962 u23 23),Z4773,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R (R Z1649 u16 16) u64 64),Z5402,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2524 49),(R Z6532 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,Z7484,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,Z4036,(R Z7776 u94 94),Z141⟩,⟨(R u87 Z1177 87),Z4933,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2006,Z5692,Z2006,Z2006⟩,⟨Z2815,(R (R Z7055 u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨(R u87 Z346 87),Z4328,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1306,Z5046,Z1306,Z1306⟩,⟨Z2178,(R Z5790 u102 102),Z2178,Z2178⟩,⟨(R u26 Z2950 26),(R (R Z7312 u16 16) u80 80),(R u26 Z2950 26),(R u26 Z2950 26)⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z4608,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1503,Z5306,Z1503,Z1503⟩,⟨(R u109 Z2323 109),(R (R Z6274 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u126 Z3305 126),Z7403,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u28 Z994 28),(R Z4796 u124 124),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1749,Z5453,Z1749,Z1749⟩,⟨Z2574,(R (R Z6732 u16 16) u80 80),Z2574,Z2574⟩,⟨Z3686,Z7558,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3765,Z7620,(R u65 Z19 65)⟩,⟨Z1025,Z4850,Z1025,Z1025⟩,⟨(R u107 Z1830 107),Z5476,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2652,Z6786,Z2652,Z2652⟩⟩,⟨⟨Z187,(R Z4090 u102 102),Z7808,Z187⟩,⟨(R u87 Z1197 87),Z4961,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2052,(R Z5726 u102 102),Z2052,Z2052⟩,⟨Z2844,(R Z7139 u94 94),Z2844,Z2844⟩⟩,⟨⟨(R Z404 u80 80),Z4472,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u26 Z1327 26),Z5212,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2227 107),(R (R Z5825 u102 102) u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u45 Z3117 45),(R (R Z7338 u16 16) u80 80),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z749 u16 16),Z4680,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1588,Z5364,Z1588,Z1588⟩,⟨(R (R Z2458 u16 16) u64 64),Z6334,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3462,Z7432,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,Z7662,(R u1 Z38 1)⟩,⟨(R u87 Z1071 87),Z4875,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1875,(R Z5500 u124 124),Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z6813,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4214,(R Z7841 u64 64),(R u78 (R u70 Z275 70) 78)⟩,⟨(R Z1223 u23 23),Z5008,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2068,Z5754,Z2068,Z2068⟩,⟨Z2871,Z7196,Z2871,Z2871⟩⟩,⟨⟨(R u78 Z503 78),Z4532,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u28 (R u26 Z1415 26) 28),Z5257,(R u28 (R u26 Z1415 26) 28),(R u28 (R u26 Z1415 26) 28)⟩,⟨(R u43 Z2244 43),(R Z5854 u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3195 126),(R (R (R Z7367 u16 16) u80 80) u94 94),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u26 Z894 26),Z4740,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨(R u87 Z1613 87),Z5385,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2511 113),Z6434,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3525,Z7468,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3974,(R Z7697 u94 94),(R u1 Z91 1)⟩,⟨Z1113,(R Z4898 u124 124),Z1113,Z1113⟩,⟨(R u45 Z1899 45),(R Z5669 u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2764,Z6865,Z2764,Z2764⟩⟩,⟨⟨Z331,Z4270,Z331,Z331⟩,⟨Z1246,(R Z5030 u102 102),Z1246,Z1246⟩,⟨(R Z2099 u102 102),Z5773,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2888,(R (R Z7295 u16 16) u80 80),Z2888,Z2888⟩⟩,⟨⟨Z559,Z4568,Z559,Z559⟩,⟨(R u28 Z1432 28),(R Z5282 u124 124),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u45 Z2300 45),(R (R Z6234 u16 16) u80 80),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3248,(R (R Z7388 u16 16) u80 80),Z3248,Z3248⟩⟩,⟨⟨Z970,Z4778,Z970,Z970⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),Z5411,(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2529 49),(R Z6586 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3653,Z7496,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z161,(R Z4040 u124 124),(R Z7782 u94 94),Z161⟩,⟨(R u87 Z1181 87),Z4942,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2020,Z5697,Z2020,Z2020⟩,⟨Z2819,(R (R Z7060 u16 16) u80 80),Z2819,Z2819⟩⟩,⟨⟨Z360,Z4336,Z360,Z360⟩,⟨(R u28 (R u26 Z1311 26) 28),(R Z5051 u124 124),(R u28 (R u26 Z1311 26) 28),(R u28 (R u26 Z1311 26) 28)⟩,⟨Z2197,Z5797,Z2197,Z2197⟩,⟨(R u126 Z2989 126),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u45 Z638 45),(R Z4612 u124 124),(R u45 Z638 45),(R u45 Z638 45)⟩,⟨(R Z1515 u94 94),Z5315,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2327 109),(R (R Z6286 u16 16) u80 80),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3318,(R Z7410 u64 64),Z3318,Z3318⟩⟩,⟨⟨(R u28 Z998 28),Z4803,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1771,Z5457,Z1771,Z1771⟩,⟨(R u49 Z2588 49),(R (R Z6765 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3708,Z7574,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,Z7628,(R u65 Z23 65)⟩,⟨Z1034,Z4859,Z1034,Z1034⟩,⟨Z1850,(R Z5481 u102 102),Z1850,Z1850⟩,⟨Z2666,(R Z6792 u64 64),Z2666,Z2666⟩⟩,⟨⟨Z191,Z4108,Z7818,Z191⟩,⟨Z1201,Z4991,Z1201,Z1201⟩,⟨Z2056,(R Z5731 u102 102),Z2056,Z2056⟩,⟨Z2852,Z7152,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z449 65),Z4494,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,Z5216,Z1371,Z1371⟩,⟨(R u107 Z2232 107),(R Z5831 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 (R u109 Z3134 109) 126),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4698 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1601,(R Z5370 u124 124),Z1601,Z1601⟩,⟨(R Z2482 u110 110),Z6350,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3488,Z7440,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3863,(R Z7672 u64 64),(R u1 Z45 1)⟩,⟨(R u87 Z1083 87),(R Z4879 u102 102),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1879,(R Z5507 u124 124),Z1879,Z1879⟩,⟨(R u113 Z2713 113),Z6824,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),(R Z4224 u102 102),(R Z7847 u64 64),(R u78 (R u70 Z287 70) 78)⟩,⟨(R u87 Z1230 87),(R Z5013 u102 102),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2081,(R Z5758 u124 124),Z2081,Z2081⟩,⟨Z2875,(R Z7229 u94 94),Z2875,Z2875⟩⟩,⟨⟨(R u43 Z522 43),Z4540,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 Z1419 28),(R Z5265 u124 124),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2248 43),(R Z5861 u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 (R (R Z3209 u94 94) u110 110) 126),(R (R Z7371 u16 16) u80 80),(R u126 (R (R Z3209 u94 94) u110 110) 126),(R u126 (R (R Z3209 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z931 u90 90),Z4745,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1617,(R Z5390 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2515 113),(R Z6458 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3591,Z7474,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4006,(R Z7703 u94 94),(R u65 Z117 65)⟩,⟨(R u70 Z1131 70),Z4925,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z1949,(R Z5677 u124 124),Z1949,Z1949⟩,⟨(R u126 Z2775 126),(R Z6873 u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨Z335,Z4294,Z335,Z335⟩,⟨(R u26 Z1255 26),(R Z5035 u102 102),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5778,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2895 49),(R (R Z7300 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u28 Z579 28),Z4576,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1468,(R (R Z5289 u102 102) u124 124),Z1468,Z1468⟩,⟨(R u45 Z2309 45),(R (R Z6248 u16 16) u80 80),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3262,(R (R Z7392 u16 16) u80 80),Z3262,Z3262⟩⟩,⟨⟨(R u87 Z981 87),Z4783,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1678,Z5443,Z1678,Z1678⟩,⟨(R u113 Z2551 113),Z6610,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3672,(R Z7511 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z173,Z4060,(R (R Z7786 u64 64) u94 94),Z173⟩,⟨(R u87 Z1185 87),Z4946,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2025,(R Z5702 u124 124),Z2025,Z2025⟩,⟨(R u87 Z2823 87),(R (R Z7066 u16 16) u80 80),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R Z376 u6 6),Z4344,(R Z376 u6 6),(R Z376 u6 6)⟩,⟨(R u26 Z1315 26),Z5196,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2204 u110 110),(R Z5804 u124 124),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨(R u43 Z3009 43),(R (R Z7324 u16 16) u80 80),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4630 u102 102),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1521,Z5322,Z1521,Z1521⟩,⟨(R u45 Z2334 45),Z6296,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3337,Z7415,Z3337,Z3337⟩⟩,⟨⟨Z1002,Z4808,Z1002,Z1002⟩,⟨(R Z1780 u102 102),Z5463,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2605 113),(R (R Z6771 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3718,Z7584,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3811,(R Z7652 u94 94),(R u65 Z27 65)⟩,⟨(R Z1039 u92 92),Z4863,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1859,(R Z5487 u102 102),Z1859,Z1859⟩,⟨(R Z2675 u124 124),Z6798,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4120,(R Z7826 u64 64),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1215,Z4995,Z1215,Z1215⟩,⟨Z2060,Z5742,Z2060,Z2060⟩,⟨(R Z2861 u64 64),(R (R Z7176 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4504 u124 124),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1400,Z5221,Z1400,Z1400⟩,⟨(R u107 Z2236 107),Z5838,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3143 109),(R (R Z7349 u16 16) u80 80),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4712 u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1605,Z5375,Z1605,Z1605⟩,⟨(R Z2486 u80 80),Z6402,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3498,(R Z7455 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3880,Z7676,(R u65 Z65 65)⟩,⟨Z1097,Z4885,Z1097,Z1097⟩,⟨Z1885,(R Z5660 u124 124),Z1885,Z1885⟩,⟨(R u113 Z2720 113),(R Z6850 u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z302,Z4240,Z302,Z302⟩,⟨(R u87 Z1234 87),Z5017,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2085,(R Z5763 u102 102),Z2085,Z2085⟩,⟨Z2879,(R Z7257 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u107 Z545 107),Z4552,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u28 (R u26 Z1424 26) 28),Z5270,(R u28 (R u26 Z1424 26) 28),(R u28 (R u26 Z1424 26) 28)⟩,⟨(R u43 Z2252 43),(R Z5870 u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z3234 u64 64),(R (R Z7377 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z957 u23 23),Z4750,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u28 Z1626 28),(R Z5396 u102 102),(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨(R u113 Z2519 113),Z6480,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3618,Z7479,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4018 u102 102),(R Z7732 u64 64),(R u65 Z127 65)⟩,⟨(R u70 Z1140 70),(R Z4929 u102 102),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z1966 u6 6),(R Z5683 u102 102),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2792,(R Z6880 u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u87 Z342 87),Z4324,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1301 u90 90),Z5041,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2155,(R Z5783 u124 124),Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z613 u80 80),Z4588,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1477,Z5299,Z1477,Z1477⟩,⟨(R u109 Z2319 109),(R (R Z6262 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u126 Z3294 126),(R (R (R Z7397 u16 16) u64 64) u80 80),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z990,(R Z4791 u102 102),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5447,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2555 113),(R Z6652 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3680,(R Z7545 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z177,Z4076,(R Z7791 u94 94),Z177⟩,⟨(R u87 Z1189 87),Z4951,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2043,(R Z5709 u102 102),Z2043,Z2043⟩,⟨Z2830,Z7076,Z2830,Z2830⟩⟩,⟨⟨(R u70 Z380 70),Z4352,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u28 (R u26 Z1319 26) 28),Z5201,(R u28 (R u26 Z1319 26) 28),(R u28 (R u26 Z1319 26) 28)⟩,⟨(R u43 Z2214 43),(R Z5811 u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),(R (R Z7329 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4648 u102 102),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1573,Z5353,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6304,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3392,Z7419,Z3392,Z3392⟩⟩,⟨⟨(R u28 Z1006 28),Z4838,(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u43 Z1789 43),Z5467,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2617 113),(R (R Z6775 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3756,(R Z7601 u94 94),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3762,Z7614,(R u1 Z4 1)⟩,⟨Z1018,(R Z4846 u124 124),Z1018,Z1018⟩,⟨(R u107 Z1819 107),(R Z5473 u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2647,Z6781,Z2647,Z2647⟩⟩,⟨⟨Z184,Z4083,Z7804,Z184⟩,⟨(R u87 Z1194 87),(R Z4958 u102 102),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2049,Z5716,Z2049,Z2049⟩,⟨Z2840,Z7103,Z2840,Z2840⟩⟩,⟨⟨(R u70 Z391 70),Z4366,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨(R u26 Z1324 26),Z5207,(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨(R u43 Z2224 43),(R (R Z5820 u102 102) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u28 Z3067 28),(R (R Z7335 u16 16) u80 80),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R Z746 u16 16),Z4674,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1582,(R Z5360 u124 124),Z1582,Z1582⟩,⟨Z2435,Z6326,Z2435,Z2435⟩,⟨Z3433,Z7428,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R (R Z7659 u64 64) u94 94),(R u65 Z32 65)⟩,⟨(R Z1064 u23 23),Z4871,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1867,Z5495,Z1867,Z1867⟩,⟨(R Z2680 u124 124),(R Z6809 u94 94),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4208,Z7837,(R u65 Z233 65)⟩,⟨Z1220,Z5001,Z1220,Z1220⟩,⟨Z2065,Z5749,Z2065,Z2065⟩,⟨Z2868,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z496 78),(R Z4524 u102 102),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R Z1410 u92 92),Z5253,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2241 107),(R Z5847 u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u126 Z3185 126),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4735,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1610,Z5381,Z1610,Z1610⟩,⟨(R u113 Z2508 113),Z6422,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3517,Z7463,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3885,Z7683,(R u65 Z70 65)⟩,⟨Z1106,Z4893,Z1106,Z1106⟩,⟨Z1890,Z5666,Z1890,Z1890⟩,⟨(R Z2756 u62 62),Z6858,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z328,Z4250,Z328,Z328⟩,⟨Z1242,Z5025,Z1242,Z1242⟩,⟨(R Z2096 u102 102),Z5769,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2885,(R Z7282 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u107 Z556 107),Z4562,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 (R u26 Z1429 26) 28),Z5276,(R u28 (R u26 Z1429 26) 28),(R u28 (R u26 Z1429 26) 28)⟩,⟨(R u107 Z2275 107),(R (R Z6108 u16 16) u80 80),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3242,(R (R Z7384 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨(R u87 Z967 87),Z4774,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1660,Z5403,Z1660,Z1660⟩,⟨(R u49 Z2525 49),(R Z6570 u94 94),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3639,(R Z7485 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z158,(R Z4037 u124 124),(R Z7777 u94 94),Z158⟩,⟨(R u87 Z1178 87),(R Z4934 u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2008,Z5693,Z2008,Z2008⟩,⟨Z2816,(R (R Z7056 u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨Z348,Z4330,Z348,Z348⟩,⟨(R u28 (R u26 Z1308 26) 28),Z5047,(R u28 (R u26 Z1308 26) 28),(R u28 (R u26 Z1308 26) 28)⟩,⟨Z2179,(R Z5791 u102 102),Z2179,Z2179⟩,⟨Z2960,(R (R Z7314 u16 16) u80 80),Z2960,Z2960⟩⟩,⟨⟨Z618,(R Z4609 u124 124),Z618,Z618⟩,⟨Z1509,(R Z5307 u124 124),Z1509,Z1509⟩,⟨(R u109 Z2324 109),(R (R Z6276 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u126 Z3306 126),Z7405,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z995,Z4798,Z995,Z995⟩,⟨Z1754,Z5454,Z1754,Z1754⟩,⟨Z2575,(R Z6739 u94 94),Z2575,Z2575⟩,⟨Z3688,Z7567,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3769,(R Z7622 u64 64),(R u65 Z20 65)⟩,⟨Z1027,Z4853,Z1027,Z1027⟩,⟨Z1833,Z5477,Z1833,Z1833⟩,⟨Z2660,Z6788,Z2660,Z2660⟩⟩,⟨⟨Z188,(R Z4092 u102 102),Z7809,Z188⟩,⟨(R u87 Z1198 87),Z4962,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2053,(R Z5727 u102 102),Z2053,Z2053⟩,⟨Z2846,(R Z7141 u94 94),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),Z4474,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5213,Z1360,Z1360⟩,⟨(R u107 Z2228 107),(R Z5827 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u45 Z3119 45),(R (R Z7339 u16 16) u80 80),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z750,(R Z4684 u124 124),Z750,Z750⟩,⟨Z1591,(R Z5365 u102 102),Z1591,Z1591⟩,⟨(R (R Z2459 u16 16) u64 64),Z6336,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3464,(R Z7433 u64 64),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,Z7663,(R u1 Z39 1)⟩,⟨(R u87 Z1072 87),(R Z4876 u102 102),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1876,Z5502,Z1876,Z1876⟩,⟨(R u49 Z2694 49),Z6814,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u70 Z276 70),Z4216,(R Z7842 u64 64),(R u70 Z276 70)⟩,⟨(R Z1226 u23 23),(R Z5009 u124 124),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2069,Z5755,Z2069,Z2069⟩,⟨Z2872,Z7200,Z2872,Z2872⟩⟩,⟨⟨(R Z509 u90 90),Z4534,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u28 (R u26 Z1416 26) 28),Z5258,(R u28 (R u26 Z1416 26) 28),(R u28 (R u26 Z1416 26) 28)⟩,⟨(R u43 Z2245 43),Z5856,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 (R Z3205 u110 110) 126),(R (R (R Z7368 u16 16) u80 80) u94 94),(R u126 (R Z3205 u110 110) 126),(R u126 (R Z3205 u110 110) 126)⟩⟩,⟨⟨Z906,Z4741,Z906,Z906⟩,⟨Z1614,Z5386,Z1614,Z1614⟩,⟨(R u113 Z2512 113),Z6438,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3545,Z7469,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3976,(R Z7699 u94 94),(R u1 Z100 1)⟩,⟨(R u70 Z1124 70),(R Z4902 u124 124),(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨(R u109 Z1930 109),Z5671,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u126 Z2769 126),(R Z6868 u64 64),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u87 Z332 87),Z4272,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1247,(R Z5031 u102 102),Z1247,Z1247⟩,⟨Z2100,Z5774,Z2100,Z2100⟩,⟨Z2889,(R (R Z7296 u16 16) u80 80),Z2889,Z2889⟩⟩,⟨⟨Z565,Z4570,Z565,Z565⟩,⟨(R u28 Z1433 28),(R Z5286 u102 102),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u45 Z2301 45),(R (R Z6236 u16 16) u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3258,(R (R Z7389 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z971,Z4779,Z971,Z971⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z5412 u124 124),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u49 Z2532 49),(R Z6588 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3654,(R Z7500 u64 64),Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z164,Z4048,(R Z7783 u94 94),Z164⟩,⟨(R u87 Z1182 87),Z4943,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2021,Z5698,Z2021,Z2021⟩,⟨(R u87 Z2820 87),(R (R Z7062 u16 16) u80 80),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z363,(R Z4338 u102 102),Z363,Z363⟩,⟨(R u26 Z1312 26),Z5053,(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2201,Z5798,Z2201,Z2201⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R Z7320 u16 16) u80 80),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4620,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1516 u94 94),Z5316,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R (R Z6289 u16 16) u64 64) u80 80),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3322,Z7411,Z3322,Z3322⟩⟩,⟨⟨Z999,Z4804,Z999,Z999⟩,⟨Z1772,Z5458,Z1772,Z1772⟩,⟨(R u113 Z2602 113),(R (R Z6766 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3710,Z7576,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R Z7629 u64 64),(R u65 Z24 65)⟩,⟨(R Z1036 u92 92),(R Z4860 u102 102),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1853,(R Z5483 u102 102),Z1853,Z1853⟩,⟨Z2667,Z6793,Z2667,Z2667⟩⟩,⟨⟨Z192,(R Z4110 u124 124),Z7819,Z192⟩,⟨Z1212,Z4992,Z1212,Z1212⟩,⟨Z2057,(R Z5735 u124 124),Z2057,Z2057⟩,⟨Z2853,(R Z7162 u64 64),Z2853,Z2853⟩⟩,⟨⟨Z455,Z4496,Z455,Z455⟩,⟨Z1397,Z5217,Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R (R Z5832 u102 102) u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4700 u124 124),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1602,Z5372,Z1602,Z1602⟩,⟨(R (R Z2483 u80 80) u110 110),Z6356,(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,⟨Z3489,Z7442,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3866,Z7673,(R u70 (R u65 Z62 65) 70)⟩,⟨Z1093,(R (R Z4880 u102 102) u124 124),Z1093,Z1093⟩,⟨Z1881,Z5653,Z1881,Z1881⟩,⟨(R u113 Z2714 113),Z6825,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4228,(R Z7850 u64 64),(R u78 (R u70 Z290 70) 78)⟩,⟨(R u87 Z1231 87),Z5014,(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2082,Z5760,Z2082,Z2082⟩,⟨Z2876,Z7242,Z2876,Z2876⟩⟩,⟨⟨(R u43 Z525 43),(R Z4542 u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u28 Z1420 28),Z5267,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 Z2249 43),(R Z5863 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R (R Z7372 u16 16) u80 80),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z932,Z4746,Z932,Z932⟩,⟨(R u87 Z1618 87),(R Z5392 u102 102),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2516 113),(R Z6460 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3595,Z7475,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4008,(R (R Z7704 u64 64) u94 94),(R u65 Z118 65)⟩,⟨(R u70 Z1133 70),Z4926,(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z1955,Z5679,Z1955,Z1955⟩,⟨(R u126 Z2778 126),Z6874,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u87 Z336 87),Z4296,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1292,Z5036,Z1292,Z1292⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5779,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z7301 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4578 u124 124),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1469,(R Z5291 u102 102),Z1469,Z1469⟩,⟨(R u45 Z2310 45),(R (R Z6252 u16 16) u80 80),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3263,(R (R Z7393 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z982,Z4788,Z982,Z982⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5444,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2552 113),Z6614,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3674,(R Z7532 u94 94),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z174,Z4062,(R Z7787 u94 94),Z174⟩,⟨(R u87 Z1186 87),Z4947,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2026,Z5704,Z2026,Z2026⟩,⟨Z2827,(R (R (R Z7067 u16 16) u64 64) u80 80),Z2827,Z2827⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),Z4346,(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨(R u26 Z1316 26),Z5198,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2206 u110 110),Z5806,(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨(R u43 Z3011 43),(R (R Z7326 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4632 u102 102),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u26 Z1524 26),(R Z5324 u124 124),(R u26 Z1524 26),(R u26 Z1524 26)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6298,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3351,Z7416,Z3351,Z3351⟩⟩,⟨⟨(R u28 Z1003 28),Z4809,(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1781,Z5464,Z1781,Z1781⟩,⟨(R u113 Z2612 113),(R (R Z6772 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3719,(R Z7597 u94 94),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3816,(R Z7654 u94 94),(R u65 Z28 65)⟩,⟨(R Z1040 u92 92),Z4864,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1862,Z5488,Z1862,Z1862⟩,⟨(R Z2676 u124 124),Z6801,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4192,(R Z7831 u64 64),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1216,Z4996,Z1216,Z1216⟩,⟨Z2061,Z5743,Z2061,Z2061⟩,⟨(R Z2864 u64 64),(R (R Z7177 u16 16) u80 80),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u26 Z479 26),Z4510,(R u26 Z479 26),(R u26 Z479 26)⟩,⟨Z1401,Z5247,Z1401,Z1401⟩,⟨(R u107 Z2237 107),(R Z5840 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3145 109),(R (R Z7351 u16 16) u80 80),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4720,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1606 87),Z5376,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2495 49),Z6404,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3500,(R Z7456 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3881,Z7678,(R u70 (R u65 Z66 65) 70)⟩,⟨Z1099,(R Z4886 u124 124),Z1099,Z1099⟩,⟨Z1886,Z5662,Z1886,Z1886⟩,⟨(R u113 Z2726 113),(R Z6851 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z304,(R Z4241 u124 124),Z304,Z304⟩,⟨(R u87 Z1235 87),(R Z5018 u124 124),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2092,(R Z5764 u102 102),Z2092,Z2092⟩,⟨Z2880,(R Z7259 u94 94),Z2880,Z2880⟩⟩,⟨⟨(R u107 Z547 107),Z4554,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u28 (R u26 Z1425 26) 28),Z5271,(R u28 (R u26 Z1425 26) 28),(R u28 (R u26 Z1425 26) 28)⟩,⟨(R u107 Z2269 107),Z5978,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3235 u64 64),(R (R Z7379 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z958 u23 23),Z4768,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1627,Z5397,Z1627,Z1627⟩,⟨(R u113 Z2520 113),(R Z6490 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3619,Z7480,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4020 u102 102),(R Z7772 u94 94),(R u65 Z128 65)⟩,⟨(R Z1143 u94 94),Z4930,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1967 u6 6),(R (R Z5684 u102 102) u124 124),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2795,(R Z6882 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R u87 Z343 87),Z4325,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1302 u90 90),Z5042,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2175,Z5785,Z2175,Z2175⟩,⟨Z2942,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z4592 u102 102),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1478,(R Z5300 u124 124),Z1478,Z1478⟩,⟨(R u109 Z2320 109),(R (R Z6266 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3298,Z7398,Z3298,Z3298⟩⟩,⟨⟨(R u28 Z991 28),Z4792,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1731,Z5448,Z1731,Z1731⟩,⟨(R u113 Z2556 113),(R Z6672 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3682,Z7552,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z178,Z4078,(R (R Z7793 u64 64) u94 94),Z178⟩,⟨(R u87 Z1190 87),Z4954,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2044,Z5711,Z2044,Z2044⟩,⟨(R u87 Z2831 87),Z7077,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u70 Z382 70),Z4354,(R u70 Z382 70),(R u70 Z382 70)⟩,⟨(R u28 (R u26 Z1320 26) 28),Z5202,(R u28 (R u26 Z1320 26) 28),(R u28 (R u26 Z1320 26) 28)⟩,⟨(R u43 Z2216 43),Z5813,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3042 107),(R (R Z7330 u16 16) u80 80),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z664 109),Z4652,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1575,Z5354,Z1575,Z1575⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6314 u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3393,Z7421,Z3393,Z3393⟩⟩,⟨⟨(R u28 Z1007 28),Z4839,(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u43 Z1801 43),Z5468,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2626,(R (R Z6777 u16 16) u80 80),Z2626,Z2626⟩,⟨Z3758,(R (R Z7604 u64 64) u94 94),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7618,(R u1 Z8 1)⟩,⟨Z1019,Z4848,Z1019,Z1019⟩,⟨(R u107 Z1827 107),Z5474,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2648,(R Z6784 u94 94),Z2648,Z2648⟩⟩,⟨⟨Z185,Z4084,Z7805,Z185⟩,⟨(R u87 Z1195 87),Z4959,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2050,Z5721,Z2050,Z2050⟩,⟨Z2841,(R Z7106 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u70 Z392 70),Z4368,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨(R u26 Z1325 26),Z5210,(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨(R u43 Z2225 43),(R Z5823 u102 102),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3073 u64 64),(R (R Z7336 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4676,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1584,Z5362,Z1584,Z1584⟩,⟨(R Z2456 u64 64),Z6328,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3434,Z7429,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3830,Z7660,(R u65 Z34 65)⟩,⟨(R Z1065 u23 23),Z4872,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1873,(R Z5496 u124 124),Z1873,Z1873⟩,⟨(R u49 Z2682 49),Z6811,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z237 65),Z4210,Z7838,(R u65 Z237 65)⟩,⟨Z1221,Z5002,Z1221,Z1221⟩,⟨Z2066,(R Z5751 u124 124),Z2066,Z2066⟩,⟨Z2869,Z7191,Z2869,Z2869⟩⟩,⟨⟨(R u78 Z498 78),Z4528,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1411 u92 92),Z5254,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2242,(R Z5851 u124 124),Z2242,Z2242⟩,⟨(R u126 Z3186 126),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4736,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1611,(R Z5382 u102 102),Z1611,Z1611⟩,⟨(R u113 Z2509 113),Z6428,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3519,Z7464,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R Z7684 u64 64),(R u65 Z71 65)⟩,⟨Z1108,Z4894,Z1108,Z1108⟩,⟨(R u45 Z1892 45),Z5667,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2759 u62 62),(R Z6862 u64 64),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u87 Z329 87),Z4252,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1244,(R Z5026 u124 124),Z1244,Z1244⟩,⟨(R Z2097 u102 102),Z5770,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2886,(R (R Z7293 u16 16) u80 80),Z2886,Z2886⟩⟩,⟨⟨(R u107 Z557 107),Z4564,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1430 28),Z5279,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2277 107),(R Z6168 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3244,(R (R Z7385 u16 16) u80 80),Z3244,Z3244⟩⟩,⟨⟨(R u87 Z968 87),Z4775,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R (R (R Z1672 u80 80) u92 92) u94 94),(R Z5405 u124 124),(R (R (R Z1672 u80 80) u92 92) u94 94),(R (R (R Z1672 u80 80) u92 92) u94 94)⟩,⟨(R u49 Z2526 49),(R Z6572 u94 94),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3641,(R Z7487 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,(R Z4038 u124 124),(R Z7779 u94 94),Z159⟩,⟨(R u87 Z1179 87),Z4936,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2017,Z5694,Z2017,Z2017⟩,⟨(R u87 Z2817 87),(R (R Z7057 u16 16) u80 80),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z353,Z4332,Z353,Z353⟩,⟨(R u28 (R u26 Z1309 26) 28),(R Z5048 u124 124),(R u28 (R u26 Z1309 26) 28),(R u28 (R u26 Z1309 26) 28)⟩,⟨Z2180,(R Z5792 u102 102),Z2180,Z2180⟩,⟨(R u26 Z2962 26),(R (R Z7315 u16 16) u80 80),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4610 u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1513 u94 94),Z5309,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2325 109),(R (R Z6280 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3310,Z7406,Z3310,Z3310⟩⟩,⟨⟨Z996,Z4801,Z996,Z996⟩,⟨Z1755,Z5455,Z1755,Z1755⟩,⟨(R u49 Z2576 49),(R Z6747 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3691,(R Z7569 u94 94),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3773,Z7623,(R u65 Z21 65)⟩,⟨Z1028,(R Z4856 u124 124),Z1028,Z1028⟩,⟨Z1837,(R Z5478 u124 124),Z1837,Z1837⟩,⟨Z2661,Z6789,Z2661,Z2661⟩⟩,⟨⟨Z189,Z4096,Z7812,Z189⟩,⟨(R u87 Z1199 87),(R Z4963 u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2054,(R Z5728 u102 102),Z2054,Z2054⟩,⟨Z2847,(R (R Z7144 u64 64) u94 94),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z440 65),Z4476,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1362 28),(R Z5214 u102 102),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2229 107),(R Z5828 u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u45 Z3121 45),(R (R Z7340 u16 16) u80 80),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z767,Z4694,Z767,Z767⟩,⟨Z1599,Z5367,Z1599,Z1599⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6346 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3465,(R Z7435 u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,Z7664,(R u1 Z43 1)⟩,⟨Z1077,(R Z4877 u102 102),Z1077,Z1077⟩,⟨Z1877,(R Z5503 u124 124),Z1877,Z1877⟩,⟨(R u113 Z2708 113),(R Z6817 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4218,Z7843,(R u78 (R u70 Z281 70) 78)⟩,⟨(R u87 Z1228 87),Z5011,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2072,Z5756,Z2072,Z2072⟩,⟨Z2873,(R Z7201 u64 64),Z2873,Z2873⟩⟩,⟨⟨Z512,Z4536,Z512,Z512⟩,⟨(R u28 (R u26 Z1417 26) 28),Z5263,(R u28 (R u26 Z1417 26) 28),(R u28 (R u26 Z1417 26) 28)⟩,⟨(R u43 Z2246 43),(R Z5857 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 (R (R Z3207 u94 94) u110 110) 126),(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),(R u126 (R (R Z3207 u94 94) u110 110) 126),(R u126 (R (R Z3207 u94 94) u110 110) 126)⟩⟩,⟨⟨Z922,Z4742,Z922,Z922⟩,⟨(R u87 Z1615 87),(R Z5387 u124 124),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2513 113),Z6442,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3546,Z7470,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3982,(R Z7700 u94 94),(R u65 Z115 65)⟩,⟨Z1125,Z4921,Z1125,Z1125⟩,⟨(R u109 Z1931 109),Z5675,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u126 Z2771 126),Z6869,(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨Z333,Z4274,Z333,Z333⟩,⟨Z1253,(R Z5032 u102 102),Z1253,Z1253⟩,⟨(R Z2101 u102 102),Z5775,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2891,(R (R (R Z7298 u16 16) u80 80) u94 94),Z2891,Z2891⟩⟩,⟨⟨Z567,Z4572,Z567,Z567⟩,⟨Z1466,(R Z5287 u102 102),Z1466,Z1466⟩,⟨(R u45 Z2307 45),(R (R Z6244 u16 16) u80 80),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3260,(R (R Z7390 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u87 Z979 87),Z4780,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R (R Z1676 u80 80) u92 92),Z5414,(R (R Z1676 u80 80) u92 92),(R (R Z1676 u80 80) u92 92)⟩,⟨(R u113 Z2549 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3656,(R Z7503 u94 94),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z165,Z4056,(R Z7784 u94 94),Z165⟩,⟨(R u87 Z1183 87),(R Z4944 u102 102),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2022,(R Z5699 u124 124),Z2022,Z2022⟩,⟨Z2821,(R (R Z7063 u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨Z372,(R Z4340 u102 102),Z372,Z372⟩,⟨(R u26 Z1313 26),(R Z5055 u124 124),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨(R Z2202 u110 110),(R Z5799 u124 124),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2999,(R (R Z7321 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4626 u102 102),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1517 u94 94),Z5317,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2330 45),(R (R (R Z6290 u16 16) u64 64) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3325,Z7412,Z3325,Z3325⟩⟩,⟨⟨(R u28 Z1000 28),(R Z4805 u102 102),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨(R Z1778 u102 102),Z5459,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2603 113),(R (R Z6767 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3712,(R Z7577 u64 64),Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R Z7634 u94 94),(R u65 Z25 65)⟩,⟨(R Z1037 u92 92),Z4861,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1856,(R Z5484 u102 102),Z1856,Z1856⟩,⟨Z2670,Z6794,Z2670,Z2670⟩⟩,⟨⟨Z193,(R Z4112 u124 124),(R Z7822 u64 64),Z193⟩,⟨Z1213,Z4993,Z1213,Z1213⟩,⟨Z2058,Z5739,Z2058,Z2058⟩,⟨Z2856,(R Z7166 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z459,Z4498,Z459,Z459⟩,⟨Z1398,Z5218,Z1398,Z1398⟩,⟨(R u107 Z2234 107),(R Z5834 u102 102),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R (R Z7345 u16 16) u80 80),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z775 u80 80),Z4708,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u87 Z1603 87),Z5373,(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R (R Z2484 u80 80) u110 110),Z6384,(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,⟨Z3495,(R Z7443 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,Z7674,(R u65 Z63 65)⟩,⟨Z1095,(R Z4882 u102 102),Z1095,Z1095⟩,⟨Z1882,Z5656,Z1882,Z1882⟩,⟨(R u113 Z2718 113),(R Z6828 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4232,(R (R u70 Z296 70) u102 102),(R (R u70 Z296 70) u102 102)⟩,⟨(R u87 Z1232 87),Z5015,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2083,(R Z5761 u102 102),Z2083,Z2083⟩,⟨Z2877,Z7246,Z2877,Z2877⟩⟩,⟨⟨(R u43 Z531 43),(R Z4544 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1422 28),Z5268,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u43 Z2250 43),Z5865,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3211,(R (R Z7373 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R Z933 u90 90),Z4747,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1621,(R Z5393 u102 102),Z1621,Z1621⟩,⟨(R u113 Z2517 113),Z6476,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3613,Z7476,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4010,Z7708,(R u65 Z125 65)⟩,⟨Z1134,Z4927,Z1134,Z1134⟩,⟨Z1964,(R Z5681 u102 102),Z1964,Z1964⟩,⟨(R Z2783 u102 102),Z6875,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u87 Z340 87),(R Z4304 u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1293,Z5038,Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5780 u124 124),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z7302 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z593,(R Z4580 u124 124),Z593,Z593⟩,⟨Z1470,Z5293,Z1470,Z1470⟩,⟨(R u45 Z2311 45),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u126 Z3292 126),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z986,Z4789,Z986,Z986⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5445,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2553 113),Z6618,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3675,(R Z7534 u94 94),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z175,Z4064,(R Z7788 u94 94),Z175⟩,⟨(R u87 Z1187 87),Z4948,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2032,(R Z5706 u124 124),Z2032,Z2032⟩,⟨(R u87 Z2828 87),Z7069,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z378 u16 16),Z4348,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u26 Z1317 26),Z5199,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u43 Z2212 43),Z5807,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3018 43),(R (R Z7327 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4636 u102 102),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u26 Z1530 26),Z5326,(R u26 Z1530 26),(R u26 Z1530 26)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6300,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3357,Z7417,Z3357,Z3357⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4810 u124 124),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z1782 u102 102),(R Z5465 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2614 113),(R (R Z6773 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3733,(R Z7599 u94 94),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3817,(R Z7655 u94 94),(R u65 Z29 65)⟩,⟨(R Z1041 u92 92),(R Z4865 u124 124),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1863,Z5489,Z1863,Z1863⟩,⟨Z2677,Z6802,Z2677,Z2677⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z4194,Z7833,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1217,Z4997,Z1217,Z1217⟩,⟨Z2062,(R Z5744 u124 124),Z2062,Z2062⟩,⟨(R Z2865 u64 64),(R (R (R Z7179 u16 16) u80 80) u94 94),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u78 Z486 78),Z4514,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1407 u92 92),Z5248,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2238 107),Z5842,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3147 109),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4726 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1607 87),Z5377,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2505 49),Z6406,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3501,(R Z7457 u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3882,Z7679,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1100,Z4889,Z1100,Z1100⟩,⟨Z1887,Z5663,Z1887,Z1887⟩,⟨Z2731,(R Z6852 u94 94),Z2731,Z2731⟩⟩,⟨⟨Z305,(R Z4242 u124 124),Z305,Z305⟩,⟨(R u87 Z1236 87),Z5020,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2093,(R (R Z5765 u102 102) u124 124),Z2093,Z2093⟩,⟨Z2881,(R Z7263 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u107 Z548 107),Z4556,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u28 (R u26 Z1426 26) 28),Z5272,(R u28 (R u26 Z1426 26) 28),(R u28 (R u26 Z1426 26) 28)⟩,⟨(R u107 Z2270 107),(R Z5994 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3236 u64 64),(R (R Z7380 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z959 u23 23),Z4769,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u28 Z1630 28),Z5398,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u113 Z2521 113),(R Z6492 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3620,Z7481,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4030,(R Z7774 u94 94),(R u65 Z130 65)⟩,⟨(R u87 Z1175 87),Z4931,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨(R Z1969 u6 6),(R Z5686 u102 102),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2801,(R (R Z7053 u16 16) u80 80),Z2801,Z2801⟩⟩,⟨⟨Z344,Z4326,Z344,Z344⟩,⟨(R Z1304 u90 90),Z5043,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2176,(R Z5787 u124 124),Z2176,Z2176⟩,⟨Z2946,(R (R Z7308 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z615 u92 92),Z4600,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1489,Z5303,Z1489,Z1489⟩,⟨(R u109 Z2321 109),(R (R Z6270 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3299,Z7399,Z3299,Z3299⟩⟩,⟨⟨Z992,Z4794,Z992,Z992⟩,⟨Z1742,Z5449,Z1742,Z1742⟩,⟨(R u113 Z2557 113),(R Z6688 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3683,(R Z7556 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z181,Z4080,(R (R Z7795 u64 64) u94 94),Z181⟩,⟨(R u87 Z1191 87),Z4955,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2046,Z5712,Z2046,Z2046⟩,⟨(R u87 Z2832 87),Z7078,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u70 Z383 70),Z4356,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u28 (R u26 Z1321 26) 28),Z5203,(R u28 (R u26 Z1321 26) 28),(R u28 (R u26 Z1321 26) 28)⟩,⟨(R u43 Z2221 43),(R Z5815 u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u107 Z3044 107),(R (R (R Z7331 u16 16) u64 64) u80 80),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4656,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1576,Z5357,Z1576,Z1576⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6316 u94 94),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3395,(R Z7422 u64 64),Z3395,Z3395⟩⟩,⟨⟨Z1008,(R Z4841 u102 102),Z1008,Z1008⟩,⟨(R u43 Z1802 43),Z5469,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2628,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2628,Z2628⟩,⟨Z3759,Z7608,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3764,Z7619,(R u1 Z18 1)⟩,⟨Z1021,Z4849,Z1021,Z1021⟩,⟨(R u107 Z1828 107),Z5475,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2651,Z6785,Z2651,Z2651⟩⟩,⟨⟨Z186,Z4088,(R Z7807 u64 64),Z186⟩,⟨(R u87 Z1196 87),Z4960,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2051,(R Z5722 u124 124),Z2051,Z2051⟩,⟨Z2843,(R Z7109 u94 94),Z2843,Z2843⟩⟩,⟨⟨(R u70 Z395 70),Z4470,(R u70 Z395 70),(R u70 Z395 70)⟩,⟨(R u26 Z1326 26),Z5211,(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨(R u107 Z2226 107),(R Z5824 u102 102),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3105,(R (R Z7337 u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨(R Z748 u16 16),Z4678,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1585,Z5363,Z1585,Z1585⟩,⟨(R Z2457 u16 16),Z6332,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3460,Z7430,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,Z7661,(R u1 Z37 1)⟩,⟨(R u87 Z1070 87),(R Z4873 u124 124),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1874,Z5498,Z1874,Z1874⟩,⟨(R u49 Z2687 49),Z6812,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4212,Z7840,(R u65 Z239 65)⟩,⟨(R Z1222 u23 23),Z5007,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2067,(R Z5753 u102 102),Z2067,Z2067⟩,⟨Z2870,(R Z7193 u94 94),Z2870,Z2870⟩⟩,⟨⟨Z500,Z4530,Z500,Z500⟩,⟨(R u28 (R u26 Z1414 26) 28),(R Z5255 u124 124),(R u28 (R u26 Z1414 26) 28),(R u28 (R u26 Z1414 26) 28)⟩,⟨(R u43 Z2243 43),Z5853,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3189 126),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z883,Z4739,Z883,Z883⟩,⟨(R u87 Z1612 87),Z5383,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2510 113),Z6430,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3521,(R Z7467 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3934,(R Z7686 u64 64),(R u1 Z89 1)⟩,⟨Z1110,(R Z4895 u124 124),Z1110,Z1110⟩,⟨(R u45 Z1898 45),Z5668,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u126 Z2762 126),Z6864,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z330,Z4268,Z330,Z330⟩,⟨Z1245,(R Z5029 u102 102),Z1245,Z1245⟩,⟨(R Z2098 u102 102),(R Z5771 u124 124),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2887,(R (R Z7294 u16 16) u80 80),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z558 107),Z4566,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1431 28),Z5281,(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u45 Z2299 45),Z6182,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3246,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u87 Z969 87),(R Z4776 u102 102),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R (R Z1673 u92 92) u94 94),(R Z5409 u124 124),(R (R Z1673 u92 92) u94 94),(R (R Z1673 u92 92) u94 94)⟩,⟨(R u49 Z2528 49),(R Z6580 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3652,(R Z7488 u64 64),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z160,(R Z4039 u124 124),(R (R Z7781 u64 64) u94 94),Z160⟩,⟨(R u87 Z1180 87),Z4937,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2018,(R Z5695 u124 124),Z2018,Z2018⟩,⟨Z2818,(R (R (R Z7059 u16 16) u80 80) u94 94),Z2818,Z2818⟩⟩,⟨⟨Z359,Z4334,Z359,Z359⟩,⟨(R u28 (R u26 Z1310 26) 28),Z5050,(R u28 (R u26 Z1310 26) 28),(R u28 (R u26 Z1310 26) 28)⟩,⟨Z2195,(R (R Z5793 u102 102) u124 124),Z2195,Z2195⟩,⟨(R u126 Z2978 126),(R (R Z7316 u16 16) u80 80),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R u45 Z637 45),(R Z4611 u124 124),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R Z1514 u94 94),(R Z5311 u124 124),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2326 109),(R (R Z6284 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3315 u124 124),Z7408,(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨(R u28 Z997 28),Z4802,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1756,(R Z5456 u102 102),Z1756,Z1756⟩,⟨(R u49 Z2579 49),(R (R Z6764 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3707,Z7572,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R Z7626 u64 64),(R u65 Z22 65)⟩,⟨Z1031,Z4858,Z1031,Z1031⟩,⟨Z1849,Z5480,Z1849,Z1849⟩,⟨Z2664,Z6790,Z2664,Z2664⟩⟩,⟨⟨Z190,Z4104,(R Z7814 u64 64),Z190⟩,⟨(R u87 Z1200 87),Z4965,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2055,(R (R Z5729 u102 102) u124 124),Z2055,Z2055⟩,⟨Z2850,(R Z7151 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z446 65),Z4488,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1365 28),Z5215,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2230 107),(R (R Z5829 u102 102) u124 124),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u45 Z3125 45),(R (R Z7341 u16 16) u80 80),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z772 u80 80),Z4696,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u87 Z1600 87),Z5368,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨Z2478,(R Z6348 u64 64),Z2478,Z2478⟩,⟨Z3467,Z7438,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,Z7667,(R u1 Z44 1)⟩,⟨(R u87 Z1082 87),(R Z4878 u102 102),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1878,Z5505,Z1878,Z1878⟩,⟨(R u113 Z2712 113),(R Z6820 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),Z4220,(R Z7845 u64 64),(R u78 (R u70 Z284 70) 78)⟩,⟨(R u87 Z1229 87),Z5012,(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2080,Z5757,Z2080,Z2080⟩,⟨Z2874,(R Z7226 u64 64),Z2874,Z2874⟩⟩,⟨⟨(R u43 Z519 43),Z4538,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1418 28),Z5264,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u43 Z2247 43),Z5859,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 (R (R Z3208 u94 94) u110 110) 126),(R (R Z7370 u16 16) u80 80),(R u126 (R (R Z3208 u94 94) u110 110) 126),(R u126 (R (R Z3208 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z930 u90 90),(R Z4743 u102 102),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u87 Z1616 87),Z5389,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2514 113),(R Z6448 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3547,(R Z7473 u64 64),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3984,(R Z7701 u94 94),(R u65 Z116 65)⟩,⟨(R u70 Z1127 70),Z4922,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨(R Z1939 u102 102),Z5676,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2773,Z6870,Z2773,Z2773⟩⟩,⟨⟨(R u87 Z334 87),Z4276,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1254,(R (R Z5033 u102 102) u124 124),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5776 u124 124),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2892,(R (R Z7299 u16 16) u80 80),Z2892,Z2892⟩⟩,⟨⟨(R u28 Z573 28),Z4574,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1467,(R Z5288 u102 102),Z1467,Z1467⟩,⟨(R u45 Z2308 45),(R (R Z6246 u16 16) u80 80),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3261,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R u87 Z980 87),(R Z4781 u124 124),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R (R (R Z1677 u80 80) u92 92) u94 94),(R Z5416 u124 124),(R (R (R Z1677 u80 80) u92 92) u94 94),(R (R (R Z1677 u80 80) u92 92) u94 94)⟩,⟨(R u113 Z2550 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3671,Z7507,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z172,Z4058,(R Z7785 u94 94),Z172⟩,⟨(R u87 Z1184 87),Z4945,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2023,Z5701,Z2023,Z2023⟩,⟨(R u87 Z2822 87),(R (R Z7064 u16 16) u80 80),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z4342,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R u26 Z1314 26),Z5193,(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2203 u110 110),Z5802,(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨(R u43 Z3005 43),(R (R (R Z7323 u16 16) u80 80) u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4628 u102 102),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u26 Z1520 26),Z5321,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u45 Z2331 45),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3328,(R Z7414 u94 94),Z3328,Z3328⟩⟩,⟨⟨Z1001,Z4806,Z1001,Z1001⟩,⟨(R Z1779 u102 102),(R Z5461 u124 124),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2604 113),(R (R (R Z6770 u16 16) u80 80) u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3716,(R Z7579 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,Z7639,(R u65 Z26 65)⟩,⟨Z1038,Z4862,Z1038,Z1038⟩,⟨Z1858,(R (R Z5485 u102 102) u124 124),Z1858,Z1858⟩,⟨Z2673,(R Z6797 u94 94),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z206 1),Z4118,Z7823,(R u1 Z206 1)⟩,⟨Z1214,(R Z4994 u102 102),Z1214,Z1214⟩,⟨Z2059,(R Z5740 u124 124),Z2059,Z2059⟩,⟨Z2859,(R (R Z7173 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨(R u26 Z469 26),Z4500,(R u26 Z469 26),(R u26 Z469 26)⟩,⟨Z1399,(R Z5219 u124 124),Z1399,Z1399⟩,⟨(R u107 Z2235 107),(R (R Z5836 u102 102) u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z7347 u16 16) u80 80),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z776,(R Z4710 u124 124),Z776,Z776⟩,⟨Z1604,(R Z5374 u102 102),Z1604,Z1604⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z6400 u64 64),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,⟨Z3496,(R Z7453 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,Z7675,(R u65 Z64 65)⟩,⟨Z1096,Z4884,Z1096,Z1096⟩,⟨Z1884,Z5659,Z1884,Z1884⟩,⟨(R u113 Z2719 113),(R Z6849 u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z300,Z4236,Z300,Z300⟩,⟨(R u87 Z1233 87),Z5016,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2084,(R Z5762 u102 102),Z2084,Z2084⟩,⟨Z2878,(R Z7247 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u107 Z542 107),Z4550,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u28 Z1423 28),(R Z5269 u102 102),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u43 Z2251 43),(R Z5867 u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3232 u64 64),(R (R (R Z7376 u16 16) u64 64) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z934 u90 90),(R Z4748 u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1625,(R (R Z5394 u102 102) u124 124),Z1625,Z1625⟩,⟨(R u113 Z2518 113),Z6478,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3614,(R Z7478 u64 64),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4012,Z7721,(R u65 Z126 65)⟩,⟨(R u70 Z1137 70),Z4928,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R Z1965 u6 6),(R Z5682 u102 102),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2787,(R Z6877 u64 64),Z2787,Z2787⟩⟩,⟨⟨Z341,Z4322,Z341,Z341⟩,⟨Z1296,(R Z5039 u124 124),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5782,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7303 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4586,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1471,Z5298,Z1471,Z1471⟩,⟨(R u45 Z2312 45),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u126 Z3293 126),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z989,Z4790,Z989,Z989⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5446 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2554 113),Z6624,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3679,Z7541,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z176,Z4074,(R (R Z7790 u64 64) u94 94),Z176⟩,⟨(R u87 Z1188 87),(R Z4949 u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2038,Z5708,Z2038,Z2038⟩,⟨(R u87 Z2829 87),(R Z7073 u94 94),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),Z4350,(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨(R u28 (R u26 Z1318 26) 28),(R Z5200 u102 102),(R u28 (R u26 Z1318 26) 28),(R u28 (R u26 Z1318 26) 28)⟩,⟨(R u43 Z2213 43),(R Z5808 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),(R (R Z7328 u16 16) u80 80),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4640 u102 102) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1572,Z5352,Z1572,Z1572⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6302,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3359,Z7418,Z3359,Z3359⟩⟩,⟨⟨Z1005,Z4812,Z1005,Z1005⟩,⟨Z1784,Z5466,Z1784,Z1784⟩,⟨(R u113 Z2616 113),(R (R Z6774 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3735,(R Z7600 u94 94),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3818,(R Z7656 u94 94),(R u65 Z30 65)⟩,⟨Z1042,Z4867,Z1042,Z1042⟩,⟨Z1864,(R Z5491 u124 124),Z1864,Z1864⟩,⟨(R Z2678 u124 124),Z6803,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4196,Z7834,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1218,Z4998,Z1218,Z1218⟩,⟨Z2063,Z5746,Z2063,Z2063⟩,⟨(R Z2866 u64 64),(R (R Z7184 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z489,Z4516,Z489,Z489⟩,⟨(R Z1408 u92 92),Z5249,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2239 107),Z5843,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3150 109),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4728 u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1608,Z5378,Z1608,Z1608⟩,⟨(R u113 Z2506 113),(R Z6414 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3505,(R Z7459 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3883,(R Z7681 u64 64),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1102,Z4890,Z1102,Z1102⟩,⟨Z1888,(R Z5664 u102 102),Z1888,Z1888⟩,⟨Z2734,(R Z6853 u94 94),Z2734,Z2734⟩⟩,⟨⟨Z307,(R Z4243 u124 124),Z307,Z307⟩,⟨(R u87 Z1237 87),(R Z5021 u102 102),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2094,(R Z5767 u102 102),Z2094,Z2094⟩,⟨Z2882,(R (R Z7264 u64 64) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z551 107),(R Z4558 u102 102),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 (R u26 Z1427 26) 28),Z5273,(R u28 (R u26 Z1427 26) 28),(R u28 (R u26 Z1427 26) 28)⟩,⟨(R u107 Z2272 107),(R Z5996 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3237,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3237,Z3237⟩⟩,⟨⟨Z960,Z4772,Z960,Z960⟩,⟨(R u28 Z1636 28),(R Z5400 u124 124),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u49 Z2523 49),Z6502,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,(R Z7482 u64 64),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z139,Z4032,(R (R Z7775 u64 64) u94 94),Z139⟩,⟨(R u87 Z1176 87),Z4932,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1996,(R Z5690 u124 124),Z1996,Z1996⟩,⟨(R Z2810 u23 23),(R (R Z7054 u16 16) u80 80),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u87 Z345 87),Z4327,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1305 u90 90),(R Z5044 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2177,(R Z5789 u102 102),Z2177,Z2177⟩,⟨Z2949,(R (R (R Z7311 u16 16) u80 80) u94 94),Z2949,Z2949⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4604,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1492,(R Z5304 u124 124),Z1492,Z1492⟩,⟨(R u109 Z2322 109),(R (R Z6272 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u126 Z3304 126),(R Z7402 u94 94),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z993,Z4795,Z993,Z993⟩,⟨Z1748,(R Z5451 u124 124),Z1748,Z1748⟩,⟨(R u113 Z2558 113),(R Z6708 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3684,Z7557,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z182,Z4081,(R (R Z7796 u64 64) u94 94),Z182⟩,⟨(R u87 Z1192 87),Z4956,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2047,Z5713,Z2047,Z2047⟩,⟨(R u87 Z2833 87),(R Z7081 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z386,(R Z4358 u124 124),Z386,Z386⟩,⟨(R u28 (R u26 Z1322 26) 28),Z5204,(R u28 (R u26 Z1322 26) 28),(R u28 (R u26 Z1322 26) 28)⟩,⟨(R u43 Z2222 43),(R Z5818 u102 102),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3045 107),(R (R Z7332 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z4664 u124 124),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨Z1578,Z5358,Z1578,Z1578⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6318,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3399,Z7423,Z3399,Z3399⟩⟩,⟨⟨(R u28 Z1009 28),Z4843,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u107 Z1815 107),(R Z5470 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2645,Z6779,Z2645,Z2645⟩,⟨Z3760,Z7612,Z3760,Z3760⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30081 ok30081)

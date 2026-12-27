import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s32811 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 90117) (lf 90117)) (node (lf 1892519) (lf 9371954874934276915216) (lf 1892519) (lf 1892519)) (node (lf 61028331806735) (lf 1004410478975811604) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943787) (lf 1062963868517138480) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731907719) (lf 3187075) (lf 9731907719) (lf 9731907719)) (node (lf 92487031319405306755432466) (lf 900825490133680192) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 696403) (lf 1098994318964588586) (lf 696403) (lf 696403)) (lf 132507192107217)) (node (node (lf 7600770206283894702214) (lf 131952938975299) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4362592287) (lf 7600923351756606799930) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 7674701293364533772296) (lf 1728667) (lf 1728667)) (lf 140754267570396)) (node (node (lf 253979) (lf 954875284275494988) (lf 253979) (lf 253979)) (node (lf 1646665) (lf 8855446078252865290324) (lf 1646665) (lf 1646665)) (node (lf 1597603) (lf 1153025968144105492) (lf 1597603) (lf 1597603)) (lf 3391773))) (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 127555698196616) (lf 7822230222052832739358) (lf 127555698196616) (lf 127555698196616)) (node (lf 53331750412365) (lf 116012436684880) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057627309) (lf 1071986466035187820) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11476770955) (lf 837748699420712976) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 1080976072298594380) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 1004410480989077554) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16443662515)) (node (node (lf 88520417992845) (lf 1080962874132160564) (lf 88520417992845) (lf 88520417992845)) (node (lf 17114325151) (lf 8265096210403906191418) (lf 17114325151) (lf 17114325151)) (node (lf 1810645) (lf 1153002877862707212) (lf 1810645) (lf 1810645)) (lf 9445881518900173848766)) (node (node (lf 1288081174635470862) (lf 6862900443329807499280) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 128106595147973) (lf 950373879711924232) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 114359947362352) (lf 16443613413) (lf 16443613413)) (lf 3162407))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 95119165653132) (lf 8265006123018195828766) (lf 95119165653132) (lf 95119165653132)) (node (lf 53331750363153) (lf 122607895871524) (lf 53331750363153) (lf 53331750363153)) (lf 140203907735787)) (node (node (lf 112711552835723) (lf 810737553727979550) (lf 112711552835723) (lf 112711552835723)) (node (lf 4228276263) (lf 8855274923874838855732) (lf 4228276263) (lf 4228276263)) (node (lf 2023647) (lf 1062972121565462608) (lf 2023647) (lf 2023647)) (lf 16443416757)) (node (node (lf 10109185075051814354963) (lf 1008908582051905594) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 1614019) (lf 9371864829330008408128) (lf 1614019) (lf 1614019)) (node (lf 123709890896033) (lf 87970460073998) (lf 123709890896033) (lf 123709890896033)) (lf 3219847)) (node (node (lf 123708011454609) (lf 6862999522521609830416) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302214667) (lf 122604942131212) (lf 5302214667) (lf 5302214667)) (node (lf 15638257863) (lf 1062963872007028816) (lf 15638257863) (lf 15638257863)) (lf 3227955))) (node (node (node (lf 4765048839) (lf 3408241) (lf 4765048839) (lf 4765048839)) (node (lf 104465014505614) (lf 864790096044884020) (lf 104465014505614) (lf 104465014505614)) (node (lf 132505178579145) (lf 116009885630506) (lf 132505178579145) (lf 132505178579145)) (lf 1974385)) (node (node (lf 9961376916589078724614) (lf 1144001175226966046) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 105015911276699) (lf 7822338320538517733428) (lf 105015911276699) (lf 105015911276699)) (node (lf 1007699) (lf 720654014831771656) (lf 1007699) (lf 1007699)) (lf 2056435)) (node (node (lf 117110136283269) (lf 954868679756505152) (lf 117110136283269) (lf 117110136283269)) (node (lf 125907571875973) (lf 8855365006862502707272) (lf 125907571875973) (lf 125907571875973)) (node (lf 942187) (lf 882793497827508244) (lf 942187) (lf 942187)) (lf 3293453)) (node (node (lf 1315079680977813508) (lf 7379562399781945344016) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 100344827939107644646129676) (lf 1004396184921784334) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145189) (lf 140749837729828) (lf 16175145189) (lf 16175145189)) (lf 3473729)))) (node (node (node (node (lf 548871) (lf 3359055) (lf 548871) (lf 548871)) (node (lf 15637733541) (lf 900814494077878302) (lf 15637733541) (lf 15637733541)) (node (lf 100949364644900102929432590) (lf 122606687879206) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 1071986461069115440) (lf 1941613) (lf 1941613))) (node (node (lf 110510650499205) (lf 3383707) (lf 110510650499205) (lf 110510650499205)) (node (lf 1089973376486105250) (lf 1008911881190768704) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1728707) (lf 14966784048) (lf 1728707) (lf 1728707)) (lf 141303419347177)) (node (node (lf 44531361898509) (lf 878304193998700596) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341883) (lf 9371810782835944980538) (lf 8523341883) (lf 8523341883)) (node (lf 9224371956932425629850) (lf 8707800026287440527368) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089087)) (node (node (lf 3959676955) (lf 954876383787122766) (lf 3959676955) (lf 3959676955)) (node (lf 44535120453641) (lf 116009886015530) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852597349) (lf 8781587009179482718228) (lf 7852597349) (lf 7852597349)) (lf 3359007))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1342130965958639626) (lf 7084387480700872769566) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 62127843434569) (lf 127557510103144) (lf 62127843434569) (lf 62127843434569)) (node (lf 15906480301) (lf 1153035866567475262) (lf 15906480301) (lf 15906480301))) (node (node (lf 13624270987) (lf 878307490117713936) (lf 13624270987) (lf 13624270987)) (node (lf 99517816152213) (lf 1008922876307046484) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 122609506648144) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2007157)) (node (node (lf 88520417976457) (lf 1144021519816441908) (lf 88520417976457) (lf 88520417976457)) (node (lf 175926223028272) (lf 9371954898024021098554) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 936836692819181580) (lf 778319) (lf 778319)) (lf 17249067201)) (node (node (lf 105014166282395) (lf 8855148803294062952464) (lf 105014166282395) (lf 105014166282395)) (node (lf 128107668906181) (lf 1062972116733624328) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443547813) (lf 17181179952) (lf 16443547813) (lf 16443547813)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 9371846796239801221150) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461164236816) (lf 1062972118612672548) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16175194343)) (node (node (lf 112711552835717) (lf 878307491057238046) (lf 112711552835717) (lf 112711552835717)) (node (lf 20804255782) (lf 7600923348458071916596) (lf 20804255782) (lf 20804255782)) (node (lf 2023575) (lf 1099005867393450088) (lf 2023575) (lf 2023575)) (lf 17114783975)) (node (node (lf 10403111059) (lf 1080971125435793466) (lf 10403111059) (lf 10403111059)) (node (lf 46734412161093) (lf 9371873836529263165504) (lf 46734412161093) (lf 46734412161093)) (node (lf 141302345441441) (lf 1044923084010487822) (lf 141302345441441) (lf 141302345441441)) (lf 3285391)) (node (node (lf 1008911880453079184) (lf 7600869285471334072336) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15772278987) (lf 1004410478438940684) (lf 15772278987) (lf 15772278987)) (node (lf 16040911015) (lf 1062977066146562152) (lf 16040911015) (lf 16040911015)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 130854635749518) (lf 954862088592457780) (lf 130854635749518) (lf 130854635749518)) (node (lf 132505178579089) (lf 122607895920682) (lf 132505178579089) (lf 132505178579089)) (lf 62129856913489)) (node (node (lf 9731956875) (lf 105564659515427) (lf 9731956875) (lf 9731956875)) (node (lf 1126004372998013082) (lf 7822347327737772490804) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1007643) (lf 7674512142180183867400) (lf 1007643) (lf 1007643)) (lf 17114816747)) (node (node (lf 954862087049461892) (lf 1080969471201902627) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7822338331541218279556) (lf 7822347340931912024140) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1925349) (lf 140748226986004) (lf 1925349) (lf 1925349)) (lf 3375377)) (node (node (lf 10773348927598900822020) (lf 8855301925681393827856) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306155323589) (lf 1004417075643023374) (lf 130306155323589) (lf 130306155323589)) (node (lf 1925227) (lf 936849888703545382) (lf 1925227) (lf 1925227)) (lf 3195205)))) (node (node (node (node (lf 1138821) (lf 3293521) (lf 1138821) (lf 1138821)) (node (lf 12416491657) (lf 1008900885134966814) (lf 12416491657) (lf 12416491657)) (node (lf 131405532717199) (lf 14966587440) (lf 131405532717199) (lf 131405532717199)) (node (lf 1639371844329701452) (lf 1071961177267748926) (lf 1639371844329701452) (lf 1639371844329701452))) (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 927851485944463432) (lf 1482805) (lf 1482805)) (node (lf 64327672045589) (lf 114354779979824) (lf 64327672045589) (lf 64327672045589)) (lf 1153054011731837160)) (node (node (lf 26939175837705) (lf 927848737702264884) (lf 26939175837705) (lf 26939175837705)) (node (lf 106115691405471) (lf 9371846811632964010042) (lf 106115691405471) (lf 106115691405471)) (node (lf 794717) (lf 720654015100207116) (lf 794717) (lf 794717)) (lf 14093884496544365527102)) (node (node (lf 12550627475) (lf 1008922877850550356) (lf 12550627475) (lf 12550627475)) (node (lf 57729259970569) (lf 116009215262728) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693605) (lf 801730904363253796) (lf 7315693605) (lf 7315693605)) (lf 3490079))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 102815948431499) (lf 7822257243650597011486) (lf 102815948431499) (lf 102815948431499)) (node (lf 62127843434513) (lf 130856850292846) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129856897103) (lf 1153052359644790852) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1155085) (lf 954870333050617872) (lf 1155085) (lf 1155085)) (node (lf 134702591025317) (lf 1144037462198173792) (lf 134702591025317) (lf 134702591025317)) (node (lf 1827033) (lf 1004410481794383934) (lf 1827033) (lf 1827033)) (lf 7852564533)) (node (node (lf 720655664502898824) (lf 878307492936286266) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 141300197695649) (lf 7822320312737077985344) (lf 141300197695649) (lf 141300197695649)) (node (lf 1827023) (lf 936825693676109836) (lf 1827023) (lf 1827023)) (lf 17248952545)) (node (node (lf 8191075032088930599054) (lf 864785696119324688) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 7969930299079227113608) (lf 950340894631034892) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 134152767930484) (lf 7449944167) (lf 7449944167)) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3244397) (lf 13221798021) (lf 13221798021)) (node (lf 16040419495) (lf 7822347315643144585246) (lf 16040419495) (lf 16040419495)) (node (lf 114912858316945) (lf 1004396186532397094) (lf 114912858316945) (lf 114912858316945)) (lf 140203773485263)) (node (node (lf 918828891648401546) (lf 954852741804097566) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 4228341811) (lf 9371810779537410097204) (lf 4228341811) (lf 4228341811)) (node (lf 15101272265) (lf 1099008066416705644) (lf 15101272265) (lf 15101272265)) (lf 3080308)) (node (node (lf 172051) (lf 900827140743299136) (lf 172051) (lf 172051)) (node (lf 97926681115943860034904130) (lf 8855446067257749012544) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9445746397716005191840) (lf 101164599607310) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3514795)) (node (node (lf 319523) (lf 9371756716550672252944) (lf 319523) (lf 319523)) (node (lf 42336231399437) (lf 1071979316256817164) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908841) (lf 140753327358060) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 11208417415) (lf 3252619) (lf 11208417415) (lf 11208417415)) (node (lf 167133284016144) (lf 864793394579767354) (lf 167133284016144) (lf 167133284016144)) (node (lf 132506252353681) (lf 1004410480452206634) (lf 132506252353681) (lf 132506252353681)) (lf 62129722695729)) (node (node (lf 10671497359) (lf 109962706837576) (lf 10671497359) (lf 10671497359)) (node (lf 532539) (lf 8265096207105371308084) (lf 532539) (lf 532539)) (node (lf 1810635) (lf 936836692550746120) (lf 1810635) (lf 1810635)) (lf 17249034485)) (node (node (lf 10671546503) (lf 1144019869408149568) (lf 10671546503) (lf 10671546503)) (node (lf 1630279) (lf 8855392030659290234956) (lf 1630279) (lf 1630279)) (node (lf 1990887) (lf 1153011674492731412) (lf 1990887) (lf 1990887)) (lf 3391763)) (node (node (lf 12148056197) (lf 8855355968876922372112) (lf 12148056197) (lf 12148056197)) (node (lf 130305886822541) (lf 140752454795278) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449960491) (lf 140749837778986) (lf 7449960491) (lf 7449960491)) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3473749) (lf 1138823) (lf 1138823)) (node (lf 101166211170440) (lf 7084360459103108497438) (lf 101166211170440) (lf 101166211170440)) (node (lf 8781650092566125265038) (lf 122608298491966) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16175177957) (lf 140751448506448) (lf 16175177957) (lf 16175177957))) (node (node (lf 2885902347) (lf 878288798419763216) (lf 2885902347) (lf 2885902347)) (node (lf 64324987412501) (lf 1144024268058640456) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262509879316) (lf 130856849883184) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 1153054011597586640)) (node (node (lf 10035389073414974177288) (lf 954870335466537012) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 140200686117023) (lf 9371864826031473524794) (lf 140200686117023) (lf 140200686117023)) (node (lf 15101305045) (lf 1152999579327774732) (lf 15101305045) (lf 15101305045)) (lf 141304358887615)) (node (node (lf 1279072873453092876) (lf 1144037463741677664) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12101532526851584983048) (lf 1004396184519131144) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906709733) (lf 936842191719497770) (lf 15906709733) (lf 15906709733)) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 7379562407478526738462) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 950352990869733412) (lf 62128917192781) (lf 62128917192781)) (node (lf 13503584177088541573222) (lf 8781713142954398154832) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5167521805) (lf 94568603475998) (lf 5167521805) (lf 5167521805)) (node (lf 1098979476296319140) (lf 7527109350565335220276) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728711) (lf 1071979319612260414) (lf 1728711) (lf 1728711)) (lf 16443662517)) (node (node (lf 936836693155233928) (lf 918841538850160698) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 140750441873568) (lf 7600977398250670227520) (lf 140750441873568) (lf 140750441873568)) (node (lf 1585320401457348688) (lf 7674728317161321299980) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1157564758318907584)) (node (node (lf 8191210140077751713934) (lf 954857688666898448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262142083443753096) (lf 1004392886252634124) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 140750240350270) (lf 7449927719) (lf 7449927719)) (lf 3309873))) (node (node (node (lf 2617319431) (lf 3211631) (lf 2617319431) (lf 2617319431)) (node (lf 12819161231) (lf 9371900839435329765406) (lf 12819161231) (lf 12819161231)) (node (lf 132506252353743) (lf 1044957720237375526) (lf 132506252353743) (lf 132506252353743)) (lf 17114718439)) (node (node (lf 17043571204107) (lf 1080953531370700830) (lf 17043571204107) (lf 17043571204107)) (node (lf 3959775259) (lf 8265042163909842763828) (lf 3959775259) (lf 3959775259)) (node (lf 1007709) (lf 720652915320127496) (lf 1007709) (lf 1007709)) (lf 8523833459)) (node (node (lf 5704425477) (lf 927847087293972544) (lf 5704425477) (lf 5704425477)) (node (lf 117111747322053) (lf 8855355999663247949896) (lf 117111747322053) (lf 117111747322053)) (node (lf 876645) (lf 1153049057485979662) (lf 876645) (lf 876645)) (lf 3227913)) (node (node (lf 1368227) (lf 7822257235954015617040) (lf 1368227) (lf 1368227)) (node (lf 100344827939109294114947140) (lf 116009215311886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584161865) (lf 828760198977306660) (lf 7584161865) (lf 7584161865)) (lf 3277117))) (node (node (node (lf 4899020807) (lf 3449251) (lf 4899020807) (lf 4899020807)) (node (lf 3959857203) (lf 954865387127341114) (lf 3959857203) (lf 3959857203)) (node (lf 8855446076609906966672) (lf 1044957720505810986) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 13577312605488510795824)) (node (node (lf 13892706443) (lf 116561320181844) (lf 13892706443) (lf 13892706443)) (node (lf 1564735) (lf 9371954894725486215220) (lf 1564735) (lf 1564735)) (node (lf 2056415) (lf 7674611221371986198536) (lf 2056415) (lf 2056415)) (lf 17248919773)) (node (node (lf 18790645768) (lf 954873085252239432) (lf 18790645768) (lf 18790645768)) (node (lf 15503794375) (lf 8265096221399022469198) (lf 15503794375) (lf 15503794375)) (node (lf 1925315) (lf 1153019371074240532) (lf 1925315) (lf 1925315)) (lf 3473689)) (node (node (lf 8412526040113556504708) (lf 8265096187314162008080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8707854107422429315212) (lf 1004396185324437524) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906726091) (lf 130854232637488) (lf 15906726091) (lf 15906726091)) (lf 3424585))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 155653) (lf 155653)) (node (lf 15503515783) (lf 810742501530304542) (lf 15503515783) (lf 15503515783)) (node (lf 100949364644900102929465414) (lf 1044957719029415956) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846250155) (lf 1071971067906097200) (lf 16846250155) (lf 16846250155))) (node (node (lf 110510650499207) (lf 3219847) (lf 110510650499207) (lf 110510650499207)) (node (lf 102816485367955) (lf 918839888643194944) (lf 102816485367955) (lf 102816485367955)) (node (lf 942163) (lf 1099000916034355242) (lf 942163) (lf 942163)) (lf 141303419363561)) (node (node (lf 1187857) (lf 139649520787582) (lf 1187857) (lf 1187857)) (node (lf 8523358271) (lf 7822284280641524072506) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 1153025967338799112) (lf 2056395) (lf 2056395)) (lf 140754267504860)) (node (node (lf 221203) (lf 1008918479804039244) (lf 221203) (lf 221203)) (node (lf 44535120453701) (lf 9371954912317672259668) (lf 44535120453701) (lf 44535120453701)) (node (lf 8929278100447367282850) (lf 7674728321559367811092) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3440925))) (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 8264952079822667284510) (lf 1400875) (lf 1400875)) (node (lf 62127843434573) (lf 114359947485264) (lf 62127843434573) (lf 62127843434573)) (node (lf 15906676941) (lf 140753461772398) (lf 15906676941) (lf 15906676941))) (node (node (lf 13624254603) (lf 837748700024881168) (lf 13624254603) (lf 13624254603)) (node (lf 101716973740197) (lf 1144026467081896012) (lf 101716973740197) (lf 101716973740197)) (node (lf 8117540287063797563540) (lf 1044932977064828978) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 16577880243)) (node (node (lf 114908697059469) (lf 1144013269854748707) (lf 114908697059469) (lf 114908697059469)) (node (lf 1144019871287689374) (lf 8855392020763685584954) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1810637) (lf 87970325856268) (lf 1810637) (lf 1810637)) (lf 9408965512754617893054)) (node (node (lf 10551960982613777399822) (lf 7084261372214724771856) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 110514274869385) (lf 936823495659749384) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 127554087092272) (lf 15906676933) (lf 15906676933)) (lf 3211559))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 129753983303844) (lf 8855301933377975222302) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843385361) (lf 1004407181514620964) (lf 62127843385361) (lf 62127843385361)) (lf 16175194347)) (node (node (lf 95117487743109) (lf 878300893987373086) (lf 95117487743109) (lf 95117487743109)) (node (lf 170428463464486) (lf 9371783757939645825076) (lf 170428463464486) (lf 170428463464486)) (node (lf 1826967) (lf 1071979320820219984) (lf 1826967) (lf 1826967)) (lf 134705544077493)) (node (node (lf 10134659219) (lf 1008913531397734458) (lf 10134659219) (lf 10134659219)) (node (lf 1630403) (lf 7822347334334842257472) (lf 1630403) (lf 1630403)) (node (lf 141302345474209) (lf 855771899660582926) (lf 141302345474209) (lf 141302345474209)) (lf 3227907)) (node (node (lf 105563922088080) (lf 7084360451406527102992) (lf 105563922088080) (lf 105563922088080)) (node (lf 13893214411) (lf 950363984375562252) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 1071971071261786192) (lf 15638257831) (lf 15638257831)) (lf 3277107))) (node (node (node (lf 9597689991) (lf 3441009) (lf 9597689991) (lf 9597689991)) (node (lf 130854635782310) (lf 900818893063913524) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912724066449) (lf 122606955397162) (lf 114912724066449) (lf 114912724066449)) (lf 62129856946281)) (node (node (lf 9961593089371192508422) (lf 1144021518340046878) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 855786745484361882) (lf 8265060178308352278580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 679963) (lf 639585917098639368) (lf 679963) (lf 679963)) (lf 2056427)) (node (node (lf 98966046916740) (lf 954870336271843392) (lf 98966046916740) (lf 98966046916740)) (node (lf 125908377247941) (lf 8265096218100487585864) (lf 125908377247941) (lf 125908377247941)) (node (lf 876611) (lf 936836693356052500) (lf 876611) (lf 876611)) (lf 3162383)) (node (node (lf 1315106070263537698) (lf 7527136352371890192400) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 100344827939109294114897932) (lf 122605076348942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638241481) (lf 7674701308757696561188) (lf 15638241481) (lf 15638241481)) (lf 3506497)))) (node (node (node (node (lf 155659) (lf 3440975) (lf 155659) (lf 155659)) (node (lf 12416508041) (lf 918828892587393054) (lf 12416508041) (lf 12416508041)) (node (lf 100949364644899552838074382) (lf 116009886548010) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1639371844329750628) (lf 1098979476094484530) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 13490004101) (lf 3408255) (lf 13490004101) (lf 13490004101)) (node (lf 1089970077883973778) (lf 1080969475228827712) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1990867) (lf 122608297689136) (lf 1990867) (lf 1990867)) (lf 132507057856721)) (node (node (lf 26939175854089) (lf 864790088797028387) (lf 26939175854089) (lf 26939175854089)) (node (lf 69823216705567) (lf 7822320309438543102010) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810525) (lf 8781587002582412951560) (lf 1810525) (lf 1810525)) (lf 1720444884832075870)) (node (node (lf 10671579283) (lf 1008919579315667022) (lf 10671579283) (lf 10671579283)) (node (lf 57729259986953) (lf 1004379691844468744) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258181) (lf 1153035863748902932) (lf 7047258181) (lf 7047258181)) (lf 3408159))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 12550774955) (lf 7379535385880762466334) (lf 12550774955) (lf 12550774955)) (node (lf 44535523123217) (lf 127558315409512) (lf 44535523123217) (lf 44535523123217)) (node (lf 8855504637150434525356) (lf 1153052359242137662) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11476885643) (lf 900827137522073616) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573477) (lf 1080980470345105492) (lf 134702322573477) (lf 134702322573477)) (node (lf 680007) (lf 130856850489454) (lf 680007) (lf 680007)) (lf 7852679253)) (node (node (lf 114908697043081) (lf 864793387331960867) (lf 114908697043081) (lf 114908697043081)) (node (lf 106115691389089) (lf 9372026955618059157562) (lf 106115691389089) (lf 106115691389089)) (node (lf 1040479) (lf 140748226920460) (lf 1040479) (lf 1040479)) (lf 141304358904033)) (node (node (lf 88521357582479) (lf 9371657637358869921808) (lf 88521357582479) (lf 88521357582479)) (node (lf 128106595131529) (lf 1071979315988381704) (lf 128106595131529) (lf 128106595131529)) (node (lf 15369543845) (lf 936846589766008882) (lf 15369543845) (lf 15369543845)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 129753983254668) (lf 7822338308443889827870) (lf 129753983254668) (lf 129753983254668)) (node (lf 114912858317001) (lf 1071979317867429924) (lf 114912858317001) (lf 114912858317001)) (lf 140203907735759)) (node (node (lf 774698310208405636) (lf 900827138461597726) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12953526453) (lf 7822284277342989189172) (lf 12953526453) (lf 12953526453)) (node (lf 9076798002143725928598) (lf 140753058463827) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 139654554599654)) (node (node (lf 12013723795) (lf 1144021520219095098) (lf 12013723795) (lf 12013723795)) (node (lf 55530505183301) (lf 8265096213702441074752) (lf 55530505183301) (lf 55530505183301)) (node (lf 141302345375905) (lf 1062937482520002574) (lf 141302345375905) (lf 141302345375905)) (lf 3293443)) (node (node (lf 1008911880453079184) (lf 7822230214356251344912) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893197963) (lf 1004417075508805644) (lf 13893197963) (lf 13893197963)) (node (lf 16577781927) (lf 1071984265401319528) (lf 16577781927) (lf 16577781927)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3195253) (lf 10134610055) (lf 10134610055)) (node (lf 62126769446929) (lf 1008905284121002036) (lf 62126769446929) (lf 62126769446929)) (node (lf 132506252353737) (lf 950363986388828202) (lf 132506252353737) (lf 132506252353737)) (lf 62129856913457)) (node (node (lf 87420906365063) (lf 105564660326464) (lf 87420906365063) (lf 87420906365063)) (node (lf 1126002723126591642) (lf 8265069185507607035956) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608356753915930) (lf 1153002877594271752) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816699)) (node (node (lf 954862087049461892) (lf 1080969474624847936) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412634141899923931268) (lf 8265069198701746569292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990885) (lf 6567779561946705330196) (lf 1990885) (lf 1990885)) (lf 3440913)) (node (node (lf 12148121765) (lf 9371810759746200797200) (lf 12148121765) (lf 12148121765)) (node (lf 114912724033677) (lf 1044957718626762766) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449976939) (lf 140749837746214) (lf 7449976939) (lf 7449976939)) (lf 3227973)))) (node (node (node (node (lf 1204357) (lf 3375445) (lf 1204357) (lf 1204357)) (node (lf 15637880997) (lf 1080958479173025822) (lf 15637880997) (lf 15637880997)) (node (lf 8781650092566125297862) (lf 97867272970290) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177963) (lf 1044949475108126800) (lf 16175177963) (lf 16175177963))) (node (node (lf 1006739467) (lf 3539327) (lf 1006739467) (lf 1006739467)) (node (lf 3557187621) (lf 954873083708735560) (lf 3557187621) (lf 3557187621)) (node (lf 64327135043605) (lf 122609505796144) (lf 64327135043605) (lf 64327135043605)) (lf 1085498367919587536)) (node (node (lf 44531361882121) (lf 954862082686615587) (lf 44531361882121) (lf 44531361882121)) (node (lf 140200686117051) (lf 7822338323837052616762) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 639588116121894924) (lf 6241820749) (lf 6241820749)) (lf 141304358985975)) (node (node (lf 12550627467) (lf 1080980471888609364) (lf 12550627467) (lf 12550627467)) (node (lf 57729796874249) (lf 1004392885984198664) (lf 57729796874249) (lf 57729796874249)) (node (lf 7852564549) (lf 936838893184614436) (lf 7852564549) (lf 7852564549)) (lf 3522847))) (node (node (node (lf 1409392645) (lf 3440993) (lf 1409392645) (lf 1409392645)) (node (lf 12550758539) (lf 8264979101420431556638) (lf 12550758539) (lf 12550758539)) (node (lf 53331750395977) (lf 17181179987) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826572574799) (lf 8707908152260916215888) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1140957195) (lf 1008913528579162128) (lf 1140957195) (lf 1140957195)) (node (lf 134702591025301) (lf 1144046258291196016) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777863) (lf 1004417078864248894) (lf 1777863) (lf 1777863)) (lf 7852433461)) (node (node (lf 7674566190327676371080) (lf 900822184887795747) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 106115624272032) (lf 8265042170506912530496) (lf 106115624272032) (lf 106115624272032)) (node (lf 2089183) (lf 140746883989516) (lf 2089183) (lf 2089183)) (lf 17248952513)) (node (node (lf 8191210140627843104918) (lf 900814493138354192) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560226109437932765320) (lf 1004384090159480844) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274567) (lf 17181376672) (lf 7047274567) (lf 7047274567)) (lf 3178801))) (node (node (node (lf 7231862348606289805445) (lf 3309933) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819193999) (lf 9371873817837565493278) (lf 12819193999) (lf 12819193999)) (node (lf 123709085573321) (lf 122606686961702) (lf 123709085573321) (lf 123709085573321)) (lf 17114718443)) (node (node (lf 918828891447050372) (lf 954870333990141982) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228341803) (lf 7527172400960118521908) (lf 4228341803) (lf 4228341803)) (node (lf 778333) (lf 140753327874156) (lf 778333) (lf 778333)) (lf 25233883240)) (node (node (lf 172037) (lf 918839888039215168) (lf 172037) (lf 172037)) (node (lf 97926681079912863791333380) (lf 9371954901322555981888) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9445746397716005126304) (lf 936826793187737614) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3547567)) (node (node (lf 352291) (lf 7084387473004291375120) (lf 352291) (lf 352291)) (node (lf 59928820162629) (lf 1099000914021089292) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584161895) (lf 140753461575790) (lf 7584161895) (lf 7584161895)) (lf 3178813))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1369155863667154960) (lf 900822191598796858) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8855446076609906966728) (lf 950373881993625642) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 62129722499121)) (node (node (lf 113810124972175) (lf 109964250415176) (lf 113810124972175) (lf 113810124972175)) (node (lf 483381) (lf 8855392017465150701620) (lf 483381) (lf 483381)) (node (lf 2056413) (lf 140748226887688) (lf 2056413) (lf 2056413)) (lf 17249034477)) (node (node (lf 86871553228934) (lf 1144021520621748288) (lf 86871553228934) (lf 86871553228934)) (node (lf 5302198343) (lf 9371900864724097204300) (lf 5302198343) (lf 5302198343)) (node (lf 1892547) (lf 855765297221992468) (lf 1892547) (lf 1892547)) (lf 3375385)) (node (node (lf 99517413499013) (lf 9371864802941729341456) (lf 99517413499013) (lf 99517413499013)) (node (lf 8707854109071898132676) (lf 116009215361044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7181262891) (lf 114361557975088) (lf 7181262891) (lf 7181262891)) (lf 3293511)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 127555698213028) (lf 7379508364282998194206) (lf 127555698213028) (lf 127555698213028)) (node (lf 8781650092016033906830) (lf 116011631378500) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057823917) (lf 1062977067757174888) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5033517067) (lf 94567664214032) (lf 5033517067) (lf 5033517067)) (node (lf 3557072917) (lf 927853684967718988) (lf 3557072917) (lf 3557072917)) (node (lf 12544308434414017740820) (lf 134155384815664) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 1990771)) (node (node (lf 10035389090457605750796) (lf 1008905283517022260) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12819325087) (lf 7822347331036307374138) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 720657313635139596) (lf 15101305037) (lf 15101305037)) (lf 9445881521099734106334)) (node (node (lf 1302559) (lf 1144046259834699888) (lf 1302559) (lf 1302559)) (node (lf 12101532530700077023240) (lf 122604673695752) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16443580645) (lf 12349341744) (lf 16443580645) (lf 16443580645)) (lf 3260709))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 7527136360068471586846) (lf 130303739125925) (lf 130303739125925)) (node (lf 53331750395921) (lf 1004396186398179364) (lf 53331750395921) (lf 53331750395921)) (node (lf 13503521126143666995278) (lf 8781713156148537688168) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 9887797105876965343236) (lf 94568603738142) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1098979476296319124) (lf 7600896326860307644468) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023635) (lf 140752455188542) (lf 2023635) (lf 2023635)) (lf 134706483601589)) (node (node (lf 936836693155217544) (lf 927848738104918074) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1597507) (lf 7822338327135587500096) (lf 1597507) (lf 1597507)) (node (lf 1585320401457348688) (lf 1153029266142167052) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3162371)) (node (node (lf 106113677910161) (lf 1008900884195442704) (lf 106113677910161) (lf 106113677910161)) (node (lf 1663051) (lf 1004393985764278284) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 936856485370658884) (lf 6912794663) (lf 6912794663)) (lf 3326257))) (node (node (node (lf 4764803079) (lf 3244399) (lf 4764803079) (lf 4764803079)) (node (lf 16040583335) (lf 9371954882630858309662) (lf 16040583335) (lf 16040583335)) (node (lf 123709085573265) (lf 1062972118746890278) (lf 123709085573265) (lf 123709085573265)) (lf 16040911055)) (node (node (lf 43431850270731) (lf 1080950779504255006) (lf 43431850270731) (lf 43431850270731)) (node (lf 8254873643) (lf 8855337974269622157364) (lf 8254873643) (lf 8254873643)) (node (lf 761883) (lf 630578717843881992) (lf 761883) (lf 761883)) (lf 8523833451)) (node (node (lf 5704687637) (lf 927848738507571264) (lf 5704687637) (lf 5704687637)) (node (lf 112713432342661) (lf 9371864833728054919240) (lf 112713432342661) (lf 112713432342661)) (node (lf 942181) (lf 738678309751390228) (lf 942181) (lf 942181)) (lf 3293449)) (node (node (lf 1400995) (lf 8264979093723850162192) (lf 1400995) (lf 1400995)) (node (lf 100344237589254090412032012) (lf 122606285078542) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960349040712) (lf 9002812838871671652388) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3350935))) (node (node (node (lf 4899020805) (lf 3473785) (lf 4899020805) (lf 4899020805)) (node (lf 7717953587) (lf 1008908582655885370) (lf 7717953587) (lf 7717953587)) (node (lf 8855446076609906933904) (lf 1062965521945559082) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 13577312605488242360368)) (node (node (lf 10671480967) (lf 123156845821987) (lf 10671480967) (lf 10671480967)) (node (lf 4362592315) (lf 9372026952319524274228) (lf 4362592315) (lf 4362592315)) (node (lf 1826971) (lf 936823494652854280) (lf 1826971) (lf 1826971)) (lf 16443613405)) (node (node (lf 2293768) (lf 1008916280780783688) (lf 2293768) (lf 2293768)) (node (lf 13490512007) (lf 8855392031758801862734) (lf 13490512007) (lf 13490512007)) (node (lf 1925283) (lf 1098979474081218580) (lf 1925283) (lf 1925283)) (lf 3490073)) (node (node (lf 1368103) (lf 8855391997673941401616) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 122605479002132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726059) (lf 17181376560) (lf 15906726059) (lf 15906726059)) (lf 3457353))))) (node (node (node (node (node (lf 90119) (lf 3457357) (lf 90119) (lf 90119)) (node (lf 12416508069) (lf 837764099294576670) (lf 12416508069) (lf 12416508069)) (node (lf 100948774286038799349235726) (lf 1062972117538930708) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15772246187) (lf 1062977062656868400) (lf 15772246187) (lf 15772246187))) (node (node (lf 13490004103) (lf 3416479) (lf 13490004103) (lf 13490004103)) (node (lf 133603213615283) (lf 927847087897952320) (lf 133603213615283) (lf 133603213615283)) (node (lf 679955) (lf 140751649718314) (lf 679955) (lf 679955)) (lf 132507192074449)) (node (node (lf 9346855575561) (lf 139651064365182) (lf 9346855575561) (lf 9346855575561)) (node (lf 69823350956063) (lf 8265006138411358617658) (lf 69823350956063) (lf 69823350956063)) (node (lf 1663131) (lf 7674728314962298044424) (lf 1663131) (lf 1663131)) (lf 137455329968348)) (node (node (lf 221195) (lf 1080976073842098252) (lf 221195) (lf 221195)) (node (lf 57729259987013) (lf 9372026969911710318676) (lf 57729259987013) (lf 57729259987013)) (node (lf 1876069) (lf 1153029266679037972) (lf 1876069) (lf 1876069)) (lf 3473693))) (node (node (node (lf 1335443) (lf 3539287) (lf 1335443) (lf 1335443)) (node (lf 1342104577679573002) (lf 8855247890182446678046) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 44535523155985) (lf 122609506451536) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676909) (lf 7674728344649111994430) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403045515) (lf 878304191582781456) (lf 10403045515) (lf 10403045515)) (node (lf 101716973740181) (lf 1008919577772163150) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002018649834406036) (lf 1071979318806954034) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16846315699)) (node (node (lf 88520417992841) (lf 1144013272338382900) (lf 88520417992841) (lf 88520417992841)) (node (lf 1581121) (lf 9371900854828492554298) (lf 1581121) (lf 1581121)) (node (lf 1826911) (lf 101165808320524) (lf 1826911) (lf 1826911)) (lf 17249067249)) (node (node (lf 88521357615255) (lf 7822131135164449013776) (lf 88521357615255) (lf 88521357615255)) (node (lf 128107132035269) (lf 1004417075240370184) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676901) (lf 129753110380592) (lf 15906676901) (lf 15906676901)) (lf 3227943))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 1062944631225090188) (lf 9371810767442782191646) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192721) (lf 1004417077119418404) (lf 62128917192721) (lf 62128917192721)) (lf 140203907735783)) (node (node (lf 112709673787525) (lf 878304192522305566) (lf 112709673787525) (lf 112709673787525)) (node (lf 20804255794) (lf 7379562419573154644020) (lf 20804255794) (lf 20804255794)) (node (lf 2023623) (lf 1062977070374420584) (lf 2023623) (lf 2023623)) (lf 1103514964915290292)) (node (node (lf 10403094675) (lf 1080966172666970147) (lf 10403094675) (lf 10403094675)) (node (lf 1663171) (lf 8265069192104676802624) (lf 1663171) (lf 1663171)) (node (lf 141302345441489) (lf 882793497424855054) (lf 141302345441489) (lf 141302345441489)) (lf 3252619)) (node (node (lf 123156108132496) (lf 7379508356586416799760) (lf 123156108132496) (lf 123156108132496)) (node (lf 15772262603) (lf 1004407179904008204) (lf 15772262603) (lf 15772262603)) (node (lf 16577847527) (lf 1098992669026058320) (lf 16577847527) (lf 16577847527)) (lf 3309875))) (node (node (node (lf 10134560903) (lf 3457393) (lf 10134560903) (lf 10134560903)) (node (lf 130853293572238) (lf 918833291573428276) (lf 130853293572238) (lf 130853293572238)) (node (lf 132506252353741) (lf 950357389318963242) (lf 132506252353741) (lf 132506252353741)) (lf 62129856946257)) (node (node (lf 9961593097067841052682) (lf 98967590559796) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1126004372998078634) (lf 8855355988668131672116) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007691) (lf 7674485120582419595272) (lf 1007691) (lf 1007691)) (lf 2056379)) (node (node (lf 116558232961156) (lf 1008911880586788928) (lf 116558232961156) (lf 116558232961156)) (node (lf 117111747289221) (lf 8855392028460266979400) (lf 117111747289221) (lf 117111747289221)) (node (lf 106994141370981130044981282) (lf 1071944682177413140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3211535)) (node (node (lf 1315106069256880132) (lf 7822284257551779889168) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 130306155323595) (lf 1004407180038225934) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175145161) (lf 1153052357497307172) (lf 16175145161) (lf 16175145161)) (lf 3547567)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637880999) (lf 927836091842150430) (lf 15637880999) (lf 15637880999)) (node (lf 114912858300559) (lf 122606956314666) (lf 114912858300559) (lf 114912858300559)) (node (lf 13429734148749317144652) (lf 140749837844530) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 13490069641) (lf 3441023) (lf 13490069641) (lf 13490069641)) (node (lf 8929061900174174208146) (lf 1144019870012129344) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 1728659) (lf 116011630624816) (lf 1728659) (lf 1728659)) (lf 141303419347153)) (node (node (lf 44531361898505) (lf 864790095440904244) (lf 44531361898505) (lf 44531361898505)) (node (lf 8523341855) (lf 8265042167208377647162) (lf 8523341855) (lf 8523341855)) (node (lf 6510321749) (lf 9002947931467330224136) (lf 6510321749) (lf 6510321749)) (lf 1720444884831944766)) (node (node (lf 10671579275) (lf 1144027568137027662) (lf 10671579275) (lf 10671579275)) (node (lf 57729796874309) (lf 1004380791356112904) (lf 57729796874309) (lf 57729796874309)) (node (lf 7047258149) (lf 1153049057888632852) (lf 7047258149) (lf 7047258149)) (lf 3440927))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 11611234443) (lf 7527109338470707314718) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192783) (lf 129756533358700) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 1153035866970128452) (lf 1957999) (lf 1957999))) (node (node (lf 13624500363) (lf 918841536031588368) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 1144030865128407124) (lf 134702322573461) (lf 134702322573461)) (node (lf 188022797254726) (lf 134154580066420) (lf 188022797254726) (lf 188022797254726)) (lf 7852679221)) (node (node (lf 114909770817677) (lf 864793393975787578) (lf 114909770817677) (lf 114909770817677)) (node (lf 141300197744825) (lf 7527172407557188288576) (lf 141300197744825) (lf 141300197744825)) (node (lf 778271) (lf 101164465389580) (lf 778271) (lf 778271)) (lf 141304358904001)) (node (node (lf 105014166282383) (lf 810742500590780432) (lf 105014166282383) (lf 105014166282383)) (node (lf 128107132035209) (lf 1099000913752653832) (lf 128107132035209) (lf 128107132035209)) (node (lf 9003074085041038983332) (lf 1098976176351641650) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 12819194023) (lf 8855355976573503766558) (lf 12819194023) (lf 12819194023)) (node (lf 123709085573325) (lf 140752454975524) (lf 123709085573325) (lf 123709085573325)) (lf 17114734831)) (node (node (lf 918813498284261508) (lf 918841536971112478) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12886417588) (lf 8265006135112823734324) (lf 12886417588) (lf 12886417588)) (node (lf 15101272277) (lf 140753058463839) (lf 15101272277) (lf 15101272277)) (lf 25233883240)) (node (node (lf 12013756563) (lf 900825483422728227) (lf 12013756563) (lf 12013756563)) (node (lf 42336097181701) (lf 8855392024062220468288) (lf 42336097181701) (lf 42336097181701)) (node (lf 9445746397716005191888) (lf 140748226936846) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3350935)) (node (node (lf 123158188531856) (lf 8264952072126085890064) (lf 123158188531856) (lf 123158188531856)) (node (lf 8634004080183119200394) (lf 1044957718492545036) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15503777959) (lf 140753058922600) (lf 15503777959) (lf 15503777959)) (lf 3506487))) (node (node (node (lf 11208351879) (lf 3277173) (lf 11208351879) (lf 11208351879)) (node (lf 167130062790672) (lf 1080962878159061044) (lf 167130062790672) (lf 167130062790672)) (node (lf 123709085524113) (lf 1004407181917274154) (lf 123709085524113) (lf 123709085524113)) (lf 62129856716849)) (node (node (lf 9731956871) (lf 105564659540032) (lf 9731956871) (lf 9731956871)) (node (lf 9224227823600260169882) (lf 8855364995867386429492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 87970057420808) (lf 1827037) (lf 1827037)) (lf 16846315707)) (node (node (lf 116560313360516) (lf 1080969471201927232) (lf 116560313360516) (lf 116560313360516)) (node (lf 8412670170696942895236) (lf 8855365009061525962828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1876163) (lf 828752501322055700) (lf 1876163) (lf 1876163)) (lf 3457297)) (node (node (lf 11611185285) (lf 7600977371862391160848) (lf 11611185285) (lf 11611185285)) (node (lf 130306155323533) (lf 1062972117136277518) (lf 130306155323533) (lf 130306155323533)) (node (lf 8255283307) (lf 936842186350526506) (lf 8255283307) (lf 8255283307)) (lf 3293509)))) (node (node (node (node (lf 1335429) (lf 3391829) (lf 1335429) (lf 1335429)) (node (lf 15637717129) (lf 1144008873956327454) (lf 15637717129) (lf 15637717129)) (node (lf 8191291231262545068174) (lf 14966784160) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906726093) (lf 1062963873617641552) (lf 15906726093) (lf 15906726093))) (node (node (lf 2885787659) (lf 107212987195422) (lf 2885787659) (lf 2885787659)) (node (lf 3557187605) (lf 1008916279237279816) (lf 3557187605) (lf 3557187605)) (node (lf 12544308438262509879364) (lf 127558314950704) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 1153054011731837136)) (node (node (lf 44533509398541) (lf 954862087988478004) (lf 44533509398541) (lf 44533509398541)) (node (lf 12953575583) (lf 8265060181606887161914) (lf 12953575583) (lf 12953575583)) (node (lf 761941) (lf 828740406157099020) (lf 761941) (lf 761941)) (lf 141304358953199)) (node (node (lf 837756402512576650) (lf 1144030866671910996) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12101532530700077023300) (lf 1004393985495842824) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 7852564517) (lf 1098968479770247204) (lf 7852564517) (lf 7852564517)) (lf 3178789))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 15772115115) (lf 8855274911780210950174) (lf 15772115115) (lf 15772115115)) (node (lf 62127843418185) (lf 17181696160) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438324303) (lf 8781695128555888640080) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5167489035) (lf 1080971122617221136) (lf 5167489035) (lf 5167489035)) (node (lf 134702322458773) (lf 7084387492795500675124) (lf 134702322458773) (lf 134702322458773)) (node (lf 2023641) (lf 1044939574134595646) (lf 2023641) (lf 2023641)) (lf 13724904574675183108148)) (node (node (lf 936828446616682632) (lf 900822184887869498) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 140750441922744) (lf 8855337980866691924032) (lf 140750441922744) (lf 140750441922744)) (node (lf 1826975) (lf 936849886958714892) (lf 1826975) (lf 1826975)) (lf 17248821441)) (node (node (lf 8191210140627843104910) (lf 918828891647868944) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8560262138234951729288) (lf 116009215295500) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 936853186835775550) (lf 7047274535) (lf 7047274535)) (lf 3211569))) (node (node (node (lf 1105927) (lf 3342701) (lf 1105927) (lf 1105927)) (node (lf 16040583339) (lf 8265096195010743402526) (lf 16040583339) (lf 16040583339)) (node (lf 132505178595529) (lf 1004410480183771174) (lf 132505178595529) (lf 132505178595529)) (lf 16040943823)) (node (node (lf 918828891648401540) (lf 1008913529518686238) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8254906427) (lf 7600959377255090946100) (lf 8254906427) (lf 8254906427)) (node (lf 761939) (lf 140753462091886) (lf 761939) (lf 761939)) (lf 3080296)) (node (node (lf 434197) (lf 918841539252813888) (lf 434197) (lf 434197)) (node (lf 97926681115941660810297348) (lf 9372026958916594040896) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9445746397715736690848) (lf 936849887092932622) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3178761)) (node (node (lf 417827) (lf 7527109330774125920272) (lf 417827) (lf 417827)) (node (lf 44535388872717) (lf 140751649472524) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584161893) (lf 7674611236765148987428) (lf 7584161893) (lf 7584161893)) (lf 3195197))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 1369155863667154960) (lf 918836590108311610) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 8265082710607389065360) (lf 1004417077522071594) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 62129454063665)) (node (node (lf 13892722831) (lf 112161730093132) (lf 13892722831) (lf 13892722831)) (node (lf 532533) (lf 9371900851529957670964) (lf 532533) (lf 532533)) (node (lf 1810587) (lf 7674584199774221926408) (lf 1810587) (lf 1810587)) (lf 16846332141)) (node (node (lf 18790645768) (lf 918844288233209928) (lf 18790645768) (lf 18790645768)) (node (lf 98531217785703672605851654) (lf 8855446073854818779212) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892515) (lf 140747420860436) (lf 1892515) (lf 1892515)) (lf 3408153)) (node (node (lf 125906229502117) (lf 8265069165716397735952) (lf 125906229502117) (lf 125906229502117)) (node (lf 8117504253868195217548) (lf 122606285127700) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 127555697705008) (lf 16040960235) (lf 16040960235)) (lf 3375433)))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 1597575) (lf 1597575)) (node (lf 127554490237064) (lf 7527082316872943042590) (lf 127554490237064) (lf 127554490237064)) (node (lf 1712209) (lf 122608701145156) (lf 1712209) (lf 1712209)) (node (lf 16175177933) (lf 1071984267011932264) (lf 16175177933) (lf 16175177933))) (node (node (lf 9597722763) (lf 810737552788455440) (lf 9597722763) (lf 9597722763)) (node (lf 7852171301) (lf 954875282731991116) (lf 7852171301) (lf 7852171301)) (node (lf 134704738771093) (lf 17180549168) (lf 134704738771093) (lf 134704738771093)) (lf 7852679219)) (node (node (lf 10035389090457605734408) (lf 1008905279020490804) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 17114325179) (lf 8265069188806141919290) (lf 17114325179) (lf 17114325179)) (node (lf 1843421) (lf 7674512144379207122956) (lf 1843421) (lf 1843421)) (lf 9445881521099733975230)) (node (node (lf 1288081172555055118) (lf 774706006990241808) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 12101532530700077006856) (lf 1004407179635572744) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638241477) (lf 104464342564912) (lf 15638241477) (lf 15638241477)) (lf 3309861))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125901) (lf 7600923336363444011038) (lf 130303739125901) (lf 130303739125901)) (node (lf 62127843418129) (lf 122606552743972) (lf 62127843418129) (lf 62127843418129)) (node (lf 13503584177088541573198) (lf 1153052362060709992) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 95117487743115) (lf 107213927727134) (lf 95117487743115) (lf 95117487743115)) (node (lf 1098977826827436180) (lf 7822257255745224917044) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728663) (lf 1062972120760156228) (lf 1728663) (lf 1728663)) (lf 16443547861)) (node (node (lf 1204243) (lf 954865386523361338) (lf 1204243) (lf 1204243)) (node (lf 565315) (lf 8265060184905422045248) (lf 565315) (lf 565315)) (node (lf 193520556818524) (lf 1153035863212032012) (lf 193520556818524) (lf 193520556818524)) (lf 3187075)) (node (node (lf 123705863954577) (lf 1080958478233501712) (lf 123705863954577) (lf 123705863954577)) (node (lf 5302231115) (lf 950352989259120652) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 1044942876427747396) (lf 16040927463) (lf 16040927463)) (lf 3162419))) (node (node (node (lf 2617368583) (lf 3285391) (lf 2617368583) (lf 2617368583)) (node (lf 16040386703) (lf 9372026940224896368670) (lf 16040386703) (lf 16040386703)) (node (lf 132505178595473) (lf 1071979318001647654) (lf 132505178595473) (lf 132505178595473)) (lf 17114718415)) (node (node (lf 43431850270727) (lf 1080971123556745246) (lf 43431850270727) (lf 43431850270727)) (node (lf 94905178124557991190806554) (lf 9371846808334429126708) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778267) (lf 7674476113383164837896) (lf 778267) (lf 778267)) (lf 8523833403)) (node (node (lf 5704687637) (lf 954868679756480547) (lf 5704687637) (lf 5704687637)) (node (lf 125908377215173) (lf 7822347338732888768584) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 101165808386068) (lf 876647) (lf 876647)) (lf 3195149)) (node (node (lf 1466531) (lf 8855274904083629555728) (lf 1466531) (lf 1466531)) (node (lf 100344827885064449117683724) (lf 1004392886386851854) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175145191) (lf 1153019372147982372) (lf 16175145191) (lf 16175145191)) (lf 3375425))) (node (node (node (lf 4899086345) (lf 3506553) (lf 4899086345) (lf 4899086345)) (node (lf 3959840787) (lf 1080966176693944378) (lf 3959840787) (lf 3959840787)) (node (lf 8855446076609772716176) (lf 1071972721200316458) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 132507192107241)) (node (node (lf 13892706439) (lf 123156846370912) (lf 13892706439) (lf 13892706439)) (node (lf 35738356244511) (lf 7379562422871689527354) (lf 35738356244511) (lf 35738356244511)) (node (lf 1728715) (lf 7674647250169005228040) (lf 1728715) (lf 1728715)) (lf 1153058959936815324)) (node (node (lf 18790645768) (lf 1080973874818842696) (lf 18790645768) (lf 18790645768)) (node (lf 15503843527) (lf 9371900865823608832078) (lf 15503843527) (lf 15503843527)) (node (lf 1990851) (lf 140749837598740) (lf 1990851) (lf 1990851)) (lf 3522841)) (node (node (lf 1324114368157466630) (lf 9371900831738748370960) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1695823) (lf 116010825973780) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 936853181466918960) (lf 16846282987) (lf 16846282987)) (lf 3539273))))) (node (node (node (node (node (lf 155655) (lf 3539277) (lf 155655) (lf 155655)) (node (lf 11208532105) (lf 864785697058848798) (lf 11208532105) (lf 11208532105)) (node (lf 100949364644900102929465358) (lf 122606553661476) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023324234301610) (lf 1071984262045827120) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9731907717) (lf 3359103) (lf 9731907717) (lf 9731907717)) (node (lf 837768498751226002) (lf 954868685662224448) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1745107) (lf 122607492284464) (lf 1745107) (lf 1745107)) (lf 141303419363537)) (node (node (lf 26939175854093) (lf 837768497676632116) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228341791) (lf 8855301948771138011194) (lf 4228341791) (lf 4228341791)) (node (lf 2056347) (lf 8560226073697495678984) (lf 2056347) (lf 2056347)) (lf 140753864851676)) (node (node (lf 483355) (lf 1144026468625399884) (lf 483355) (lf 483355)) (node (lf 40136939708425) (lf 9372026976508780085344) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315726437) (lf 8560226080294565445652) (lf 7315726437) (lf 7315726437)) (lf 3522845))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 1342130966965346338) (lf 9371756724247253647390) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 53331750412361) (lf 127554087092307) (lf 53331750412361) (lf 53331750412361)) (node (lf 130307497500845) (lf 1153029269497610302) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476787339) (lf 864780748316999696) (lf 11476787339) (lf 11476787339)) (node (lf 134702591025331) (lf 1080977171810222158) (lf 134702591025331) (lf 134702591025331)) (node (lf 9002984002601856041108) (lf 140752455090226) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 9224480056519836713138)) (node (node (lf 114909770817679) (lf 1144013269854871604) (lf 114909770817679) (lf 114909770817679)) (node (lf 4362592305) (lf 8855446063959214129210) (lf 4362592305) (lf 4362592305)) (node (lf 794719) (lf 855771899526365196) (lf 794719) (lf 794719)) (lf 17249067233)) (node (node (lf 88521357615247) (lf 8264852992934283558928) (lf 88521357615247) (lf 88521357615247)) (node (lf 114912455598217) (lf 1044957718224109576) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547845) (lf 130852622024752) (lf 16443547845) (lf 16443547845)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3211625) (lf 10000375941) (lf 10000375941)) (node (lf 129753983303820) (lf 7822320294045380313118) (lf 129753983303820) (lf 129753983303820)) (node (lf 101553901350691461298454544) (lf 1044957720103157796) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507192058063)) (node (node (lf 112711552868493) (lf 864780749256523806) (lf 112711552868493) (lf 112711552868493)) (node (lf 20804157478) (lf 7527136372163099492404) (lf 20804157478) (lf 20804157478)) (node (lf 1630359) (lf 1071984269629177960) (lf 1630359) (lf 1630359)) (lf 17114783987)) (node (node (lf 12013707411) (lf 1080966172667043898) (lf 12013707411) (lf 12013707411)) (node (lf 1613893) (lf 8855365002464456196160) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 936836692953399310) (lf 123709622460577) (lf 123709622460577)) (lf 3260675)) (node (node (lf 123158188531870) (lf 7527082309176361648144) (lf 123158188531870) (lf 123158188531870)) (node (lf 13758980235) (lf 882782498349154316) (lf 13758980235) (lf 13758980235)) (node (lf 16040911047) (lf 140751448309840) (lf 16040911047) (lf 16040911047)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 130854635782286) (lf 927840490828185652) (lf 130854635782286) (lf 130854635782286)) (node (lf 123709085556881) (lf 116010826154026) (lf 123709085556881) (lf 123709085556881)) (lf 62129856946225)) (node (node (lf 87420906365067) (lf 102266125443130) (lf 87420906365067) (lf 87420906365067)) (node (lf 1126004372998078618) (lf 9371864822732938641460) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 614427) (lf 1152999579059339272) (lf 614427) (lf 614427)) (lf 17114816755)) (node (node (lf 116560313360530) (lf 1008913531800387648) (lf 116560313360530) (lf 116560313360530)) (node (lf 8412670172896167502018) (lf 9371900862525073948744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892581) (lf 1098966279941685268) (lf 1892581) (lf 1892581)) (lf 3293455)) (node (node (lf 10773348927598900822020) (lf 8265006115321614434320) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871749) (lf 1004410478573158414) (lf 130305886871749) (lf 130305886871749)) (node (lf 1080992019110461640) (lf 1153055656032239652) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178821)))) (node (node (node (node (lf 1106053) (lf 3539279) (lf 1106053) (lf 1106053)) (node (lf 15637733513) (lf 954857689606422558) (lf 15637733513) (lf 15637733513)) (node (lf 131405666967695) (lf 10738098224) (lf 131405666967695) (lf 131405666967695)) (node (lf 1639370194860933196) (lf 1153055656971763762) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 900799099506311300) (lf 3473791) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1089973376418857106) (lf 918844286689706056) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1744981) (lf 122608700391472) (lf 1744981) (lf 1744981)) (lf 141303419314385)) (node (node (lf 44533509398543) (lf 878307492533633076) (lf 44533509398543) (lf 44533509398543)) (node (lf 12953575611) (lf 8855337977568157040698) (lf 12953575611) (lf 12953575611)) (node (lf 6510321741) (lf 1153035862943596552) (lf 6510321741) (lf 6510321741)) (lf 1720444884026638398)) (node (node (lf 12550660251) (lf 1008922875703066708) (lf 12550660251) (lf 12550660251)) (node (lf 44535120437257) (lf 1004384089891045384) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693637) (lf 1153052356423565332) (lf 7315693637) (lf 7315693637)) (lf 3473695))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 15772000427) (lf 7600896314765679738910) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412305) (lf 129757338665068) (lf 53331750412305) (lf 53331750412305)) (node (lf 69826572574827) (lf 1153049061109858372) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 7453250302387237781643) (lf 954852740864573456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 1080987067414872160) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777875) (lf 17181376595) (lf 1777875) (lf 1777875)) (lf 7852564565)) (node (node (lf 114909770817673) (lf 864793387533336634) (lf 114909770817673) (lf 114909770817673)) (node (lf 141300197744801) (lf 7600959383852160712768) (lf 141300197744801) (lf 141300197744801)) (node (lf 1843423) (lf 855760899175481356) (lf 1843423) (lf 1843423)) (lf 141304358772929)) (node (node (lf 105014032031895) (lf 837764098355052560) (lf 105014032031895) (lf 105014032031895)) (node (lf 8560262142083443769540) (lf 1004380791624548364) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 114361558630480) (lf 1892455) (lf 1892455)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3195245) (lf 13221666949) (lf 13221666949)) (node (lf 11476983951) (lf 9371864810638310735902) (lf 11476983951) (lf 11476983951)) (node (lf 132505178595533) (lf 950352991003951142) (lf 132505178595533) (lf 132505178595533)) (lf 16175194319)) (node (node (lf 7527046280383705464964) (lf 927848736225869854) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1531963) (lf 8855301945472603127860) (lf 1531963) (lf 1531963)) (node (lf 14564368585) (lf 1071986468652433516) (lf 14564368585) (lf 14564368585)) (lf 25233883240)) (node (node (lf 1220629) (lf 900825489529700416) (lf 1220629) (lf 1220629)) (node (lf 46734412128261) (lf 9371900858127027437632) (lf 46734412128261) (lf 46734412128261)) (node (lf 8302034753247350751392) (lf 7674584203072756809742) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3449251)) (node (node (lf 303139) (lf 8855247882485865283600) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 1071933684510777356) (lf 1679437) (lf 1679437)) (node (lf 9076870068535266164902) (lf 1071986464424575084) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522871))) (node (node (node (lf 13355835527) (lf 3342709) (lf 13355835527) (lf 13355835527)) (node (lf 167133284139057) (lf 1144013272942362676) (lf 167133284139057) (lf 167133284139057)) (node (lf 132505178546321) (lf 950367284923760682) (lf 132505178546321) (lf 132505178546321)) (lf 62129722695761)) (node (node (lf 113809185431687) (lf 107215270019136) (lf 113809185431687) (lf 113809185431687)) (node (lf 4362559541) (lf 9371873829932193398836) (lf 4362559541) (lf 4362559541)) (node (lf 1810643) (lf 101165808287752) (lf 1810643) (lf 1810643)) (lf 16846250171)) (node (node (lf 10671546515) (lf 1080971125838446656) (lf 10671546515) (lf 10671546515)) (node (lf 8412670172895966150788) (lf 8265096220299510841420) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1876131) (lf 9002749779680795328532) (lf 1876131) (lf 1876131)) (lf 3522833)) (node (node (lf 15369347237) (lf 8265060158517142978576) (lf 15369347237) (lf 15369347237)) (node (lf 130306960629957) (lf 1071979316391034894) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315742763) (lf 936849888971980842) (lf 7315742763) (lf 7315742763)) (lf 3342661)))) (node (node (node (node (lf 1597573) (lf 3424597) (lf 1597573) (lf 1597573)) (node (lf 15637880969) (lf 6862999530218191224862) (lf 15637880969) (lf 15637880969)) (node (lf 8781650092566125297806) (lf 104464342736958) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906726061) (lf 1071971072872398928) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 107215269134371) (lf 2885804043) (lf 2885804043)) (node (lf 7852171315) (lf 1080973873275338824) (lf 7852171315) (lf 7852171315)) (node (lf 12544200348022960848916) (lf 129757338239024) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1153054011731804368)) (node (node (lf 44533509398537) (lf 954862082686738484) (lf 44533509398537) (lf 44533509398537)) (node (lf 17114341567) (lf 8855355991966666555450) (lf 17114341567) (lf 17114341567)) (node (lf 761933) (lf 7674485122781442850828) (lf 761933) (lf 761933)) (lf 141304358953151)) (node (node (lf 172045) (lf 1080987068958376032) (lf 172045) (lf 172045)) (node (lf 12101424440460528091144) (lf 950352988990685192) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 6778560549) (lf 936839992696242214) (lf 6778560549) (lf 6778560549)) (lf 3195173))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 9371783745845017919518) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535388905489) (lf 1004393987374891044) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826438291535) (lf 1153049061915164752) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1140957189) (lf 1144021517400522768) (lf 1140957189) (lf 1140957189)) (node (lf 828761849185206420) (lf 7379535397975390371892) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1777815) (lf 1044957721847988286) (lf 1777815) (lf 1777815)) (lf 16443662549)) (node (node (lf 936836693155233932) (lf 900827140340645946) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 140750441922720) (lf 9371846814931498893376) (lf 140750441922720) (lf 140750441922720)) (node (lf 1843297) (lf 140749837533196) (lf 1843297) (lf 1843297)) (lf 141303419248833)) (node (node (lf 8191210140627843072142) (lf 927836090902626320) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560262142083443769480) (lf 122606285062156) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7449927751) (lf 1071961175657136190) (lf 7449927751) (lf 7449927751)) (lf 3244337))) (node (node (node (lf 1006706695) (lf 3162479) (lf 1006706695) (lf 1006706695)) (node (lf 16040419471) (lf 8855392005370522796062) (lf 16040419471) (lf 16040419471)) (node (lf 114912858284177) (lf 1004417077253636134) (lf 114912858284177) (lf 114912858284177)) (lf 140203773452495)) (node (node (lf 1171471) (lf 1080950779503992862) (lf 1171471) (lf 1171471)) (node (lf 3959840811) (lf 7822320306140008218676) (lf 3959840811) (lf 3959840811)) (node (lf 761931) (lf 5239505895649074839560) (lf 761931) (lf 761931)) (lf 2056315)) (node (node (lf 696341) (lf 927847081589604387) (lf 696341) (lf 696341)) (node (lf 97926681115943859833552900) (lf 7822338331533634011208) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 140749837549582) (lf 843877) (lf 843877)) (lf 3211529)) (node (node (lf 1351843) (lf 7600896307069098344464) (lf 1351843) (lf 1351843)) (node (lf 59928551661581) (lf 140752454778892) (lf 59928551661581) (lf 59928551661581)) (node (lf 7047258185) (lf 936838887815643172) (lf 7047258185) (lf 7047258185)) (lf 3244349))) (node (node (node (lf 1140924423) (lf 3424633) (lf 1140924423) (lf 1140924423)) (node (lf 1466419) (lf 927843789363068986) (lf 1466419) (lf 1466419)) (node (lf 8855378520966094717072) (lf 1044951123436044330) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 13577312605488510992464)) (node (node (lf 10671480971) (lf 116559776604244) (lf 10671480971) (lf 10671480971)) (node (lf 173727132631092) (lf 8855446060660679245876) (lf 173727132631092) (lf 173727132631092)) (node (lf 1827019) (lf 7674593206973476683784) (lf 1827019) (lf 1827019)) (lf 17248985325)) (node (node (lf 2293780) (lf 927851487487967304) (lf 2293780) (lf 2293780)) (node (lf 13893181639) (lf 9371954907919625748556) (lf 13893181639) (lf 13893181639)) (node (lf 1990891) (lf 9002812830075578630164) (lf 1990891) (lf 1990891)) (lf 3424537)) (node (node (lf 125906229436549) (lf 8855364976076177129488) (lf 125906229436549) (lf 125906229436549)) (node (lf 8707854109071898132620) (lf 950352989795991572) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846266603) (lf 129754720993328) (lf 16846266603) (lf 16846266603)) (lf 3408201)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 127555698213000) (lf 7600869293167915466782) (lf 127555698213000) (lf 127555698213000)) (node (lf 44535523156041) (lf 114359947386960) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177901) (lf 140753059119208) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403029131) (lf 878300893047848976) (lf 10403029131) (lf 10403029131)) (node (lf 7852171285) (lf 1008918478260535372) (lf 7852171285) (lf 7852171285)) (node (lf 134704470204565) (lf 17181696048) (lf 134704470204565) (lf 134704470204565)) (lf 16577896691)) (node (node (lf 79724190736521) (lf 1008913530995081268) (lf 79724190736521) (lf 79724190736521)) (node (lf 140200551866527) (lf 9371873833230728282170) (lf 140200551866527) (lf 140200551866527)) (node (lf 14832804045) (lf 8781316788803793485836) (lf 14832804045) (lf 14832804045)) (lf 9445881521099197104318)) (node (node (lf 1288081174635470874) (lf 6641539514444890226704) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 114912455614661) (lf 936823494854443016) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241445) (lf 107762877497392) (lf 15638241445) (lf 15638241445)) (lf 3326245))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 7822284265248361283614) (lf 130303739076749) (lf 130303739076749)) (node (lf 62128917192777) (lf 101166076289060) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503584177088541540430) (lf 1153055660998295662) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 112709673787531) (lf 810734797835231262) (lf 112709673787531) (lf 112709673787531)) (node (lf 1098979476296204436) (lf 8264979113515059462196) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1827015) (lf 1099000917779185732) (lf 1827015) (lf 1827015)) (lf 16443547829)) (node (node (lf 3422724115) (lf 954870335869190202) (lf 3422724115) (lf 3422724115)) (node (lf 581699) (lf 8855355995265201438784) (lf 581699) (lf 581699)) (node (lf 193520556818512) (lf 1153052355886694412) (lf 193520556818512) (lf 193520556818512)) (lf 3195139)) (node (node (lf 123708011454623) (lf 1144008873016803344) (lf 123708011454623) (lf 123708011454623)) (node (lf 5167996939) (lf 1004396184787566604) (lf 5167996939) (lf 5167996939)) (node (lf 16577798375) (lf 1044949473497514064) (lf 16577798375) (lf 16577798375)) (lf 3195187))) (node (node (node (lf 4764852231) (lf 3375473) (lf 4764852231) (lf 4764852231)) (node (lf 16040583311) (lf 837768498280611892) (lf 16040583311) (lf 16040583311)) (node (lf 123709085556937) (lf 140752454991910) (lf 123709085556937) (lf 123709085556937)) (lf 9372026984762366017742)) (node (node (lf 43432789811215) (lf 1144003926154002462) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015911276715) (lf 7600977391653600460852) (lf 105015911276715) (lf 105015911276715)) (node (lf 680011) (lf 1152998479547695112) (lf 680011) (lf 680011)) (lf 2089211)) (node (node (lf 117110136283283) (lf 954868685058244672) (lf 117110136283283) (lf 117110136283283)) (node (lf 117111478853765) (lf 8265069196502723313736) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 855771900063236116) (lf 942183) (lf 942183)) (lf 3260685)) (node (node (lf 1351717) (lf 9371783738148436525072) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947084) (lf 950352989393338382) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257865) (lf 1098979475154960420) (lf 15638257865) (lf 15638257865)) (lf 3440961))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7718002739) (lf 1144016571477246010) (lf 7718002739) (lf 7718002739)) (node (lf 1728595) (lf 1071979318270083114) (lf 1728595) (lf 1728595)) (lf 141303419363565)) (node (node (lf 13892837519) (lf 123158389948512) (lf 13892837519) (lf 13892837519)) (node (lf 69823350956091) (lf 7527136375461634375738) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056403) (lf 936849886690279432) (lf 2056403) (lf 2056403)) (lf 140754267570412)) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 13893165191) (lf 8855446074954330406990) (lf 13893165191) (lf 13893165191)) (node (lf 1990819) (lf 8707718968091217477652) (lf 1990819) (lf 1990819)) (lf 3375389)) (node (node (lf 1368199) (lf 8855446040869469945872) (lf 1368199) (lf 1368199)) (node (lf 44535523106831) (lf 1004407180440879124) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040943819) (lf 1044949469739221040) (lf 16040943819) (lf 16040943819)) (lf 3375437))))))
set_option maxRecDepth 524288 in
private def p32811 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf5c67c81d303ae1e8c3a087ad1dae0b3c1434ef799ee3b762da8d07042633fa490c5f11a151cee39d800c87af0f5c67f4901820e09b244dc279059e0bda3dfc19105cd0f5e67d8205042633dc68381d10b6a24041eb823919ba095412b8d0119ca0c9c02e810703fa1e8444087b304d90f5e480860111361efc16782131a0e075c11b801101420f5a480c20519ee07441098d0719f6342c335892103d60ac41518d0d19fa162434e889b0bf6342434989011db9226e3df82a319fa0b4468082af19d204fc0f582cf0426341c1028cf70b6a074467d81d7046e3bbc129809101421e8c672813519ba1d0402e8107113600cc39f800c9243084c6838cfb1a1619ac3df82cf04f2075c4908a6d0d2616942fd81f9002208da490c2131a0e33ec685866b0f7e09e411d82391a121a4c66e892119fa0b44680825319ca04d408389ce924309e41098d0719f619ac4908587059e081467b81d103ae3b7434d82888f7f1efc67e82a31dee084c6838cfb1a1619ac13c8ef9047608ac3498ac09df3084c6838cfb1dee342c33587bf19fa0a8c13c81d714da1a4c2d28ef183f201240268ef119b93bde1098d07040a33dc2da81d104f233ec12b8ce500ba07f43d0873d0fa60954779cd01064e0bda3dfc20519ee084c68385b50f7e1cf43d08eee908b06b467847bf8f7e3bd41028cf7058234041098d0704f233ec0eb88451de601240fc85a51a120954338869314d93bd61028cf703a209e415882af1a1a33a434e813f05013bce66e8d0707ae0134778c19719d121161098d0719f608ec0f58d090ce221123dfc20519ee084c68385b50f7e1d043d18eef83a207f4160805d1a02094c6724eed891e124c6828eeb86823ba61f8836e87df133c25243e787de0f9c2844ee782f61d4e3a9877c9dcb1ad41e78ee49dbb17ac2d8860b0aca2134440883a8e0f0bdc76e87bc8dff1bfc27987069dcb123c249836f1a093b8e03784ca9dc30d041b74edf90ba21b276ec8810fa53b6e12d8d009da3182c137884f1d77220c3da4e6383ae3aea13dc25f19c909e6731827b1da209e467e48558e9a2152768ce6304f60b3c14881d71da2051c674829f1a1a1a841444ed19cc609ec1678edc9d7322043d04e6383a233dc47ac20519fd09ee67f8e6319fa0a4447a827b047633ec1098d071a1219c41028cf70b6a0b0468088450e7a1e8412981fd00ba3392422c7b31dc109ee47a82131a0e081467b85b51cc633f467c8ed704f61eb43a087a303fa002475c8d090b0e211275cce6319fa0a5c76848f59cc633f447a804d052a33a247ace6319fa0a440eb81f90b520a5c68647a58e8a1e921ebc1d703f216ac68285a51a1233ec66e83fb07ae23d475c48459dbe17bc3d885650e9a2112731c29103ae398c674804d1db607e42b58e429dbf17bc1134edb9cc633a40a3804d0522075c76d8cf91dbe33fc102821319ee341c76b85b51c861eb43d7857d0d361a8437687410e8a34343d1883f0b1207f475a800900aa33942b280290be2064c685825f05d13b861378325059917de2fb85f90a113b7e7318ce9028e3b7614881d7050d3b6e7318ce9028e0a440eb822b050d3af63d088810f65398e7318cf91d7a08e476cc19719b93af61488ed31d79398e67d8cff0426341c76c8d090bde161c33882270f561cf44268e629db30a7c7684ed79daa089c66e85ef047e342276ac09504493b4e0eb85a90d4207e4009828a8f871e8c44187ac8e931d243e14ed19a1a1bdc6874ecf8f5a1d043d18eb49d9b0d0402885ab06d53b2e1a080510b560db2764c8810f553b1e3d18ec591061efa1fdc52307f51d8641687608fd721c43f54ec390a23b06438879883d3164401c81e89d7f181405682369d7b0a7c68648f58ba223d40fc85a51a12095c338869315413aee1438289002615ac0fc4eb999ba339409a810713693ade28c84cd0a9d3ad60e9805d03f93ace44487889d63168c37e4eaf895a1e3443c881e9d5b1a8415586c49d5733d414d8ce89d5301642da81fc9d4f02b428446478b06191c3154ea5896212bc05280a90a113a8e36a832910ee21e43ef4ea18a5e15242a3871b0a06104a3a8c87d0ea21dec0bc4e9f90f61fee43387fa9d3b14bc268846d0a9d3a6e50d85d914493236297844d078610521d4c3a90742132a5e2cc8f191a132a5e1cbc3178a132a74cce990cea19cc70d4e999bea19bc6fb4e978bfa197a74ac2eb1d271bbc37685829d2339840dc83b9831a00a21d9c3b909660eca747c341093e169c1b745fd8bfe17f42844e8d90623a2e44288149d13145424b81991d0f205c742c8790f053a0e28881990a761e0444288309d030ef41ed4e7f86422c9273ec53106ee0f0c22584149cf708ac1334e798dca39de11582e89ceb14bc2298e7386ee1062738c3770a5e114c20a4e6f8dd61c7a736c52f08be146c2a64e6b8dca1c12734c17b1ccf1e2444487729ccb1c34172c791106e2242171c2e50a0e0b8a731c5ef0c1539860b7818b0371397e2cd85e69cbb185431185829cb70bc453d4e5984d610f405c811a9caf14b40c08e4e9cab185c31285829ca7063c0d94e5184f20b12727c301033d134e24084d309313936293850d0a79392e6858d090cce33ea724c527088a14fa723c50f0a4e10ec29c40a3813e028c2844e4583a60b4c1134e43828e0a2a720c1cf03c9) (ReplayFast.packedGroup 6 0x3a823ecc85d0fb1214636f8700909b025c11448458a3212923f6c5911c811f4e76487948f9320b43f6474f9d721e523a6c379076d1d160a3804702c5183e2f7860e8e7b198c39f43d7867a124c1aa400980120f5c67d800904a209346858d010e7a19ac1068d068bd3025c31d43d799f20f5c3ca88810f5617a404b8ce504ba09646858d010e8317c4722473d87ae0c9c3cb8ebb04dd17a60038cf5039e08a431d85f105a63b6c6854009801222043ca83d7800e33d40e782d91a1a0a9c2f48d090b22078c0f28eab005600f40a383d71a0917a60ee86a1054e001c67a81cf092207847218eaa892316840038cf5005600f401c80351a0a33a466e8341093e3ba216cc1cf0b2a0a740f1400999ee09dc0ee800719ea073c3d087ab0bd20a4415282a719d2343401c81e10f3221c4428873d0e9a33e43a082db05a60b646808491001117ce68585b90be22e82248c00719ea073c01c81e10f362174436859517462e7c3a282290ac217cc35a8491058a13ac3e4888510511d160038cf50b2a073c002809503fa33742af85b50d6a341c24985991a0a012c7764009800e33d42ca81cf1a1217bc00487448e9b001c67a81cf007207843cc887110a216543a686010bf61d123a6ced9000e33d40e78cfb007207843cd885d10da1e6443888510f2e220c3da8595014208dc11e8d090e8a095412b8d0119ca0c9c02e826d03fa040c2ae855f0c1e1ad41e78493019a012c68247459a12342c725873f8bd6182a39ec00719ea073c67d8ce9007207843cc88710fae33dc16787410e7a33e22f4ccf719f607742f4828705161a84686800719ea165416781cf0e8233e416f8d01064e0a7439f81e28e831eac3d08227044a157400281fc8e7b0b3c16f8ef28bd31eac67b8cfb03ba001c67a81cf003e004c013814719d200e42f48741051215ac2bb869b0d4234342ca82a103ce1e643cd887110ba21444368745046e001c67a82a10b2a1cf46848ee50c1d1d160038cf5039e1eac67c8ba1044e08a42dc80971a161d146724741859e001c67a8ce90072073c1138cf905be3404755832703c21e5c44187b504da040c0cb8cdd0456032a2f4c00719ea051c67480390f561e8467b8cfb039e15642ae81fd000a017467285e9059e18ec67c82df1a023aac19381e70e7f1e6443887d705ed18ee0e782248bd3051c674801f03ba18ec684800719ea073c2f4873f19f217c4685874504491cfe11b873d847a3b6231dc5ef0bd633e412b8d0a8ac7133c26543d7893e05aa1b7c1cf03c109ee003829319e909e60278e8e800f23d400341ad8e9a21ba09ec193032200a2019c30f05c5001e1eb8cf903a609e467d8ba319ee33fc1098d070b6a211413b82a3006604f41938d01000e398c167831b044e280c3d68741058a1e8c3e58eb50e9e1e340d0400787ae33e467b8cff0426341c2da803317421cf44268cfb000e08fc68486710b0e182a003ccfb027a33c41938d0107ae33e467b8cff0426341c2da803317421cf43d9800703a6337404a82290f5a1d043d1885903fa3ad402a8ce5035a09ec685866b04e218ec08183fd020109ee67b8cff0426341c2da83d719f2074c0198cdd012a08a43d687410f463ad46728cfb027a0c9c1b7413d87ae33e467b8cff0426341c2da803317421cf43d98cfb04da09bc33586711a16342409e823f19ba041c490827a827b33fc1098d0707ae33e467b85b500662e8439e87d3108a0a8c44d8e62806733fc42282a307ae33e40eb85ef1a12169477883d719f217c468585ef1a12158c4228cf719fe084c68385b503a608fc66e80951242340412f8ce500ba3ad43d18ef90e8204f40a3873f006524860f68cff108a0a8c67b82131a0e16d400383d719f2074c0eb82d31dae065c3d68ce90e82051c72187a30afa07f402a8028908b33dc67f82131a0e16d41eb8cf919fa3b3c3d687410f463ad41608ce51a02248467e8cf707ae33e40e98cff0426341c2da8ecf0f5a1d043d182c11a023ad467281fd00aa21643d5873d0f66001c67d825f1a1619ac138863b02060ff442281009d9f33dc67f82131a0e16d41eb8cf904f20b5c767492184be2482767c1d3044e08942b08005001607f476382809743074c3d087ab03fa0014114475d91061d72019c00d006633a23a2c2d306df097c680427b84f63402004c229012e09ea003ccff000e33f4004801f0022075c15181f90ad60a2a003c09107ae33e40e980070f461d043d682d70449001e0488ef7001200441eb8cf719f2074c13c8cfb03ae07f475a82c1000e339467f8d0101ee084c12f8d071a1619ac2f882290f561eb43d7873d0e821d143d988590f8209bc31c83250e120c8c16782811dea1a740fc85a91a19002667b8edd07ae002467e836f0f5e1d143e087ad0e8221643d187ab0e7a1ecc67b8cf903a609e467d8ba3173e07f475a82c1000e01846728cff1a0203dc109825f1a0e342c33585f10c7209bc384832506460b3c140869d095a1b4440e883f911221ca1b7c3d719f2074c16b8ed6801302441eb8cf719f2074c77b80091a12091c2f7809d04523b3c67240099dee07ac0f780910046007c00883d719ee33e40e981d717422e9477c81fd1d6a00246728287051602a405282cf0dda0ba434d86a10a12089412f8d0d0f5e342c3a285f1107e15942c98d0507ce14841b74ef983d6)) (q (ReplayFast.packedGroup 6 0x14b40cf45cd8b9a0ca27efc14f1db53f7637186e10b051fe643c87f89fb318647ec47e58e4a1b7c67d47878fca1e1a7c2c51d1f093f6e28e8f2a9fb3184c2c14fd78c9e39ca7eac0f102713f4e17889ae9f1f1b7c7c74fd18e4a1b7c7224fcf8dbe0c847c04fcd8a5e147439885509f971b544398d07911214ac6834f238a5e3c8a7dbc5330c9a3eda722c5331c893f261788a728f8321c43e048878ee622244438fc49f8f187437f4fc58dba14ac184870c9f8714447de4f919f2226c27e0c0b91a513efe0c583b89e5714bc0de8f2a9f7b1b741858d0c9dcb14d41bb84571dc93eee1ef86090e053ee605883de9f6f0c8438f47f590121fd2739c5351ce53ed61bf80c5818a00a2739c0ff1ce5125e24084969f6702e41de83de8943128476c835d0c553ec60aa8faf8a2a3eb63598b9e9f5714bc2a8854d1f5311c40e145f38a5a17ca7d3c5f51e8d3e961a48e2e9f470dcc1cd4f6b8a2e3daa7d0c87710f2218a7cfc1d705713e761a483949f3710e421f842d15062a0473e8a848e970034416874a9f2f1b947cb4f118a2206042968f109f3302c409a4f97863a3e027cac0b915453e4e296830d033d3e4654180d1017210ec6944f8f85f23e0277ac3771de93e361cd8f8b8ff61de27c4c0f51ce11dbe3f2876e9f0f3c0c3b54809911220223bec77d0a52101c3f2880e9f0b1cc479f4f818a663e020aec48102ba1acc28a84989db3121c76c4f838172109408d455f890e157a7c0c7250c9a1c7a432c86710c93dfe291861d0df91f8e29387e29efb0d7425043ef890e148436083ee9ef71f7419447e38fc63c5a7bcc6dd1eef0c2c732c52b1cc93a1628b80b90eef1ddc74281989eeb1aa43804f73829e05d27b8c16102be00a27b7c5d907353db629087049ed702e40cc4f698e660cd27b3c3c30a113d9630487049ec71af435b85829ec31b4414f81769ebf393435987989ebb05dc7adc86f0da13d6628a8157173d3996732819e9e7314cc3948f389eaf13cc27a82e6894b121c36084a48be7067c2f983289eab035c76b4f538a5e1cdc7954f519d1621d27a7c73306711f4644287d09e9b20fc16247c791121f1a7a5c6531e8d20fe41f87c69e933404439481d911220742564f478d8e1b242c14f458e021c0c2fa85a10c553d0e2748cf88fc71f8c1944ce989d233a27a0c6a90da13cfe297846b09a2153279ec88f101b219c4064f3b8c3a11a41fb4f398dbe1c7279bc07d02f53cd63608f338a421c02798c15702ed3cbe06880b91a553cb618983369a13149c36e83091a113cae23885529e531cd47914f278a6a0c7c7294f258e4e3c8e28e85509e43176436a4f1f8dc21c0278ec51b08ca153278cc5351e313c6e220853a9e330c447294f178a2214f278ac0f103993c4e27a85070e09211624388449e2314f441c819f0f271f943c94f0f8a36119c2a74f0d853a3772785c2c50f9721e43e54f098a2214f4783c1771e0b20cc781c8790eed3c0628e8eff8dca1c0277ec4ad0ee6222440e4efb84ee0b9a2e6c5cd110d3bde29a8ef69df311046e34ef78636394a77ac64b08253bce29983190366141c38e4d0b860e3bca3c4cd0b0f113bce29381891d6e067a778c6e90dce160a777c04702c6007c0694eed89161b9c3534ee98a661bac18f87229dcb03cc20a4edd890e147c2524edb890e129276cc35909413b5e05881309d9f121c2504835906e20d2143c147050d3aee3c087749d6f399c0bb4eab8a660c8432687209d4305c41bd84ca9d1f14cc190871c9cc714743804e4b8ca619642c14e458c9a1c6a322c6410c8a160a686c52b1a11342e444882e9a1314f441788891a0f221c3864b9f89022e7a3e7c7e50f9d1f8e41a88370fc534164178d019112221a67fc105033133f63728cfb8a4618743814cf98a560c0c3864cf7831e14d472982e702de0a2a674c52b061a1c32672c377076d2e8e05c807d19b12e861ce8815902a1fde44287f6902f21e440b4b9f893205dc47ac815110a1dd23dec31d0e391eae40a88850f151e862de871a8f2320dc3c84781910a1e023ccc6d10c7720d441b887c8be71e242e6c8890fb915862978eb683cb00f40f2455f8a3e0d64251427b879639c20f0c5cd0b96132a005c04701a500263d08cfb0be634040048cfd000e33d40e7827b0f3233dc47a8d0703c21e543cb888111061eac3de87b50abe0a04005863b19f20944685866b064e09ba2afc27b19f6001c67a88f51a0e07843cb88830f6a1e5444088570f561e6467b87a10be634040e785610abe089c67c82511a1619ac31c830304dd24862c8860c91eb1e6467b820d19fd226e117858290df21f43bdc8370ef509ee004827b19f91e862f98d0100120b4467e4799801233f42f982c11a0117ce0048cfd000e33d40e785f319ee093412d825919f2342c67285570f5e21c43cc886e8be7002467e800719ea0a4c3d08cf9000e33d40f084910f2a3394440825f0be51e860048cfd04aa342c2dc8eef0f4222043ca800919fa001c67a886f85260782004c00919fd21b62fd80a1047a08da3d6c26d01ab3aec3cb40d181a2004406a47178e2e1b2a2abc5f1109907860038cf5039e0782248c05d039e12440fe85570aba078c3e9884c8923073c3d087a31102220c3ca87ad03c6156442641e183c60b640f085911a1a1244684485d80d6132a42cc4b3096a) (ReplayFast.packedGroup 6 0x55c54385210d82407425484cf068e2a041cb839d06e61764542845d15150b5641282d5204a11b4238845b15022a2c5428f8d8bb20dcc7c6817aa04b4044544502189523b3415f482585aa20942a081bd0a96119c236847108b6151c5038a8315022a2c5428181077a0dcc7508a87203a05dc3b98eb31012067c20182f90c5a18cc54686df0e3d40760a781551db61b045304ea18a2e055c79883491d41209616a8a890ebf14fc4198f030ff220c4400882f1012144447688e91e6205dc543814f02aa054c0a890210a42298454586c108de117423484a915022a14541834700f20dcc74083bd016a0e541ec84030e96214c39e46b18e962092252c4cd09490b5680e86b102f61dec43e82d5150e133443b873115161b542ec8009011a2a0216ac1bd140e06040bd87731d66067c0ce87751d161e04781852d0a3a040c240851502ae125c0ae8c9103320d1c01b8129011a024c5408349150602ec1fa875f07761f6427582d505ed407654485110a721ac60d681bd09aa281a356c0f5083113567488a87099a21dc3938a8d0e622a2c0c0852d00ea23b4474901d14c205540bb8f5d0ee61dec64886b10d5a3acc680887d09b213540ce86d50e16207402b85d30bb218cc317874710494076266851d0d823b6c0a781770ee63acc7c94e9180ea3a2628a81571e6232460c08e90835b4094330901d150e2a2429f88331e0620ac41785110a4e01d40818177029e055474481ad15011eee1c5881c835b1b4436a8589071620742418c910d6a09d40d687baa04b40745438a89204a2a2a813c59d06d5409629f88331e0640840bb50238cc6100a810c521029e05547ed8a6115021b0480fc4cf1db54076544901b8a7e20cc7818f30a03320ac36a501791ea05d2748c7730eea3acc3c08e909d1320c4400882f1012133c2f290050abe0edc1d98a8515060dc41a383bd080a3a241ed50158d5212a2809c601046d4046803817aa01f01442d581f8a00f3c0c803500d8dbe1c72805c63b0a7d401e419853e9fb720ac7904f998dbe1c6a796cff90e353c6e1de84029e133b3c76d816106d53bd6027836a9dab0d240ba8ea191ea125a748c19d03323a2606b8f989d0718cc20148898b3a0d9a442c6470d2d220e1bb83ae9103010402284a290f301a426548778a321532438c3d9080620243ff486b8a52401a250c4870941191e2fa864690cf149c78448578a6a3a42427c4811d1121362938e829097115477a48438a4e3c6a420c7291e5907962cb81e4907b14d4750473d8b0e1cf241bc1d11099074e0e98ed483d3073c0f4453f8a4e14fa140c1d5050107f60e881fc8453074c114422583a60892113c1d3044d0d4e19e835286ab0cf41aa4351867a0d421abc33d06ad126e240849a83c7073c0f144058a52101224cc4810931125624084948e1b14ac38641a38a5a068a0cec52d0339068629681a08e1714ac38547118a561c42205c529081510262948408880714a420144078a52101a0f3c1cf03cd1dc641b87708e8721c43a1475990e21d62411c883104520ee441886a8fd3220c3f447d591061f523cbc8830f2d20b6441884e900b219c402476d90ce1db23f8c8790fe120ae43c8876903f221440f4141910a0502400c8851001208644488208fb71f6c42547ef8fb61fba3a3c82d0e8d204641688108ecf20b43b3475b905a1d6a413c881104d0dd644083748e77220439d48299102215a3b1c8810ec515964208564904f20ec2b2482590861592411c83d0ac913ae41584ea9043209c275481f905213aa256c82109591fce41284ac8fe3207c2564771904612b21bac7f106e91d1e3f9837482831dc40a0400d8e8e00323a1c74300193dde36e81891eed14ee293853a8297052c1454ed9899e147c76c470f8a561c3a727c52d1c9d3df62908f7c8f4314cc3d04f0f8a5e3c3a7ebc7311fb53e0622a8fd69ea71b7c7c04f2983823d4a143c1dd050d3c962998f249da714bc794455783a6155a756c5a91d590aae1558ed29cdf14cc73741f983ae07e21b3c34106cd0db61a0836c8d4f122c35345538a5e154a2a8c52f0aa1153e297854e8a9b14bc2a644a9890e12a2251c4870945129e24384a6879b0d141e6436986820da21b5c34106d5105629884148aab14bc2aa423783b608da20bc531082d104e2988412883314c420c441b8a62106a391c5330e451c6e299871a8e3f14cc38f4cf5800e33d2146c1dd05190a3e0ee828e85170774145428983ba0a22721c1dd1c8506de29a81b6836314d40d84e538a6a394a0d9c535036506d629a81b48e3b14cc38e47218a661c827f9c4d11fe53bb63638eec90db076c4364ebf83b63afa736c4d11cd9398629a8e609f373e6c545500981ea32320dcc5350371401e0ce84e7080940161bb8457076d3e6e2168f9b01ea2a1229cc52702f63c1429c5001a0023932801c3c307ed400677388389fff3d243684ffd8dee0fea7fdc46307613df624386bd1ef91e8636487a09ff31af435b86449fef184c7a34ff58ba20eba7f9c52f0a36117c2a74ff18a5e18b43198a8506ee114c20984f10a9d3fbe3ba81749e3b14bc78e4fed86e63a041cb87f78fee20027f5c62d0ced1ef629986eb0f793fa640a83949e2f149c78b4f519ea21b4a075c0e701d600a229ec5270a793f9e0bd8fe590de1b527f1c3c31fc3146c22683f2833f))) (q (q (ReplayFast.packedGroup 6 0x17941ac8882a0db140c3824f8d830603544d884531fe22a141de877d140e05dc3b988091a02101c7c6870e8efb037c3be817697430d242898ba1092d3a26540807d1d1141ae7a08ed8a0d30c2c0cf50658d52126280bc04b06d51a963528e429f1b035c17c81b49dcb14ac3b888910e153476327841291db100c79e870a91d3037c0ba88179e063b922a3c4c90365150680b8498830703544d888ed11d2347420e88170cc23e34540807d039a15042a3846508b22a0c54280b90a2e3fb41a4834d150e40740be87750ef21e043b6819903061ee27f7c50307f13e3640b8d1d01aa11ac0e64e918c121a423dcc119023a037406d826f0e961ee240bcd1d083a03544d88e910a5e15042a585471f1a2a0c40b8a87090e145c05c901d20ca1e0c3c28781105620148348a8508a62a0403e8feea0d33a04824c3471e823b3a7adcf411db5205e7c68a831a3a3a442a585410a5e03544d88513209212ec05c815720ca1e0c40b849709320d243548a811a3a3a44229854b0a823d6a833c8050f0941267c68a831a3a107406a89b10172055c8248a8120c701f41a49062a0933a44824815701aa26c47c68a83017234742a585130a822a2c2298a851d1e2a343198f5b0d521264409881b1a021e1c385904f89d206627adca8b1eb62a12747c6df1d1d3d6e380904f1eb63cc2832c19902fe061c82886e514e1418e8218fee9f1b34747488a8b083a03544d8845f089a2a04542807d1f193b9e77387fca0c3018c047505f81be21aa82ec08f20b7006c0b150598642415e375871ca0ab20343c7505382b62e7a828c7030e0214242d085f90c55413e36b86df151a3fd6319870a9a3b03544d88e911fea3e143988877150e413c54180d102ae02e468e504f81aa3a447fa851d0e6221dc54389b11f0a2a0403e861d0a2a055c826c17b173e1dd43548e8b0dfa125c281904b868e0fca824c0d50385411e28183f707e6012c1b64ff581aa2a2c4d88ff5150240fe03e90098bb23f9a7face910a3a03540e19009151626c4268903f150602e421e8ff5203a4112821c5170f02200482150458a2e3d740bb86a90eea3b3c3c08801068e410e0cc84e707b541062f18ee0a07f3a4428e84d10a9a03540e190091fea157c76c83590dee40f61f983fb078e011c0654ff5950e2a342958ff4a077397481cc3c507e540d672e8704a067100c818c4e50e153fd60ab851509023cc43b987750ef62074745887d06e2125c36a83471fe9402628e87270dbe153425a8e8e9fd308cc1744d399d663404674cce91f2534765438a8301aa26c4540807d086e0d2466e8d1d1a7201041b44877899a21da7dac18f03713e2600f81629eb71d4c4494f0f807e0fd240ac81509293b963c6880b10d53b567ad817a9d2303540e64e898bb20e741a381750d9a053c80a4c918dba1c32423c6a91fbd10462fe84110799208e1b984048733208c4234389808a0da206ac0d5083a3b941c48a830732147474e855315021cc421a8a8a91df02342f2813b02720ecc025809d01a50e661c48a831dca035420e81bd140e145c1cc851d1f0a1cc4540854d099a2a1c0ab8e911da90e661c48a831dca145c0de8a0701aa1074545843515021344046851d1d122a1c80e8c9102ed0e2677280d5083a146c1c485530e623c3c2598ff315022a2c214900915090e2677280d5083a23ac47783890c3a1cc434c85e10bba3f7467d43899dca146c06a841d15163fa454283c31f122a042ec838900ea04940948087191a0fdc1fa84b306e2168c1a3839906da1ff480e875302e90e2606a841d1dca146c7c48a811fd22a141e181bd140e060429788eb11de3a245438487099a407443b8727151a0e241858a710dca03d42848c8d026a027c0c88fb4871314b40cf8e650f1a138478187f1071205d27c4cfe9150a0f0c7c48ee49fd32a2c06a84291fd22a027feced906b23ff27f4cee5011a134428d8e89150e3b6480e8f9b8d523d72744cee5037a281c06a841d1d113b9606a841d15123fa4541843308422a04542808d1dca03d409c4ee581aa2a247f48a8308662a0420e808d1f3617941d98421150a071c77280f3079604d402580d29fd33e6c54480d5083a40c45408427150a0f0c81a8fe90c3a148c1fb811f206540de0c0819c9fd3144409c80d701e63fa4503503581aa2a248188a81084e2a141e18f9b083a071c07990338c9e105a818cf9b1512035420e808d0bca0ecc1a38359150e143472688311d1640be0ab8496a05b14447f4c53d030220bc759819c9f372a247cd80d490330d2424b83d9100a20623afc1fb0439129624b8e8b106214ea16ac5131fd1035616a875f01aa119c541846d150211c4545845b150a176481684a502ed3fa61a48fe9092d40b61b983bd0ee61de440487fb08060e543198349151a2a1c2668f24894b053c28e815702aa2a1c2528a608ebf1d7c5448f070a7d20961b98f6e8ebf2a2406a815514c214fc41987f90ebe2092815c16f005140a6282841aa04b02bc01450078fe20e1c24b4fd58d8212a20d6c5a706d5035616a80d5035a36bc6788217011a36fc54085d90a3a2a2c398855289ab0f0c20941ad80ea0b5406a84d51faa281a06aca8901aa06b4803817c81ab06b416a81031b5e33c410b8211011a36fc6c98da11502175c01c85d91c82035413a4e8d8a763a3424c4825829e) (ReplayFast.packedGroup 6 0x22e67c2851d0e6e055c0df85151176285450486df173e3a843548f7f1415191e0ab81bf038214544de8a1303021504354851d0e6a3bfc53e909b20d21e2c3c687811e0606640ba80b900fa2a847368a968c5f22e486d86470c5d2a96291861d07e505b60ab8d7c82cf05b4009816691fb340464846478a56055c28a848101aa02dc47f88fd1e622e7c3b987750d521acc759881d0f022004535908106e2284437f81bb0c12187430c89bb153e02e40cc817f09ce061c1ef8a7b083a10943728eff06220b9c55284f1050a191c209462f84fa18ba86dc8b904fa035486d81570a2a02dc47f88fd15623cc436f8b9f0ee61aa43e386ff0c323e3479c871b05f2191416282771dd9436e0ab8515155e2acc36f8f31173e1dd478186a90f023a2c41984970a761c042918aa108760f544de81990376060450948b984fa0354399862f816e2aba13ec0d50c5e22e413e50d98e6a14740df8a0f11ee23e484a8a7902f6399c3be50958dbe0c4c84a8efe84fb1cd428e81bf141e198413e8aad21023ddc3c68a791056435e7a08efe84fb23dc47c86df19fe09f453c877d0f1a20ac7a2cf410e0133fe36f832b1e8a3ce438087030c2a16847a348b981aa22e431745418302055c28a85410932204c40d8eb30f0e33fc0ce50d590421dfa868c77702e922ee0ab85151e622e7c3b986a91d663bfc3be885114fd22e60ab87350a3a14540df81c12136429445c88bb133a2e7c35480b321a1429639a851d0302055c28a9081061a1e2c7328e8b0dae3dd424c509b8e6a14740df90a5142a1b7c84d50d19dfe2812852d0d10dca1b7c79890a50ee5434639a851d2137055c28a8f75173d23ee7988e67210118be06a862f1552144429e883310561b4436a88670d5217440aa90d08faf055443347438092032a0a0c8fb14f60bdc77f8f570fae09dc0a087428c5f18bc28a80d502ae02dc7988fb10ee61dec5358b9f0f8e340443e86d50ba2176454a82cb213635f486a8ab11f8a29ec17b86e5031e0c4417387d705523b0416c8de0a1ab0c6419a509b859623f447f8729065e2ac47e28a7b0dca063c17382e904ee0a0c16381fb0466426a317c0d5016e284479887731f623acc6808a6b0efa33a453d8ab105961ca413ec313066902de0ab886681670c2436e81870a56055c28a848102ee1dcc3ba87c71a0220743c08e8b058a0b243888199092e09f413f80610b7618bc05b80b30b261ac2869c5990dfd434653490cf8596421a866c4590c9e1a5a865c4f10a9943261658334a18f3c0c0ba50c59a7220ba861c2c50f8e1dca860c3450a1142fe3268720a17b0e1436950bb8e5a42e618990b78c9a39ba85ac63b1c9942ce1878334a163143429d50af8c96104a856c7891c9942ae172870ea1530c5c38f4f458dbe0cac7a2871ea14f13240dc50a59a023acc674877d14fd428e4178eb3033d428618b8f38a13f1f343e58791213b2234674509b843e02140458028a133177c2f18582a12f07fc10c50958e06168479c8fa70e3d424e2d086c4a12317d42c1508f8ba2421a846c6eb05cd422e06f8118a113037c0ce508790663c0c41787c702ee05ec0a780750576087c13b908583f60b1a834c18920d11fbe3f7879e8ca3195c3288582a107168c1b5508183023e4a83fc0d705f206da83ec181033d1b361ca8e9f0d9941061d89041076d208e06f8822a0f720843ff40f7831a03dc0d847718ee221f283cc7f1111941de1bf80fd19193e0e7c1866707bd41d63c9887ea0e7187430c836aa0e30274065506f8dd61c8a835c4c5076d417e36f8704a0930ddc209501d90561b427fbc4e507bd3fc641586cc9f1b18647fb4e7d877a2082546c61d08d21a62545c04b06d12a262d3836c950f0dcc78d4a8586da168c1fb4a83837203ee07b80fb00512a061b9905e94e33fbc3824a6183fe01ca503c7890a7526c6204810b0cf5220e2d58ee08efb0c1c0c1c189033d035606a89b10306220c3be851d1f0a1cc454085510aa601f4266841d08ca11645438a83150a145405c83491fd91df6441818301aa26c4545877d088610f45408ff315051df65458a891cfa060c44184cd1e4a2a3428e901d0ac203544d88ff308a63fc45418a85077a41243608a6105e61df47c68a71031e281a824cecf068e05dc81ecf910ee92a265458a891cfb2a0406a903f13612a2654381831106147454584d11e4a153c54680d51362060c4418ff3150602e4268851502ae3cc47c6877502fe23ae3c08198910703544d88a891cfa2a1c475903d0882220c2678a80a07b2a2406a89b10a7e20cc781906b20de03544d88a890a7e20cc41588311cfa2a1c29088eb099e40f454190491f2140f626785210c3a11842af8359207941be06a89b1151214fc4198f031cfa2a1c290901d099e41ae79b8a809d13131420d48eb9cfa2a1c54480d513622a2c222853f106620ac3fc8f030a423a245448a8b1cfa2a1c29080d51362111429f8831030623ac267901d20d62a0c06880b91f2234ac42683470e7206040c38ecf0dbe281c53886b70d820c7c67b506b95122a2c06a89b1088a14fc419882b1cfa41ac5434f918172410a73eca89030603544d8906f20361074220842f1f222a04542861d0a4639f41e183f707e602741ad80caa0df03544d88a891516111480d488381aa26c420e8441087610bc5408a83150a)) (q (ReplayFast.packedGroup 6 0x2b5c03a83b500520b1c028875e87071ca437f40378a1a120429381571e6206043b987751e063acc40e87811d1620cc0ce8199092e42c41ff805f012600dc084838307aa038c1a987e90ec903be1bf80ef0829450604683b0a16b42d4368513f943a108450f513d8ba21d7a87dc5770d89426e04690fa99f71ccc67d47cf9f8a1f3c84d513b84ae06e289ccfc514b144de0c5816f036544d63f78352a21307ec1644faf82de3c620aec0b31f5e06043eb9135221205540bb90bd0eea0c34745815d170544d687e8fb11641442618987d701660b2c394909309ea05540bb87751d16057488451338456091a880c5230c521c0a7d7c0b322020cb40aa8faf02aa0bcc4338a551642063c884ce7915514406880832b221144c623788eea20302cc7d88337224a0bcc3eb8a5522022c82897c40f08f144b601f80cca2570ef42035125864a09f2880c18f1cf1134e372818f21b102ce16584d306560cc40df80b3220214748928155208e1dcc3ba87c71d16057452c909b225628c2880d125220144ae7cd8efea24f187c3815101a1fa0604192904702aa42f43ba830d1d160574592851d1dfe1b9438185a10d8a1a84171822b04f940767c9901d0f1943f687e91010ef93de611582e29a1701f468548bf8a061c7a059c2cb09a60cac19881c1037e02cc51089cb030222fc3c687931e061f2c4498f3715ae13448938af5061a0b1413b8f79157a3d5c79f854d15e6114c57491298c661c3a7bccf7915e9449e16584d306560cc4892c51d2125448e0c8828a917f0604840877d033a2bd455e80df1cde197457440b382ae145424082cb09a60cac19881c1037e05dc5cf87730eea1aa475987811d16125c19e9123117e267c28e8eff0dfe424c3808a17144e1b5c0c380b30a5620840cc8a2507a2187450e5123859643fc269832b066207040c0819d0332448c840851d21262742891c1071ae9424e79c86df0d8e1c048498702a05705c4815512180fa05f2741c435077a0dcc7415023886a0ef48118818a23f03c40da47b98a361ee288ec1572237060485e511988b6154a88bc6a91e01445618783368a8f1cbc2a351139e3212dc769511189a23b4a85cc83f0da93bce18a80f1036d151e2a38551096a12dc77947718ee21b52269c4d321fe1cd485c510f86323ce22a3c4f509e60c642a3910b86321c72884d0ff217305546b450a58c9a1a42773c51b21491556268846d0aa90e76773839c89a71cd426990ff217143ce57d85d915b93d467a88498a1c71aa45cf50b982ae35a2431c6a91eb11dae2ec8dcc89a71cd416584d3157a1dac78190b90a3a438c43150b98ed63c0c165873522122b5c79b89cb15031474794476b8596134c55e87350f1a1dac5408af321722bd419b831121022882613c311066d2a062ec910e8ed70b2c2698abd0e6a1dac431c6e50a3a1c047ff90f31b991dae405878d0596134c55e873522122b5c28e83370aa63ca486d8311083a272c5748a811441134e3b5901909a513ae30f86fe89a71dac165873510c62bcc165818714d2147430f855321b6429437f870315d22b8426986d70a520ef428b8c2709d5218e431888d1f8a2bd428e8ed30dbe154c25a8703083a1c6c7f5c6091fd51ee623385528ed70b2c39a910b0f061dac40187b9221f2b5c28e8ffe8f73061c48b8913064a1764579910d083a1164238846515d2272c57083bd00fa02e428b83db033200ec0a887b8a21b14742a9510b85961cd4781851d21c54426268846b0aa9438e8718fff13963cdc56b51078ce21b52882c07502f5440e1e68508a2031e443e650ff8596059a87ec3071ca123a61b988e8a1f7179423783b2a1f312dc2a850e39e523a7487150f78c3e092a87ac14302e543ce6f385e721e315c436250ef809a43b62d481f8a1d702341d9438789020e1c409881b1d1620743a9887502f20e2c36950e98c3e090a85eceb7033d134e2f0868b0d8a1b84381449b809e3b821c3c48109a6126c1c381790ee61d4c40e887f21790e1e1c38391103a21cc36948e980fa23a2873c4d90a7943963878d050a7517062e085bf0995434e32f82649e1b3c3420a4ba1886a2e82786c25f0825383e2d486c49bcf166c8694dad9b5a0a5c7864dad9c1e379a6c8cdad052e364286ec5a5047e07e26d6d0dd1b591ace3598513173d438e57985d915ad43861a48496a1bf18ec29d50dd852636526c8c29d1b21436e22c8552994f31341498ca689b7136c26c8e649c1f0a4c70750d9861e39da854c22b04811f3e3e78892a14b11942a9509b861239427ffc4d10aa13c2e7a48fc49cd33c2c44648f79ffe3f12443c8871e6118be6888ce10222350213ec0d504fa18bc55588f7038226e47c28a9300fa06fc50790d9155a39a48404d0b9e0605ea47bcaab1552342c507909b037623dc3eb8a6891ef26e428888f711f242945568d0914f21b9467d8a9d01a20b2c05c8d36a14b1b7c18c871d0e3e1b1c7c6864521431afc37f509b8e662aaa843c5d10d52421a685caa90e66342c556904d861a3c42685d04d14d205546858f9714f1413636f88f711f242843638f8d0dfe1afc32290a8a08f05540bb48bb9f0a1474232861d208e33ea45cc0b9069234ea323c4d108d617941d7462f81aa18bc13e86471f0a147439b8157037e070428a88b9214a2674504807d1d42282c232861d2099) (q (ReplayFast.packedGroup 6 0x114c50f4cff8a32425256fc181066221dc0e0832b0a322b7c44f889d217a0c3467f89d095bf3adc7c98eb7033a037c3be81770eea1d4c3c0887f1ed645845738ab922ba2b7a8b0ce6d089a3c8456a515f81be0dcc3f8915989be1012822c877099a1464822915f22b123ae475878aa2bf05dc3b98eb30302456e3be819d22b6037c4e789d1216e27028add15b15822bec576915d8cba39ba8adc45915de42dc55d5159944a267c79f8f1d08b2286c50e8a1f02ee02e428b852906e61dcc3ba881d0f02138c0cc51578172145c4755045a08a4556186911aa08b21dc20e84cd0a3228944cf8f1d143a02e48224847908e1b428a3c05f215713347694847908e05da7efc3db0da22bae415880295c7133428c804f9d9e013c76d491b8456436417186ed0515210657591470596247c48d805f0a423f7c55f86e510820cc467f8eff0e062be43548609090e3b547ae86d100fa053c439887515b23acc6808801099e33a4251855f14460d1c5718535031e142405c851707760f82420c6e50a42246c243833710821ccc57c8af7215640fc5118ad90a6a063c67b82e705d206d428485770d4208cc07f8ed907993f7e02f82cb0a422bac8a39155066e1ca43998af915ee3f1481f88f7111a2b643548f03099e3f7c0bb515580be0b2c2908aeb228e247c48d8cff15f23f14446882b1e061b440bb8f370d52053c80f8ad899ff0cc47a98f390dbe33fc36386c922a7395438151518dd61c74363828b05ce453e0c781c4a29b3b6c7678147009f013c0b1514989e613d41744f5b8efa06243c690bd1056053c7ad4aeba28e0b2c48f891b00be273460b8a2315d642ac3948af8a17708ac12150ab861a3ddc84f82c5157e09dc171822b14d52bae165805f1236247c8a389cd182e288c57587731d6614843be9081157e425457c4c17837642ea575c2cb139a05dc0a78c1705962bdc8a3891f1236017c3298af9215618b4319833715d606ec07a8a2304d20c3484f91088ca7148479c86df096a1c7c76d86530d7a3d1a855c3370376288c7b1c30d1a5f42ac8404c17859605ec03a8177029e27348a3891f1236017c3308d2f22922be4295914f0c8619243278aeb22a23d8c55f83090dba1c4444688910fe21e4460b877d229945461b8837315b2133c23785e5076d3d8e2908f631dfd453e165805f1236247c8a38177029e452457c8e2b1ba60c348a6c1bb1445452e3688f490e15452632691489a5f0b2c0bb814f228e247c48d805f0c5a34bc57c91498e421c7c25a86c909e6128c76d85a71de142ee85d80ea9a5f0b2c0bd8177139a451c19b81bb14460c3431689cd064a06ec51190810f1a1f2c16481fb00b216e413481fd02423ae469787b304e5451e1658315062e0c3c5118af91eee2afa8a2ce61228a06e442b850506fe10528a2c4c702e210541e5c3cb0051450e267855e8bf317e41e64d2f832e34ba885c5d10da9441e2908850a1770c540788ef3036a42ec25b84f521ff011c02584a29c7b176471e40eba26e03aa86ecfdd0e053cb636f8f8d1e591a9617486a505c503ae07583b9a26e06dc0da8171077142ee89b8ef301e205c40da8131031a021c01450b19e8e1c82856c0e901da00a27d9c087010200a27c0c04921b93d2e38e8f4b0e3d309e1408ea9058d247604681389233176c3ed879e922b06ec7794383838a1ccc88a415d8376309a059c5e50d2d017e0ae82cb01660e0c02f89151445017e02f815d059602cc1c18af1223a0c1c1868abf21762be248ac05f0e6602cc0ae82cb07062bc40ab85150902245448c8fcf15f214ac40e891d139a3cc45cf87750d5220048568ad91f022bac37f86090c3a2b8c2128fb2a15b02cc0ae82cb07062bc40ab8515173e1aa402f87331d423f1c571491d86e20c5484d81bb01e22b640da83730a0a2bac327841a92331dcc798491595e20d3e0ab8515069d115e188818f05cd017e059815d05960e0c57881570a2a017c1a7c347092e206c3a98f308283063c0da405f92320b2c1c180b302ba2bc40ab8515122a2b8c7988ea10ee61dd456c878100be288c22b89cd017206640bf8187157e0c4473c8a6a80bf14540ab8e8b092e0d3c3c08eb30902247448f891b064a14b40c0911d21021df440e819d03320be457c8abf00be024c3949095028235fe27a8e7888af06ec04683151de603c42648d7302723ce410685df08ae09a413086010cbd35ce25b84c7076924661658383016605744318af0922b0b2c1c180b302ba2bc40ab851521fe438c2918af702ae2464196872915f2245438286e5157e3f14184888d1ae635fc415910692331bfc48ac62914d51d96856819e87070e0c31dc6a907ff1b441eac63b1e2d0e0e1ea82cb02ba02dc1ff85111e2e20cc4158f0302f601d41c18af51a122af4372818f21b229a21c1c6d50ba2245448c86df0632442c1c1871f096a13147c685f515e63d1c79085a3076a2b5a1ffc2cb02ba02dc51082cb016e05748268af50dbe0f5448a89191e2e3c4441982f9060e20ac7818f390e3e2af436a817b212a194c2e880750dfe13d47a382e90b4a094410e43d58596057405b872915ea0f548268a2087ab0b2c05b815d0e662bcc3948af5065a0cc448a8919226e144478b8d09105e20cc55e87c710563c0c372818f1e320b9c17486d51e4205ec0da84b7098e05c413b80a70ba2) (ReplayFast.packedGroup 6 0x51c1474f2d82ca0af2779c9af017229d2758c5d912f539ee1f684789b3b16340f14839927e1df4469476f8ede20e2699c0b90239346631480cd048133fe226854c993b1484613c05f0669305e79c84b50e521b7c38f90930e06249c7d34c0f8142404a56aca070339249e29086bd1d623b3a491d0df0da9239e17988e6913f028c87f80ca8aa3146426685508b7f16fc365489d875e085c1d8484182c600a41a084a28e5b148430c86bd0df90e7626b853a86eb143c29d40778a4212a202dc39d10823c5c4198f0306ea0b2c03b817b10561b5444e899f0a22016c293805f113e12dc2678f19138a27047ed838b1a12273c3f889d10e5a30ca44fc39d10823c5c419818500bd01de1ce88411e2e20cc781817b00fa016c44e805f0596227c78b88331e0605ec03e8a1b0a4201da48dc04b120f0274066489f9e2e20cc2888521108e12d425b84cf1e322adc684910f15b9212637285088e8f028406643d5888201f48084077899e157c4238a1d1066391a02dc33106560e74420805f091e0b2c1ff8f1710ce0dd41ea86a91066053c0e282cf031e20ac78189070daa05ec2e8807500ee227c02d89d10dd639bc8a8905705d2180473084b51e8e097425385ab043901de1ce884107fe3c5c419882b0daa1624781817b105e0cc42938f3700ee246c222842f022e327440e833f0b661d1c42485da92370e744208f1710663c0c0bd8f3707fe20ac36a882f10721dbc404837507aa0cc4195805f0596248c4938ad301720b2c569839d038a0cc41958c0f1236035c07f912b15a9246e0c78e6112360344699810b1a31303e3168c0f1cf6298a607c62d0ba2035c07f811b08ea19ac34b8ada924f1aa428f8efe87330e642ed4923906620ac36a85d10da21aa4781817b00ea05dc0a7882f0f8e133c42384a71eae45241af835d04ee0b1c0fd821d045607e21eac375073a210402f82cb07aa270478b88331e063cdc1398ab687ab0dd41ce884100be0b2c1ea8f17105e20cc6808f031f8a274479b827315b90f561ce884107aa1b443548331220e017a428c1d903ae08721bac39d1082017c1ba892306622142492c04d0951248e1ba839d10822274293805f0596248c28883ff1e2e219c35488311066053c400882b1e061b540bd85d100ea249426790051db2129c50f913f143a0d1c0cb8e80924b286c74d838b0e5a30cc3f8492386ea0c6477984c91e7120ee026805109450dd61ce884100be248c4338375078305ec7818cfe86eb040c247805a84e7133c0c2c521108d016e01785270a220ffc78b81511a1220bc41888330f8e340441581d50daa162413987f1067e16cc02d838b00fe1d543ab83750e7620ec0c283c1103e1b6435a427383aa0c9427084830e16249413987b70f821e946134925981e0cc464e42738cd609ca491c39d10822274293805f0596289c4948925037614441ff88671e2e0544354814f02a620c4419880110563c0c36a817b12461fc4619832d182d248e03a85d11246249c081837100b60e2c56e807f099e157c8028755094e0edc5738aef0e760d1c20e80b51d0133a65608aed156d22761ce884100be0b2c2908d9d209a3cb44178833113a3acc415866119d243cc36a4f2d873a3c5c42044db89b6431429e489d873a017c290889d03360b2c41788331d6620ac3be907d05f20c3457d89291586249477f86e50d521adc35e8703066e1b4c30985d10b061924100869704d2049c0e24eb79ff23cb434a4d9d913a0e74420805f10a3214467fc8331e2d2146290882b1e8221424e3c7031e5a1c0244ec89d065a0cc41ce884100be0b2c5768cff138e1df4290872919d22b7455b830d213e3e4c37282c502fe3bea674c4cf0abe211c446883319d214f42878ae699ff2bb46ce830d0e522b74267855f0a422b9c287853d1066211e4158f03108d2bb621f900b1e41157e2678ed90abe2b7e354814f1eb907560e881d5058d271e3c68eb3105620bc36a86750a7d22761ce884105961ccc394904d15f5194e26f8402873b017c8a3833110ee10740e081bf0a3213341658adf029e128c76d83470d52194c4cf889d144a0e7450d8e6d08a6287450f80b90a2e0ef47ef489d883a3cfc78e84591436287475b8a1e8ca7060402f8adf228e0b2c4e38519099a053c76d86a9203a1464266814f1db61aa4368833110ee107428c84cd09460d1c0e08edb0682194c1ce832b10e621f4759877b0efa06740bd80d701be042c0828907113a2bbc2298adc920f07740ed82e3120d22760e083311a6614642668edb0946169c1a0887700960fac066836b04f633fc55d46538d520cc4195889d0da221cc7598f930ca627424e3c2cb00be451c19881c10a32133456f814f09460d1c76d85a710ee107419590450f16200457689cf1e7e3c7422c89c71d9a0dac4e48517077a0f640258609049626b2576c78d1e061e2c4008aed1e6e45828adc78f101a1e34296915e95db10747368f3f08a62b948ad8aeca2c3107456d8f1d08b22b4c56a915b8172145c74050459f26456a75bc07d0172145c7f6439d8bb201f41ce4adf80be451c19881c1037e0cac16590450cc20cc443b841d038206fc56f899f02ee1dcc3ba87790ea634043c087fb10fe3adc7b58a1d1cda113450d8e9b143e01f47d14eb79182230c330887709d2061c50b8cff144e1b543858e9b0c66))))) (q (q (q (ReplayFast.packedGroup 6 0xd4c24085130a4a15642f88557044e08a404d80990ab619b41ef87ff05b620822adc525097e12c413885b7083a156c1d745b787be1ffc40488210dba18f431c85b70809156e298852f087610942f28b7e8ab32e6463c821718d10eae1d585f118e1000e000829100960fc42d1836b0702156448c800280030a441b7800103c5000e2d1804b07e20dac00185f10a5e14d43ca8ec904520244066810304da09c4192866d038e30ac70a83a51749156614883811232000c2f880310ab21f4c1b7400398f2156c00149198b1a19ac2d8891903c515661c0829100620dbc3ce879f0eb61f6c2ac858d0f8319ac2d885da8ab3156463c855b874a31d4336811704e115661c0804b04520244002807f0937040c06643ab98e2155c114874117ce00146588c4904b23152001cb99075631e2000c5950b1a165c2ad85590b0a0a440158001000600c401c849b04521ebc3e08b8f180232fc1568ca105ae0a025c7c3f106d62e3c13c8cc91c2a2eb25c7cb8f0756300a5d9c1cf0f6e1ecc7608ec903ca0dbc0f18001006200e42c285590b1a16542c88b8b047a08a424dcc7117f2320c1f8849f09352e2e6028cc494a708943ea81eb049643dc52948e186de23840f14a53852214cc2978a5303c61e743cb87c90f6a2f5c5c583250e712e2e298852f04de09b43368103179611ec23c83e907020f3c5e4803d06a5294e2ca8bd30dee2f5a470c59517a616345e68597179200c401c8b8b22ce2eca112c2250faa07ac1488bc1191623841218c63178a1e5475c8ec914a6326412d825f18a612445f14a538be2155c1148be3000a09646248c5291c308946458bc10faa0a4411e8c970b22078c3ca8eb904a6093412a8be318a63264306c05d1891089627d84f905f239dc11287d509f213b45e0823d0c1a314c64482c1190e18c615387048c1b0a4411e8c970b22078c3ca822f0f3e21540ed81cf0a6214cc29a8251049e32645f1860d0c620c1c1848a528c63100464983070bd620a417c85310a6614bc29a8bfb11c2238c17d8a4521920b2c199812d19361984331863108f63254413869b2131326e299853514ba18e434785b119292fee2f586330c151836148859103c61e7c42a879d0eb61e6c3ec85330a6a183451b830305ed18362998c110c1a2fec06f830d13bd2fee2988533061a2c7a306c5eb0b2214c42978103025204b45cd8c930062015c03f8665080218342198b1c844b1f540f582911782090c63182d3178a1e5475c8ec90e82326411382250aba001404b81fd17c609746294bc5839e12fc26084c3096207941b782d9178a00e464d83f104f22fea602cba9180a334465e9167893e4112416c05d03f91f560f58bb90faa20b48b38c4b048645a62de85310a6617d433e865ea2cf30ec8b38325187a45ac6219169180d45ae31685310a6a0be43a0826704c63b2404e806d0f660404081826ca2cf090c299852f189a1a2439c4c498b7207f2416c1eb0faa2ee44169167189145a61978c4ca2cf14bc29a82cb0442301c09481c4989307ac62485330a5e313442dc61f0e7120b630482428fab07ac5dc85330a6a08f46248c3d10b608ac11787d5105a0c941938323188520b611e8c49188e30f4338826f0f6e1ed43d2882d22ce1cf4625516784ae09445ee8c37188301742da81fc8fab0a446208c3704a209346258c430cce0c9c13787b50faa0c2417b4c418a6214cc8b38bdd1882312c2de865f0d063132620c6670b7231028b3c0a10a6214d412982571886312c19386670b7209bc3db87a503fa015402c8101023e2e4a620c5310a5e017486f81030216043c5c98c45075a11ec3478c4c90b707ac5dc8c3d047a312405085330a6a08ac8b3885b189609546218327148a0b2c620485b8a6614d42988a530bd6199c42d8a5d186e09341278c4317ba0c9c200826f148a31143d990c90d1e20a462385b10c71459e61e8c4917720284298853322d22c7c8b58c4b0bd6199c42d8c37049e2f7406f8401180e459c4ef485b8a6214d442d516b8a6214cc58f8c3d04aa095c1288c4317ba0c9c06f8b09180e277c1658129043145a66248bb922d6312c12a9168a2d7028429885350bd6199c8b58c3710b716e431c885b10521e943d981fd04e2015402e810302022f728b5c24d22d30c1c6215167825a31128b2c1810a2206628b1c52f0a6a07228b0c0630201457e01a836ea2a30ae424f82b6993b1ccc64e51478b6244fe2c68919223f00d4720510f9d9a0dac0228220a20f0e9c76650f380ba16d486fc2711d7a07f2849c315212543162168406a12706ec88f508b89921c6c12d871c96c31a841454907807e047c4834b5996c22d642138b6c96c310842198b60a08b0eac2ce804506d94076212908aa02712647438f6a814b051405280289e7317647f84e15808a16741d5836a9b9738546f986711c2532762fd85a5047618aa60bcdcf1b4e19c46e548e78472012406948418e5232744738c17002e009c011801d1e7212d436f872920263cd442050138e5243248494d199eb2264a473cd1911cd402e29085231dc134660ed81d7002a008468c81db03ae076439483370482048413050058702179a473c1db03ba0b8c394833511ce016a68ccd190485305e3948335182e017a7fcc5a30b4e1bfa7efc5a905621b127c9c0130199305e36f87290a423cd460b4f57857e) (ReplayFast.packedGroup 6 0x95419780e4844b0ccc6038253049a09548af8bdb18120fb461840e599aa2fc462f860d1d7a2402049c2f9045a072c1928001016214bc29a81eb04960b2c86483330aae08941608251187a312c5ee89010f6e1ecc3da87590ec620a43ae81c517ba024c61e8107016214c429780e504422e4c09a8689005a015c03f80bb07020f3c23940e5841e04bc6238c450b6219ac200863f061a03922abc5310a6a093c10c812522c10b06148800122be1e5c3da879d0ec200d40e582cb066643240f580b104960c9411282510aae08842ac8901193232542ad8c950b621984310861b0d1a44fc1608381008a0daa2adc0930a6214bc29a855b01760f3c0e2808d025e324c3348b5908022dfa2adc52f0a6a040c0e2455997c62fac5f7866b04dd155e148915f0f2e1ed43ce875b0ec200d410786890aae2f8c5c6811104d9155e2978535038a024c05885310a5e040c09a826d01762e6c1e7805700fe14961c08472844b086c8b482688397000405881eb044a09040e5822b05b5072e0f58001016214cc29a824104560c8c0e54491a2be0fb63a7860c839707ac00080b1039632ea1d6c52f0a6a071a112c001016207ac112916302060a440e58c9f189a1eb48af43ab8f2e1ed413886610e710b6e18185330a6a0bec1808a36858330f46498c95191e0e348a3422583d600040588c35039714cc29790f70e71026e6088327183102661868309145101b602c8c4880ab0c1c5844003812e08a2000c7d503d60a44112800100aa00c41b787950f2e3ae476487b500da000c1258bd122d2072c5e6400383d61f54112800100aa0a44018836f0f2a3ae476487970f6a01b411e8002812314cc2978738800714cc297809104da09c4192866100061ce466a409189f213b408581170122095c127825318ba32e41608ca50c6232aa048c5330a5e2fbc5f4800304de0c945f886870e7101b603a81cf04860904048806d013245a410e40998a6214cc297853518ba01640fe855d044e0b3c1698cb906460c94136826f0206045c33082da80db14c429a8099013a01b4080810304ba0964136832719710266299853501322fbc08585e904da0b3c1698325064632e204cc5310a6617d42e4865f0cc21a04138810b022e2fa2048cc7f22d231e47548c5104b609746368be1064e042c1364055800208943ea81eb052201541218241013231fc5d5809101362fbc2488c5d0a6214cc2978535041e331c2c681e30f2a1e5c76487b50bd20b3c1698cb906460c9413786610cea0b6e73d8cc2813714c429a809a813314c429a9169013231e45d382db01362faa16dd1690922316412d82db196e1ecc1698ec90bd102662c681e30f2a1e5c76487b501322e641d58b8d092217a45ca82d304b62e721d5c52f0756198433a800907da048c89743ab84de0c9c12f8b9c813316340f187970f6a14c429a82db075a026404dc09d013502662c681e30f2e1ed404c83ab04dd0eb6298852f07da1a040958478813316340f187970f6a026413883ab8cea31d45f4849118ad0b6e2fa85310a6609742e4865f0cc21a0413782710133040c04c405580021f541488055047a2f448b48bcd0b1a078c3ca8eb90397072c1288bba839716d40fe805d04ae2eba02ac001044a1f540f5829104960b6c3cb87b505220154081827105b61e5475c8003175602460948c3080ab0a44298852f039609bc33082db0f2a3ae40018bab199e19c43398cc719860eb423d40038cc214c4299860104a2197c12b85af0b7a000c3388bed105a316a001cc59105a2faa000c2910faa08945298bb3000208f40018055012209bc0e5c22b064a0c9c0e540918cce02445d440558206015413886671751072e2998535064614bc29a81cb18310b6e0e781e506de078c16c80390b1a16445c54099864a14bc29a8099021e072c5ed40998a5e14d40e58c2480ab040c095805504e10246298852f0cc2199c335805508f60eb46624003847a0a445d9800300aa09bc138810b022e2fa419382531965015633686671981000e148803106de1e7c42a879d0eb61f2411e8bb300060e0448c80550122040c091827100fe199c02b8bec81230a44018836f0f3e2154298852f08f2198404885910e7d0246662868f19a501561e780c707d600c42978535038a30bc60e859106a5000e298852f0a6a000c1e780c708f619841378325039230bc2f58920800714c4297847505b611ca000c2910faa08945298bb303d6090c00087950f3a3ae476488290f921d6c00183ab0b2e00f4048809900aa0e3c2ab83ed0a49155e63a85f10aae1d041148be919660014624825918ad0156298853506a60f3c29285590206042c08b8be9013a040402a806d1892315a2acc27100fe19b40028c750be208a2292c5310a5e11cc2ac82db8cc2040c138409980ea14c425f852f09620e041d883b507da1a2c23c8103025a048c03f805717b502461d5803d0b2e18245d980910702246404c40918a4a0d4c2ad866d05b60fb406380908ab71494298852f04e2040c2ac8091085611045bf862116d51566298852f07da11d2048c5310a6a0242292c5310a5e14d41e782db04e2040c23a8525012331d45d285f10aae08a45f4809122c11496298852f0876109421b8b5e85b714c429785350cc219b42398c75174a17c42ab822917d2024404dc11f22c102661d5838106aa)) (q (ReplayFast.packedGroup 6 0x3f40394c75899a21140d6860c98e30e9c440836a89af17ec11b43e383ae076c12043dd87ba135c1f14c6d860e0c345944c698da2318e83a877c98bf1ca461d4c5d852a383262dcf491e4131660f5824a98af0e948134c55828e0a941454c53828e0b9a628c05f066531360ff821c81370c3404d4c4b9bee386c3358e20989312c428442b784ee0ada623c5a10b4612a2622c07502710dd6210837497f33c1c5fc45a58b4a07e22b2c2c505920a042dd856498871e3484e4c3d90561f2c36882c50d5209dc15d4c3b8dbe1c0a61bc37317d930d632784189863029c1344c2f81fa00a2615c505082930762e88e9098330c4c7374c1186163242606cf8d0e052f0e22a8bc28f331e6429e4c0985f22faa23ec65d0e46140c20b841b06ee11f2603c5330dd63a9c1744c059db6133c8104c038ad243ea41fc83f1ca130060bd86d500ea2ffe2e8821e97f71c14250c4cf09412fe6287853c97eb390c5b0856b0aee18ac3824bf186060bec51b4bef89a2114c6724bed877a037c0ce905508092fae725872297c72f8c5eeceb31a022f725f4c6d1058a053c354827705792f9e0c482fd0be52f9626c8ff697c721cc3b98f6097c30c1419485f30fba13a46834bdd860a173638684e9033d0bfe17f85cd17252f6e393900c97af0ef41b98bb68af717742f08ef08aeb15d40ed857b21a52f4e1a1848909952f4629984870a421b7c0514bcd817a030c0144bcb86f629825e4c59d1dc127d621e8439084627d25e2c4810a26207a40ac815072915963a485649787193c8244bc18c661c3c79e912a977f0afc15b86a1051d050618d814097773c8c25a8e8e977306d40db84f521f12ede36e863311d92ece36f871d1e9612d44934baf89a2114c2a746b382b61aca5d6c4b30a9d2eae237891c975314ac680881d09c21c325d3c45b0a9e12cc25b84150a0a06c25d2c51321c12e7674c8dca91771cc445d4b9b8e524252054c4f10151190e165864284070764101450d8a1a3a32473c51b19fd212e05088e683cb14cc42541cf839e0792252c50d09491836266860c8a8f06fc2a34b99856a43ba5cac4cf1ef92e4e36e82ff0e192e3e3728f34971b0a1477643cb8832105c1bf83ca8c8b1b243638ef10c8a1c7a2b1c4870ac5100e21383730805104628480a981521042438c3bd10e12e2e0c785350dca148c2844b5f862e21025acc3410686133c8a04aa5861e0cca529c341068a3f82490c4cd0a323b3a480c3450686116c07a841491c30d041a184d108da4502414ce331bfe199c71a47d581ae01d409847d38a0e1c0a3aeceb1132d1d6600b80230196034c3a7c4690cfd1d0637287028e7f113c33fc341068a2a92324c341068a148c30e83f88c8707ac110463f92aa0d244b1463d930e25fc1a489948c7307ac15c449786e6145c1a48157092e0b544098809204518c631685d10d21183628c84a28beb0c1c78845e9860e3d6a2dbc2cb0665156e78b8d051f89156629785350389155e78586d489f70c3c43644ed8096168c77544c38102425a248c6490c86160a01ac97312ce41344644001800200d406a43ad969e2d2c8268a3e81370c1c4ef4035806a026a153c25b043d07a60ee81db05d5074e45e8f1111fd00d6192852f0a6a071c0e98035000213ec27c853309da30d439c82a70e0a18740f480490546034c05082ea83d300d42978533064a14d40e38c350e7213e427682a70e0a187430c84b1000207a434688ef1e122a2c33f8689052230446038c2b184a30c460e838d12310a9e0f481030a5e14cc1928535038e30d439c866103a613ec27c82a7075a0b9c1758c0904aa094c6088c3117b610062dc805d21bd07a6192852f0a6614d40e38c350e72198401a8001052213e427680d1079e18743828c2f05620acc6038bf50b2207a4761861083a3074475443ad89f613e4173824d05d50eae00a80d283a70c9429a85330646074a16dc67f0e71074e1d6832505b6306201ac03501370eb460a4035813613ec27c803505ce0a941d68bb7032e2fd201ac1d301360c9414884bf098214cc29784c309620b6c60c8bc31886458c01a8103191632ec1d5836e83a7026c19284fb09f20a8c15782e70921026e04d83250a5e14d420081d305460c9427d84f90a6614d4191825305d5074e192809b052214cc29a81d3175e2ee419188e104a6097c1678795177e2f4476485f1044d074e2ab852f0a6a074c200c1c717b5096634e828083a700d414885330a6a0dbc3ca83231d723b24129825f04b20b3c0e98c0d18a231fc200806d1731155e2998535180e2f74191825304be09641678c3b189630dc0e987af0f4a10040368b92892312fc26084c309620b6c5e1819717fd026e04d83ad864a0eb204dcc3501ae026c09b8c15052213e427684910d1a1a1c3478c2f0e0a30c461582b10e7a301c7618d9c89230c94048409b976e000429785350136304417c8107133a3c444dd4401824a458a101c573040600a21f6c70110b61c1216dc5330a6a0b6c04cc09900aa2912160c7f91f45089642a860a83970a8c1734093825e1a5a000c0010162024c072c1eb0481024e0e5832500020a44116809303d60b2c1128253049a09540728c3d17c6314c2488c98844b0b0464540e581ca0892160c5310a6a310c8af87970f6a24041368be5020604440808063173903961928253049a) (ReplayFast.packedGroup 6 0x1f540ba4473a1ce11cc78b8833105602dc7908f97169911ce0c08f17105e3acc0ce80d710663c0c41887811e22459439d41338302439c099896712ca1944566815502ee42f43a982f910fe11cc3224651a1ce04cc3288b8f0e4a2d442ec872d1fca05da396d0e7167a10d42ec86c10a4239ac304814f09520d1c36a88751002065c1ee4651a1ce04cc3288b0503020c1c85e46518d8214840c0814f1db612d48c3819f0f1a20ac7e886459e422d42099d0e71e2e3c443eb883305f220ac099890d121e11cc7908ace88e71b7c392872d0c8904ce3ab81811e2e20bc759819d01ae20cc78188310f023c4417c85210dbe439c5c786c10e4a1c145c6873b0d823c0c29083810dbe053c76d84a9188e05ec7ed84b50682405c03a896b0e4604cc32884728eaf439c1df473b82ea01d476b43bf9e223c5c4198fdb060e45fa1aad0e717d602d605a8b3d16662d2c046815717f23cc205ac18121ce040c78b882f1d66067406b906717563c5c4198f031062200428880b710ce05ec59d8b4d12ba25840a9815100ae10e403f87550eae1cec3f480b5077e0f6c1ef858f06a946067988b3097d7439c5f58b3d166602348c08f55959a05547aa5181811a0fbc0a78f5582ee2fe628b81810ee61dd47598781033a3d540cc4beba302439c8c187d7165a2b1478885210dbe1b047358beb029e2fe25f5cb8d129e254417c8edb188e12d45f551818302439c8c091851696055c8c4518583023c5c788882f10623acc3c0819d01ae409c0468ed722cb055c1838b029daf3b5c8b25181a1ce46040c0918516662b341f7814f231342f48c3c307160946168738f17105e3acc8139183899e3c5c0c28832996732cc5824ca58302219c65290bc87a30f445e251818fae0bcc582517f8dbe2c1c4968b0512621c943968f1105f219128bec19d01ae247281dc52308c6023476c83590d6e0ecc2ef903b21313a0e21a8e830c660ef41b9880b11da13843f8471d9db612a42678ecc8c8b191438e517b96aa3ddc5835179a09a2c228bbcb371eee2bf28bac43f08722cb275bc6df0e4a3ada8b9c427168d3b862d18ee080ab0c3402a416b809a05aa8b8c11f048145be22d86aca2db3ae40fe516b8c3e42728b4c59103c5459e3d08e5f998e397c37e516385ea0bc455f51618a7e40644194bf5828e2fd2437c86f1e413ade2348eb71efd3fa64398fe910f9457e72b9075a0ea3c825eec4a3035a3b6a1c5c52d17ba0c1473288730ee6067c27086d502f60e2c3c65141845609827f4cd01106a3fa23c4c7891e2d44fe28e873108e2154a895c6c1108943ee18e90f99e4a12d45ed50ef8d522112875c18102aa42f2873c18119330bc464c50e18ba243aa762c1dd03b60b8a477c61f11dd3266727878d19323b1280fc521203d3db63608f6ca1bf3c5c4178eb31cad436e1ca8e9f9d3e3c821cbc373083e0e5a7c5c5a30b423b3a0bcc1791f163e8a869c5cd033e1dcc409878d200f401c0ba50c3808e059285fc80f0f26067285bc51703021dcc3ba8eb30f0206740cc80d7016204da358c22d1ee10d361a686b0a13b07ac85d5095979a0902833c0b7166141567f8888c90bb0d941fa406f80de2172813c77d15f9408e57f8f77168140860318028a01b02e41a4884e9fef06044274fe9a1ce1c32542ca8507e93f861f58a8a8be70c042f94fa588ce15827d0c2c504ee3d827cecfe900513e3618e8d7e988b06740bd80d718893df63b9817a9ec30c747bc4f5b81460f3242cd0ff0199192e42c864b08b213c42798413098a1c6a543c41f150d3d5e83383da9e9b392c8374f498bb20dcc2408770975b146c2268bad09a93c2e226854e9e0f11b42b0436386c62482775c2171b7d3b1e1e282350c0d3b16180869c892b0d242898494980f301c2844ec38b460d9a75ec6bf0d72160a758c4351f393aa626884530a993a6612182410c123ee2710cecd1c420daa603c6eb180e0ba4302c60507993a462128e809d1b1fe41ca4823886e0ef44114e7b8e560c7485b4845899a2112728c731224d38ce34e8c4287170e2c3f84e218b46090a70dc6a900fa3b52706c51321c23a2c43a8f209bef053c3064dcb899a43fc63a4cb79fba32da6cec6a918d1341e2e8807517dd34162ec8ac499ff1f7c1944c8b860a322a679c72b217d33963278692911336ec4448dbe90b31cac325845921b621642a64bed8a5a2fb2255c4ab103d2fb61de80df084a2fb40ce84ab19ab207c3c54cd399ba337c2a58cd881df116c0774cd18e563cfa667cb470bb22cba664c61f1cd5331e2cc85e699871f7c34ec82b1e061f2c36a86d102ee05ec16282c90d3a04fc6614cc583d643da661c2811d8e0742660c7a31d8a0a02606c6df0e4a30347e84cbf8d7e1ae47254c998602326414f8297218605da64cc6d119323d7265ec6bd0c4a1c1265dc6bd0c321c1265cc7dd0fbe1f1c4158f03058a1b4414c8176996f1c0c38086b71ca932ce7bb8b5299631b3c7d0867699570ef4404882109563c6a652cca5160a0c145944ca585fa0c2c5a94ca18536377a2bac1d90ae9327e2b685730bcd326e033826099330a547a64c9780be0ce264acd010e1d220e0288882992717647d24c9180fa33ca647d09f061a0b12645c6d110e617367598d010b993226046821e990f01342d24c8383d60afa63fcf5705710a360a3828c98f3))) (q (q (ReplayFast.packedGroup 6 0xa4c6ef506590123404203503b829e43ba81ac6df0a3a1c9c38046fd8a421b7c37e5027828a058a7c1c32500a92e9e02d82cc880f40c420340f381e62e9c0de84f109ea105426381b09af720bc6808b9310660c0c34e486b877a109406f8517017206040ce886b0f161e3c400876d1f0535b66bd829d1ad9068e17c81a2a047408c18582fd1691408e5808305163d3d9e5848633160d3ade75b882f1ecd404e02f82cc979702145e54bbb8e4e2eea5f8c30117e12e9e0de8ba68153141405449b1886226c27f6c5152025227e243889e9fcb10ac8ad4fc3883e3fb267bcec519ed125e21184969d133a243904f9d878a181a64ac63319293dfe32c86e5197e0a1481a4f67885e14fa435c0df217e101a1cec42f01be210c1b9882f073a20244354f55863a41ba7a6c201043d3cee37282e89a2f345c0888d5299f71b9467d486f891a122c14540af846602ba3eac7d510de2cd23eac43f0fa93b5e85681348b4f169c1f94eb79d66068606f81a09d4b2ba42168af2999f12248604cbb992a20ba659c61d08c20fca228c0f508a20f0c20b4ca58c521c12622c3fb07ee127c8364c2f899e0eba609c5311ecd2f0e1e18bc281f303e46174073898a01ca33bc6090ced302636a805f211d2fe603a864288970f0c225904897d70c747a5439d8f1e3acc406882f073a1012287c42f0a1e14ec4178eb321112eae22e90ae96b304b434c48ef8a463cea437c43f22e51f562168b2e8e770dc41da472d85e62c1a311cac905e62c0230ac6dd1f950efe2e8867682f304f47ce40b58e0a18a406a405580aa02d423385610f721c9c2918e9d227e0604873872d02f214540ab83bf16aa17647f28f3082f32d3c5a685d90fe5015630a81790302439c311805516962d4c28a8157077f0c34240852d21a501560bc80b50a460efc02a46238c2a02d4873873a877f1b941ff86a91cd60efc380449982ae126230ac179016a148c87386150c4621bc56681551eba32943ea86a90dca2d4430e870490df1f5c32846238c462ccc5668ed90fd305547cd46238fae2b14486890f207518560bc80b521ce1854659805582f2439c02a8f108c2b1b042918b8f1cd60efe30e873882f3439c1df81790fd23ec405b8acc82f30efc0bc80b50a46439c30a8b4b223a0c1c7988f59160a1d4c354887f171a39ac7cb88ee8c2b439c0bc83bf1e2e20cc4158f030c2a3c847988b4c8c2b3c5c4188e8b0a220efc36f80b508d21c944378f7f02ae41921dfc17921ce0efc1668db30e4a185456687d516a1185678b87d710663f6c56743bfa1ce02d40bc86df0a46060436083bf171e2e3473587250c2a188c5ac896712ca2d447a38f2110e63acc604819e96b33c5c7888833105623be79082f90c46185436f896b12de39747a386590e450efe87380b502f20efc4b38965160a3adc3be907516a10efe87383bf02f1222631480c718b105e605a90e702f21cee39d8463030221bc79887731d6645f2437c18121ce2d2c78b882f10663acc7818c448fd32d2c3eb8aca8e77419c5994179816a439c0bc846322863b645ac86c1207611ce00a802502c505e62918b3312a2253c78b8f110fae20bc17c8ac51d661b048138b8d1cd618543118f471e9902d605a90e708e605e439d8b4111f62cea39dd0e7016a44fc28e8e9d08e605e4396873b0bb21fa43f9d01918851fa621a8b4f0692125c444845b16911cee7508b4c8e5b2cdc47d8b3082f302d4239851d1d3a44fc87384cd0e5a05e45a08b3f1eee2bfc3ea873b158d1f560aa875790de05da0bcc72d016a1334239851d1d3a1d5c0bc873b8d82248473585a31e1105e6873913f0ac2116c28e8e9d02f22b24667815502ee1cec7f341798a5a439c89f8561099a147420e83730faa17640bc8e8315a11f562968acf02aa05dc7ae87730d5220748a6829718251d5e2b0845b099a11cc89f851d21ce14b48bd87571d0617a4584475796923ddc580417982aa05dc0bc873b80ea2fe2396c0b5099a11cc28e8e9d21ce2cdc322c847188511ce28e8e9d0302439c29686df0e4e3c9487c85510aa630cc25a82f908b61c6c0cf862d0f161e343c787931d163c0c4068473165a2ce41b987f288e746045438b4302ae2e92099c25d043d02d6873813308e602d43228b3d1d422d2a322d0e71e2e20cc7818f31209a2d3a05ac13308e6439c05a44738302439c23983810c8a259c4b28b3d16a63ddc582872d159a05540bb90bd17f20be40408087027a39e406a472d8dca14843608b8f1cd61ce465d868d0c3e1cb403a808720e612a40a790b702e91cb6784813902763a9480b80d302c212a2322d0e70fae19440c08f17105e3acc0ce80d70a42121c36086450d82060478b882f1d66067406b88331e0620c43c084730a42439c811873b1fb6053c25483470eae4414396475796aa3f0c583472d88663c5c41888010a22439c09881390162117474091791f862d22239d0e708e62cf45a98b331eee02345828f550a421b045c78e6b0e721a344774473a1ce1f5c2398651a09a2b42239c1811e2e20bc759819d01ae148424386c108e619163728b8f1cd61ce4000868d0c3e04e409b80870146034a239c1811e2e20bc759819d01ae20cc78188310f02439c8bb873b06ab053c1f741338302439c1aa813308e62cf45a5815706922e944278813103602c47598753033a) (ReplayFast.packedGroup 6 0x1aac8d08c8b9916060418286a91bb242f2693d11101aa3e147f98aa109a214747928e9d156603444de82f1017229f48c891a10d570c0c18d8d2687331abc3558398a22344447698735099a2a4c0ab8d6902ce0a4402d8db2a35312dc48a51a7830244ee89d8f6aa34b44940e14495903a204c24a481781be10ac1b988171e6d397e41d90ec8f431b7c3d0851d1e463ffc25a8f990d0a397a8d1ca130bb228228d0ca131f0a282240ac349083e0dcc40a4aa786e62a9a8cfd07d133931d600a847318e91a86013801702c631d2156c6a105594176020905ca33b3aec79846418c82181a8ccc6c10df92f4e00e802702e62f4a070c0e123222aaa8cac3491f8505a60208168a233008c0138195199d3026360852107de12a438e908318120af21aac32504fa06fc1aa4fa98382446275ac8631e013a5e2a88fa910ed271e29086df138d1d9e02f832b0aa1038650983211565017602e8eb501c21d9c3d343d78a121b7c74b425980760f5a09fc13f04b1464e0229082a0933ae40e84cc38702023a65cccb919852d6e13585f293e7465452781812332464c5ad9195149e0c948248b77038e0f5402a89f2a32746740a7815502ae464a8ced195149e466e0c09199860242f2824c1572091465e07d8856a32b0bc45518bdb1631464e57383ef16e541265b9814f02aa44ac57344078f26224c3c7880d01be18cc2034ba589a2114c86590488fdf1fbc0e74a87950e2e92492c0511249449e3999126a3230c0488e518f80fa10ac08c440986e610ac2044fc78e663f1a818c301060e2c1a201d0310805463629186290e81462e0e38054997732ec78b4a8790262024543518983020c14732518781e203ac87f8881026140760dd83328933145424c4e898d82248245fc8bf1d1135e60ab8fec8ed302e46bc87692039461601f808f003203328c1c51b089a0fd28c0c51502ae06628bfc7350aa545f60df8ed29d23145c05c8e90a2f7148428451798a3a153a8bbc2e305d206445b051738c5244ca8b2c22b214d44ee6bc877ea1df181c75e45ff8bfe0f32869c0f1028133fe7818cfea1830d6c04483b094e3148c3148a70850f0aa414350a7831e1bac18f82e8906f3ae47648eb50aba20da850c32101fe1c8c28185070836131c0dc50078e4e2eca785c0fb04a644da3f4c52b06aa283c240851502ae02dc5cf8a110d52147439a8f011ffe28145048fc5111622347458f03200d0d563f48a111e160d545c78f35140a1b7c8508a148fd31cd43f485509e8b1b042908735225621dc49086ff0e0205842d183e90dc6429a3f4c32504fa3d1450a83550fd21b948508a04a14f0dac79f862aa14314847e2888d112220d478b8a1120ab133442343558e6a1ccc5088a131e162bb4433835514111fa6192827d0a423cd438087e914053d6e0aa8f5c9e8b0c9413e87290dbe22bc79a8a0505e6280a785c7d71405396608281748fc311e476c847a88970c0c19487dd1a0233e436b85f30e1e1f843b687df10561f8c508851d0896284c3988f449bb3053c422444b942218b479086331412283473a844b01ae03d45058e59133917ce0c085f285db07740ed82ec9adb348c0828cec99433d6c2844c11a0aa3042604c013051d27f66b6829f194127ee14e8dd8852f0a5c6ef49e58c3242824e5c5230c5239aa4dccd010e1522be1898840856f0adc4e589b9115e27940aa816700be35f215bc8af13ca0adc4dc89f9861e43224ecc51b1e1526e64dc88af13ca1cd443389f8937322bc4f2815513961cd44fc89a587fe3c5c35488331056302215bc8af13ca27ec4fc82b711631cd464b42b7a14e27f44ec8309116226e40f588af13ca017c4fd89f9037e2694840878d1e061f2c0bb82c5029e0ada853c8af214d3e9e18a83369a5f0be438649fb9a5e27ec4fe88af062e2792697c8af13ca27ec42089fc93f7156c4ec48b1a1de2762457c8af13f23c5c4fd89fd105e3acc6808d391f8a33e44d289d90dae0c6c45849fb8dbe27ec45789f90a7a20bc7598e57134a0c84458c2f113b222c44dc4bdb831e44ea4fdc8af0a2227e2458c22b05d2395c0c789a4915f0bc44ec89fb13fa22c4457831d206a147439386e50e0616845ed8fa71cdd27ee86089fb21a626945f087f3060a19ac697515b8d5240d2869d15b031e434a8adc9b921a644ee18d8e78a1df0bcc4e550a796be279245dd0a70e45169e232861d0e62147438186ff1176140c2d350c1a182434e17889d8a18314743728e5113713c5628c888118e9030606080c9005106ce0d98f15037108de18782369bb70bc406a4c47988e12a476d83f1099e405a6d8cd5d053e36c26bbc59d06d9000e2f780029adf0f4c1c783529ad70c3c7bc4295852a0a6c14e82931aed0a566b58295053e376a6b5cd6b052e35ba85fc1091a451ec634f86a305791ea63d487b103fa0014114491b9236241c1d850b78a0e06e2857c46d09a215326eec18b036135e67598181211103ce22d80f29ae335e46b882951bb935e614d82931af1390e1bc83b4855b0ab47214bc188462f02847c2f3165105160a28194a0eb18cc8324ad58302144456a476f837a3a7208dc76f0235415e18f818f20ae39bc264913a86330c64420507387d2091a837c6a10511419e7b88844980f0c7c0c786eb0a66301a705c411214d30c661882368c07180c11b4ddf9c16)) (q (ReplayFast.packedGroup 6 0x18344c449bd89fe13e426547d389ea1f4a4dbc5211d9d26d628d854c936314742a649af93623e8a3fac10719b10e5e1b98349077a0e5c3fa8404935b061c1a480b902ae213a481c1771e0a14f244fc6dd1a191fa63198dd28d5705546ae440d908e22321aac0e101a206f45dd8fd701e606f411a840d096e1aac1aa891501a90d561788a7d14fe0c0c1aa440d9da6035479286ab1e8a0c0c54783559e4217644398fcb1012340436e8f2f14ed08d60de90d281a3038406882352226035406882350fd21aac20689bf06060d5439889bd17ce18cc4da8140881b1aac3f4818f0dca1474297831b1ca606d425b84bd1f9a153c2848db9081a40fc55388e68fd30c7c87c47cd8e6a0ce211ac0d10fd2034411a46a18bb23f2a11ac0d50d563f4c06a8ddb0f9a1cc43938a7d14fe09ac2ec83031d4503460df80d5046a1a840688ddb0f9b1f3453c889f0d521b047ae815514bd227e3e68a79099a147443b841d1e0e3b3c0bb83470eea1bfc7c883e914e91f3628e8f591e621aa43b98d01206a1c0453f83e58dae33e2068c18f0dca1a8411a851d0a5e0f9478086a91eb23b5403e8a931f0a39b40688a9d20a202e45ea43e5831e1b943508235037e035428e852f090e133443b8b8f113e14241668d3701720bd453283e50e051a8611a81bf01aa0d5617882f5135e26b45c78f0110c60ada11ac1bf01aa147439887270a92152c11a89bf137a0bc417f8303135e0bd4372818f06361a7444682e70e1e09dc33590b9058908d63e68db9156624144818a9904d60bd453789b70fbe0bc41948a7f05f21b940c782e905ce08d41198285050642641aa86a1037126de78188471e622ab23e6c30305e223cc53e86e5031e0c6c17482e7046a09dc16287cd0f8e1dec4398f371e621b4454b8aab0d522fea479c26b05fd23c683c8fc491cf0c0c79b8ba90ee51a86263902b01160eda1aac0fb049e022c0f8821c81c303841aa89b7064a09f426681c11dee147435089ad21fa19144d788af137d1a86192827d099a070477b851d0d42239c53690fd0c8a29f44578ab291cf14740e087351b6e3bdc0c0841d064a09f42668f851e3a11644738a6314ca30dc53348e78a3a070439a8db7064a09f42668f1d08b22a6a350c32504fa070477b851d0e6a36dc26687350a3a2a44479845311ce1a8487e903f0c8a23c2479c4cd0e6a147487e8a9b1cda40fc32288f311e323c454c8b9b14e52a6e0c08155108e1e343c190891ed62a6a548c661207e298c73684531bb126de0708355136e070c54880d50a3a464455190af22be2a4a551c0d50e4e1e845564a9181aa282e28e8a0a941b0c7480349b786aa035428e89b723222aac505ce57099a211c3c649b781aa0d543988e97133a1e848c88aac933b147439889b68f430c045f18f771c651ab63938c3a889709ac1818c951ef50d5622580e106aa070a17fc30305fe2a42225c0e10a3a070406a87a123422824857846d0e4e2854178852b0606112c17a869d111a33e438784e10c5a18cc3358771141a0dc435647a181c2070406a899d0f4228545058a130dbe0e0428e8f210bb23f2443e8e1f0ef60b347988f35141d282e07081c10f42285406a899d0a3a26de8198faa8f4303544ce83810f42284c74b8a0f1d420bc465c8cfd141526763988727136e284a070c51d0d560e04070913f133a284c8d18aa3141634ac50a8ef30e6a1e8406a4ef38a561aac2a9845b1d062832695c51d0e4e3f246e64aa3a27e284c35587b90e6a1c9c06a89b78f4228524cec0550fd31cd42a88c968f433c844398d0110120c0c5f38f2f175218b4506837122dd038607086ab0f422d7c6dc87e90e6a154469c8773133a3cc415b499d95461aaa3d0c0e10e6a147477380d11a561e845af8f95137d1e860688d2b0fd234e47bb887321ae3bca070c6ab01aa03844ce87311dce3a5c3d080d1136e34ac7808db30566065c6b4499d933a36e4551915f13792a8e69c8aa29b7326fc81f8ab2936f404c6d9499d942a26dc4ce47a186462fc46dc40e181aa1aac28e87090e4e43e42a885530f42373485e85d901c142f67929033896a3f427e4c6df22cd3d166ed8a7e9973281465c8a729e5f0dcc214863320653c1e0a78157108a29e277bc1c31e8a46926ecca6d135a29944358a669b6f154c43b91a49a4f1cc478e4cb983020e2a62dc6a909312f9e62d870e97c314141f94bb78daa1eec0bd464b8e56192a551c7731e6d2a8684f82c8834310c40d04a8f9bb629f24dbca1304d6112a4dac0ff136d068618281a0936718cc38584ab976e12ac44541a1880e0682355c6ab136a2a5c4d987311dcd26ce3558a8f136a2a5c89f87311e5e26ca548ccb9065126d6355911101aa26d44d9826b152228245508be115312a863558a911412444406a89b5136609ac5f390fb14e52a465dd911101aa1aac4da89b3153209ac17f8a730282035c07f830315220ca4218863320ca1f724dac6ab2222015450486ab222203548698fc88d571aac7f984d1222214745d78e9d1e4a034406a852f154226d454d8aa304d618cc1788be114ea282c3728ef7063605040c784bd08220c0c6db4aa181aa2a844db89bf0c660bc44d7830317821c3c06b889102821e448cf4aa181aa02e41358d228d573fcc268911101aa3e145508d2715563c1c06889bd01723c9455982f114fa) (q (ReplayFast.packedGroup 6 0xb3c1a6450d8a9636221bac187002e123c01381650196037416783870af215cc39a834d0cbe0dd425884d11cda45f444788cc8963327c0ab8d8d1b1e1764319897e86eb0b3c1a6848f0a2a0ef421183750962233a1a6c51d0a5e151c1a644b18a3a14bc16784d111c245f488c89790dae1b7c4884475830e032c4cb80dd059e0e1c1a084750962266436e8ff5111622343c08e8b0a1a225c4c884990d5223fc53880b123011436415875d0da911d60c38997059e260c1de84230a2e0dd4258899886eb14a436e89b2819721341ba80dd0682005c1a28027004600743a788b308ea260c32480cb0c421ccc2918cb30dfe023c4bd807d0a1a1b040b2899102ae33aa23ac375109a1d3c459818701ba0b3c1c38529002e008c1e783bd0a2e02e421280cd08ea12c444b899913221b7424090d5230111d64598017003a023c23a897b00fa33723a7c0dd109a0dd416784b113321d3c46a83090376005c013898102ca26440ab83151abd26068d486368e9f0dd442682cf01ba12c47bb8998896314cc18c88410dbe235417c91190a4244744c8437581ba0b3c1c384b10e9e26bc299831910821b7c17c91190a4226340c1878d1d663c0c41783751e6226024c6c319119a26347828374935f1ccc3a7855b130e0dd44178eb30efa238c0dd8fa689630374258851116be342445b44b181ba0e1c2ad84b10a2210bc29d88331e0620c4745882f1d660624399898d120a265462d84ea931b0c644c4cf3111a512c6288842f0a7620bc75982cf05e6062429087330c6e12c44bc8319120a24a436084ea92f30d3447148ab86320d3244bc4cf0c6f14841a08017004e18dc251484d81ba2a043238017003a023c1688023019a213406e8737112e22ac0df8899119626b44bbc7e111a522ae00b801d011e009c2a8816511560adc5d1897891570d040ab8d611a360d2405c88aa912f23344ba88ad037e3242426c0dd0a5e0b3c1c3819b109a070432382d10fc2225c28e9118912f1b5c36f888f12220adc4bc807d0ed1223e7bb8986909b037439b8551192e037218bc4b5062e33ca41ac7390fd10ca613583288c6f18dc76747e18682005c013860d124218de3608162894b037c45b434d8dbe4462168c341002e0d14011834c81bb0bc406e88a9070e0d04168896f2136254425289670c6e1d3c4aa4637879e107c31b8fd7119118de23883411eee25cc39588770c7e38b2252c96f0682426c4a88427094a0d0484d8951084e14840c382f3121e1b04254814f109a02c46628dda8c2b06f47d2440588e206f42b042d1880a0b444648c630da90b4616780270afa0a3c202866101ba22a41c385290c6e327c4a883730c2a1dc465a82d11945185617c83210c2a25ca31bc38711c2259c31ac42d22c1120e3068b991241119629b81c6880b0374454838706820d0c2e885d912a223840468967076a10b4267901b12c5037606e840508ca1c9c4b7848306821b5443e877b1e6205dc6fb89628907040c1a080170686008c2e885d912a213441da8e6d00ea255406680b909062484242c6a91da9120e00b802712c605940ab8d2088cb03744b3838712de10c4288853b10663c0c415810306820d0c1ff8f371e621b54354895112c617443f08c2e880b0e1c4b7843112e61b74319870b112220d4202853f12cd10161c3896f12e618cc36e870b111a1fe4447880d10ca10144a8888b0af215cc32f81030a52005c011818708ca255406683bd0172145c5e7881e88cb0d0400b83450046146c22f83f507e618a40654405886217641b989ae81bb0e1c4bb897301ba156c4b340dd830e1b7432389510e6203721a6c51b08ca0fcc4c683f481bb0dcc08188970a520d0419d8017004626fc4aa80cd077a109405c8517131218340a78f6b0efe20246558821080a18dc31a8483090a2f1c06d80dd06960d324c4c9550a2e0ef429489630c7e120483d8e908c8f0d041a1864692ef0b3c4bb898912cd26fe1a08017068a008c28d8f1d1cda11942668a8507e6263631080ca931314cc36f851d1f9e44624bbc387085e144429d882f1d661df47e788c88a1b0bcc48f418983124222252c9630682061c0ab884d094a1434058863f0d5229c46ed495b93f6377a49dca0720f924461de81890a52144c5e28bed0f1641a445b48cf932a266c24b897e8ecb01f467347118dba18cc3884387870e25dc49d4387870e233c4c4898d12221bac28e8764870f0e1c4ad8911060226fc88d4989922226243b989bf02ed2626488851d070e256c6808989119e262c5c9893a93171b943b249899d660e1c4ad830520f925de1c382f112b524464c58341016e1f5c43389891222053c2908fd48f33119433f47658a6a063c66743878eca24441c3851d0a42262c7af8988870f0e1c3b28977131624441a08017004e058c2888fb10f3240544c449778dca0d0400b857d004e15b439a870102c6183436247658eca26244bb886314c525de3b289890a3a25da531c76513120e1c77f873512ef02dc4c547658682148436084a91242053c433898a870f0e1c5af898c870f1d944c5851d0e6a298c48880270afa0a3c49d80170a560c244df911b119e06fc2a88fff131205944bb83870d52017c15d476592761d942ad898c8ecb298c488893b0632210436f8729119e0be479a81890eca2622531c2f3127526fe1a0814f02ae) (ReplayFast.packedGroup 6 0x25fc21485d90fc205944ca81571b0d0f5e0cd83d7133214342a5842708ca25fa286c19b08ca327c71e897e87af0c1489488910f22395a1e0c33b0196023c168819b070e15e42b9896f12ce0f044b9865f0c660f5c2a5842712a2119647081c2884f0e0421485d9193e38d21ebc96f07ae254464f8e3c87af005c0118e6d11c2255406688a9017234fa1e0c84902fe25bc2948727078222a447087e112a2258c1b984811dfa3cc21e0d08910d625547368fe512a10cee06582d1033611920d0d04d05a1032e16881a1209a0684065808f115e0c3c3eb8335059624a20d0c0cb0af215cc04788af0cbe1b94168833b0342266428e81c10e021f8445b86a90a82265219dc9970a3a070438087e1116a1aa42a089928343023c1c3863305a20c3c1868e2a81970cbc19887350af215cc04788af0cbe0b441c380cb1332265c319830d1c21032e04782d1115e032c44b8f17106620ac826875d1335032e78b88331e0641347988994811f032c19d81a1011e0b444a5904d0e6a250a19dc08f0e52068604782d10336032c49881a100aa0f04297854322321b5c8c4833a878324c486f89428343032c498808f05a20e1c45281a112860c0475b41a1914a24c40d0833b8e4e252a0d0c1a10e622522047c0cb0676250c047893105a20f0420e8877232224fa1e0c0cb0676250c04782d107ae0b44047819b03860f021ebc9310336005c01383d708e23a5c49f816511550f5e4a488e122be24da19dc0cb011e24c486f82d0811f0b440658387011e250c19d88a5069b037c2178ad48677032c047894306760b441c38181069a24dc213853f105e20cc7598f03208e067c48482f921910d361a0909a811f0cec540833b0c8e0b440cd80cb070e008c00e8101126e229406f8017003a023c3b2433b85a2032c1c389490676053c286893708520f5c1a688e911490d360e0834c8a1b0cec0a782d101960e1c0c083d71cda238449c913b11490f5e19d814f0196219c4a1433b81960e1c19d89431e2e20cc781882f1a0220244a48b5f07ae252c201893687af225c798893e869b0d344a443c185a2066c06583870046007408088a501be35321a6c937193e1daa19dc023004e0b440cd819501960d04306893f0a5e25241c38345091215cc28e834d07ae21344a542d18a1a032c33f83c112861f8449f8157002e009c0b2833b068235a46c281bd0a920b447c2897a8a9319fc06583870782250c3cc894b0fc224fc0ab8515173e1aa42868017004e05941a085790ae6252432f86330a911436065867f0782250c3f0893f02ae005c0138165070e0cec3cc894b0af215cc39889490cbe18cc6b281bd0a1a10c445247998fc224fc39bd15b1eb119fe1e087370cfe0cea39bc33b031e21222a4ce3f0a9238c2159c60d0566248233fcbdb11fd174e405888d1e5d0ad676782b509450f0619d80cb070e0d041a185d30cfe0f0403a85110a7a20cc05b893f099e0ed42e890188cff24dc39b84270a7e20cc41586d10a22109c29f88311d1619fc1c8902f127e20cc78183410d521e642548827829e05da3ccc511084e14fc4188e8b072240bc290893e8e6f109c8b0467f884e40422e9c5d30a42262a31ac31b0365174e0c780b7063639e447c45498926363a258c4c903650cee258833b019623141c388d50a921074210867f119915262a4873311921c9447188d50a7e0bd46bd4549802e009c2a488cb112e234c0b281571b1635a423781c48a93235429f88331e0620ac41785290a92071c6198bb68a9327e482388c289630e1c19d88d511ba10b4288853b10663c0c25885d91196225c4c444b1870e0cec46a863511b90cee06588c50a5e0e1c2bc857d0ae61cdc471833b0962237432f888f0c66370c6e9854512ed12c6424817f0f323f3489f8731119a133444c91171af2234a19dc0cb118a1b9428e833b1ca222f219dc0cb118a12c4148873711c61b9428e8895070e0d0419d85790ae6237432f8633111e152488b8f010e06388c71882b10c123794658803d0b2e079c8a585d30f2a1b6436d88268a9314bc2be85730a9225de3658bd2911f25dc46e44b18962223c4644977886210a444c88e111951cde06588c50e4e1f8475a88d2896325dc39b897911ba123c06588c5070e005c2bc80270ae61cd445781651cda197c25849798a363ca41684737919a0e1c06588c50e6e2604465864711c2226405c8017004603342478579004e15cc45781650cbe25e24c0c157150d1cde316898111c618cc39b88dd0c8e232a4c0c72f18311cde20f83730c5a0ef428a863311ba1cdc0ab8819183a0b524bdc937069224e2424c52f068a122428e88488a1b14346c7497982ae347a488c3051d6d233e0e68140880718cc20148ab82ae362a447c2f5118521360ab86331b1d20e606391728e9f12dc31b437580fa334a06ec1c10aa1032e1c382cf01ba0dd428880cb085a14ec41788331d663404781847510723cc43a7483986ea03742888387059e032c216853b105e340423a88331056225c29086490ebb3c844bf474f932a0c6441c46498a6622aa23ac6dd1fe9032e06580dd06ea17d446e83190ab6266a1bac47501960dd406e82cf002e009c3f08735069a264c0b2899b02ae3ddc46e8315061236021bac38701ba0dd406585790ae6192432f87e1132a1cd43198f771ba606fc469464981ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15bc2d187a104890e4e002820b18cd0b6e2c685b50bb509c616c8039017631dc2c682a103ce1e743e487951d72001463381df04b20e041058c4f0b6a20b45ef9061007e0902091c7c3000902ee002821718cd00166308b97006208a43cb87b5017631cc08b800518fa19b41384005972e02ec639803104521e7c3ed879d0eb6001463b858d0cea0e4c2ed87e90b6a2f7c12e8c4e800b2e5c05d8c73022e00c4114879d0eb6121c2de80050b32076400a8c4f00b201fc1c0838f1aee31ba002cb97017631cc08b803104521e5c3da879d0f92001416c81df090e12e42578c7b048a164c3398c6f04ea1674025832506da410406381cd181502ee5cb803104521e5c3da87951d72107409182db18ee02ec2078bdf0216111c40c8c4e888f0b640ef8b8908fe20b42dd8271103a217c7f58242881f2e5c09182db18ee02ec3428381000a103c223847a81772e5c09182db017631da091cb97006208a43ce875b18ce1fa45ef8123177a044403f8059189e11241068c7682472e5c01882290f3a1d6c3f48bdf000a048c2ae8c77007a1614342912e8b0b31dc5cb80bb806208a43ca8eb918ce02ec63e455d806208a43ce875b0fd22f7c3cf87db0f2a3ae42c687c118fa09740e88c4e889331845de825d18fa19ac8a342db85b2077c16d85850489111e0938c0a800b00145cb403d879e0fac01e8c6e8817152c642400598c2157400240bb80da111a002c03104521e7c3ed879d10221d6c3b087951d7214dc5c484fd08fe121c27784af18e6153408b840b18ee11241c0838f18de16746bb836700960f3c1fb8bbd0d12331c05d85af0b8600140fe8c4e8893319c08b803104521e743ad807f00b2111e1068c4e8817045c018858d0cea0e4c3f485db088e11242d885b3077a1fc4405840a8abb15746424585890e0e041c88c6f07d23b0a114ce4106de16542c68291190208a463b455d8a96302a16dc487102908a6245848704510b66630848718ce017c06a832718d6321427f84ef0e7a31f438c82d90e0a0d5416d42d9990a121c63382d918ee017c06a832718d61cf463e87190b1a16140f1879f0fb621543548c7d090e319c02f8c850dee0d5463d87390ce2182c30886870aba17b463985db0866452c558473d85b231dc2c6858503c61e7c42a8c850cd6246439e8c85171213fc23f848709de1c141aa87a315562abc72690010f7620ba3d1c381090e18743468ec318e60e34637473d8dee1cf463d4585891a0a44149829d18ca2d8464042d9990a319c24584871032313c10b805f172e0354018832718d620d463e806d0f461e5c1b78e4105b20a442c286c5190120d6341871906aa1ce240cc20d18cd166624584890b32424240ac38107220e4c6378fe118e51fa602b810b00fd1f7612e8c7c8f87121c246804102c91e8601f8489091a02748104799895e31223b3c9f316811d9672a87408be32b9456d8437139d0a5e14b895a8453166c36240958be2025403687c304511d760a381648e7f063c84644658dd62faa01ec03d08c9192645786488e27144c40a46418dd219022cbc4cd1e29164e2c78d6e86af165c1ab4299865a1d9a09fc299027d09662c982588cff240400e40a989fa02a2302c0ad0c09191e529801c8c7b1cfc00e45498a563a0a2a1c521188915062118bd68a7f144c40c450d8a3a3942252c5191b950d5e01e835688131c2c79e8408892b144449d44658b2e44d40e74427884227da1ebcc1707ae199c3358dc887af36943318da2878303c413443879e4e132477442d18cba4282070c3210cba03fc45f90a10e2622ea065c4c52051023e240852906e6125200ec0e10196007404786e505a20e1c39983d7078223fa1ebc08f05a2007406580e1070e22bc1eb904d12090f5e39986e50783187c3e990d8870f259c7cb904d12e5038600e808f05a2066c07040cb803a023c168819b01960386070834d8a3a1b9472841a18a3a070c2a940cb811e0b4400e90df05ea247c8b588fe803b023c0d088af0782032c168838700aa00744b3834d1151007604781a1115e0f04168819b0196015400e802302020e1c1eb80df063a0c046a143d785a2437c45941a18782032c168819b070e15e40118573003a197c0d083250e72015408083d71a9a1fa425243d7932e266c48888b483430f5c4cd83c10342265a1ebc5790ae6197c1e080cb070e0f5c41a897287af0e1c16883d70c663d8a1ebc38705a2023c1e085790ae6197c4cc842d07ae035c56a43d7861e099c11589048783032c04785790ae621240bf83c10cbe0f5c213808f070e005c01387e102ca11944b989630c66055c6b244658fc2147439a8eff0d521fa47ac8994884f14744b787351dfe15443548d1887af0b441c383011c9e3acc3c987dd11260f5c3d0899a87af0c9402a9129065222da1e0c0cb21f6023a19dc4b51f31032e168808f0782032c19d83d7060221240bf8e4f0f1a1f2c16282771ec20d521ebc3011cae1e343e58fa111fd032e1e0833b0196023c168819b07ae265c4cd884902fe11941c5897c87af15e42b9865f07820cec06582d1070e0f5c3198999084e152c2868e6d11c2261c43588b68a1b0b440cd83870682008c00e8c9f12fe1764717850d020222dc06f8d588a1b119c3f0863c884f0e1c16880cb06760f042bc85730cbe0f5c31989990336005c0138465193e) (ReplayFast.packedGroup 6 0x3472056c52105621ccc28580dd015a0cac1298255014e057409840ad815a142c39982b103b60cdc29384d70046049a293c7610a42076c37f87030d7a1b8c3018713004630c434885c30b050376050886d0c061c0a056c73305622d7c3b080dd001602b43608f350dfe141c6049093029e149c6368a330612296a293c527223628ca293ca111eee2ac2285c7330562076c75f80dd00160cd419c825304aa093434284db13ca3cd47ee85dd05770aec34b44db94d611fe1798a7a88d3449464b42df86923892134c05f2165049e30c873320261d847ec84910bba049a0aec2170d2102b63998cfb08d2187475f8695181e23ba053c733066e0ce4158861d0c2613ec11b80a7015a04dc237805f059614843ae86f50a15002e15884db0c2618640ed8733001621b426b8023014e057416f8137065609a43b0805e85bf0574288841d0a7620cc78182df00ea05f40aa805a85bf136c340846f02ba0ac400584d7014e21b430986190c3a1ccc098832b18620cac26b80231d7e076c02f90c9040214847ee850a82bb136c3998335067209340ae868b057704bc10f415d89b6002c1588733066a095419c84d700460c9434b81db0bba3f643b0827c8017136c30e86190c26002c23786810d16117400e86050f3a144420e853b10663c0c41588311d1620bc399815d05621e9c02f8eb30a4e0cd417c823705be41f4008801f02ca0aec354849908fe291a3d3c32520261e8e13e83388f3b1b9415881db0e6614843b08b8f0b06142c11b9115024f0804093400b8e66002c290863b1dfd002e15884db0c260c94005879d046e029c13e81368f3b1ccc3ce400b8e66136c30986190c3a0ac40ed875909f6028442591152166002c090826920261b9414286b90f621a9a134c583092209a42e186968f3b0c9413e83368a170044055816b0f322f7226dc7330c761bfa158c22b0e66187c3e9909309b61ccc0ed8b5f0a160be419b82b10c3e1bfc80987610d7a1e7410986108f3b1ccc30f86ff0d7a1d843ce42b18e66187c37f89e50d720ac43ced0f7025a1c4c34a450b89b6142c02f471383b61242285c4db0e66187c37f86a903b603743b086c10d7a2e9c28585d10c231244348450b8c221c4c28546118e26184451944db8e66187c0ed8335067207040dd8255045e1a54348812d08d211bc22e8de7003a136c3b085dd0b05184683e8ff10f19142e36988731fd23acc83e8a3689b7076c399861f066a095434890f705f200743998de70ba22d7c30f86ff0d5207ac2ee8fdd224e142c26d86110e2720fc36944db8e26136c5904713a0a61c4a016c5bd00591d8629086e10d6e1c02342c3430d0a00723aec16b003e0044290804f00ee133c841406783ba019c472471395722aec3898ab68923193c00e8490824f1a5c09382688eab187c85d474b830246748c043ab80420eaa26dcb2509b628c23a4c45d11091cfe2ee8fdc8c233d64308473d803e004c06946e9890e45ea342c45d08290ee607d83b887bb10d41a483dc8c23288457a8fbd15e117b639a87b88bb714848078e5f1d9d16ce0a681948b5f0ef429f459b822e042c68b43d78cbe0f5a2ccc16b204e440a2c9c6590d923d5219dc33b1e45046e222811b1c91161623d888c8abb007c7c9451f8a46329225dc6e502f1015e14286a6801b0ffc36a815102f6015c006874b0e921e9c09f81d1058d12260ab8e851e6111fe6578bb688f73c0c4138c3c889319943368da4888f3e0c52a440f82ce1d7415c440b8976382a1c9c9211dea21121c6c31f0e7d0cc6198810f022e3382198cced021a350216dcda119e2044469442d98ac20cc443b42a38a460fda150c51f182509c628e8bae84b3148c1fa4245856e40fc52342298dce1ba472590b083e3003c82d416b80223e22091c59d0b363b3a033c4731ae1016685781c280730e9c1c4402d8b92086a002c005187200b401c82af18cd00e66338039000a30e401684ff09de0ac4382403980ce2fdc02c802d000a30e428084ff090e08fc2768c6f18ce0a8c158821104260bac6408b9718ee00e424983911bb62c2a05dc4ff09de1c12033c48700be319a02cc02d000a30e40f88487091a05945fb8197177900b6245802d177a001461c8f8109fe121c2778c671fbe1c1201cc487097212bc1da83b707d6220a016c005187200b45cb821118cd00b60028c39005a00e4627403d890e12340b54039840a319a016c02d18c204440588c6700ea001461c8487097212bc01c803d11063b2c8079073076d00f663b85b500b231bc1c8807f22da1d5201cc005042630e2002c00502462fda002cc67000a00f45ef8039017631dc11487951d7231041058c4e807b00e405d8c770b1a001416c8c6703be12e4257917100ce302c63082290f3e1f6c120803f0f4241840ec8381113a313c3e0803d05b631f4330840b225d019e0028067190200e4243804515120e0405d8c770b1a3184114879f048a1f6c62787c10fb9019e002827100ce049460541e7808a3b82033c271007202ec63b858d0542079c3ce87c9000a019c6378259071a31cc0978c0a80cf001416c850109fa12242468045048a313c0ec8067179a4092138c039017631dc2c682a103ce09c46378393189e091605d8c770b6a0014022879f0fb61e5475c82d903be121c630882d17be09141b68381074e0b6c33a8c72848b)) (q (ReplayFast.packedGroup 6 0x224291895f12c62d3c14582b5871a0a141ff86a91cd6164c72e428b92c2257478b88331e0620ac41787c70a6e071c51f902d02ee01540a982b701b20032044cf1710663c0c4178d010f8e4134044806d82ee0c0c67c8cbb02f60b240a882c50db2330403640898dca340440485230a6e257c4b18b4d147e063c18d81b3096e12f4263817102de2e2c609817907762d0c145840301ae2cc4467835b01123fea158c5230c3a18ec73542af81b63c5c4198f03208e2af478b88331e0620bc75990471596395c5108bdb14d10aae1ff90870da9036e06d80dc851718cc86240db934a036c3eb8abc81b7148c3728cfb115e0a0c11b818f06220b9c4378c1320260a2c0dd80db056d0a9e4158f0302f60b1c36a807503f62ffa06dcf1710663c0c415882f0f8e411c48b891315e63a9457481770c6641940a980db00190a2e188833285071f5c57a42379e2e20bc4198eb31e0642040e9d047144103760e980dd16de3c5c4198f0310561b540bd90470ba201d45708643153906be36a81af02f5074e0e98b3a835f17445fc40dd846e292c8738b3b01ba2dc47c28b570e6a06bc5b9851d00160adc03e8f771626121477f40dd846e292c8738b3b0e6a06bc5b9852b0a3a0a0c15b8fa9215e2da45ab863308520dcc2e987f109c20372141c283207e2d5a141c2371496439c59d8735035e2dcc28e84d11d5226c45b4841d0302101c8444237835e2dcc11b8b711fae1cc47c282b716ae01f41418b3b1fce239c2e88373219a2da2141c23716e21cc413ac1bf1f4d08de0d78b730a3a09d411b82b684eb06bc5b9903f16ae13448be88f3167508de079876f16d22d5c102cfdb0ba506be0d78547115e292c58981f9a2b631a20d7c6df0e4e147459d90e7149606bc0c78535063e41642058e6e83a70bc458990e714962f6c54e41af85e22c4a0b9cbad02e6193c5c241738a3611342a784b3191a3fcc5b383c30bb205cc0798a590bda01520b9c2b700fa110c6788dbf20c24114787414d8a3a45fa099cecd0569037626f88ec816723b426f8ee4815b070485540a786161c42049c475077a12aa033c51b182500ce3f78356805b18341f58876802713c4836401188ba3392007c69f0d95002e007800b21d21ccc30f8247002204845ac8213064a1984081820904e90046007800b21d21ccc30f86ff0b52075c19c805f04261d84308400f8e66029c0078011009200b41658339025a04a4009402d8b4a43b437f40138d321a5c7c082cb054e4322008c733014e00cc02f87610596016c0078a8d1dde35c439e828a801f029c3998011005a11a43b0803318aa0b2c02d806702d636b435e849d0c6e003c37a8fdd01261a440a185c91f660872007c733002200b405384690ec200cc62a805b194e36b424e86370d7a0b2c0b580670a42121c54687030c261d247ec83cd0b3214240078013010e08740f08173037606bc19b40938dea3f7434885c70b8a26f2019c093067100b6016800b00221ccc0538a8d08d21d8401980ad0166024e19a821b0442096c04940b386562e9c6b8828b0512053479d40ad8e6600440538a8d005a11a401980670ec21484309861906720cdc5d38d7122620a2c14482e1003e004c01386e517ba1d241e6879880671d845c78c08805b004405387330d221a6422e801d08d214843a086ff0a421d8435e86c10e06019c1448fdd1ae22e9c0164011814e1ccc19281d7015a16a4008869103a6029c3998011015a1a442d480b303f2010c19b825f0261004605685a9016607e4021801703ae029c399861300220ce409d805f040a1a043b085db0b0612cc25a85ce80231ccc0538a8d015a16a405981f90022010c30981330df61bd400982ab001606ec06e8033032904ce27b83cd08ba1a5c054813481bb0c943cc8e5f04f902ce0568733064a0b2c36087a2815b1ccc0538a8d0dfe02b40289083201e11bc04680b3059604cc09a40ad8e661bfc30c81d7014e0c9406e8c87055e0ce405682bb03a709f43b08490824b1b9417540ad8e661bfc06e8c87055e0ce4864861903ae0c9405682011fba3cd413e40dd8e6601dc23440ad86860d1400e845d1e19029e39980ad01ba06ec0eb8de7064a0d5413e85210ec2084c19a82f903a6029c2ee8fd90e0503761098338815b049400580dd015a1ccc6f3805f0596083410b876102760cac033849104c5049600583550e660c94330810306720cd40dd827d05f2074c2908761046e049410782759be237ec6ab8deb04ea20dc3d940dd8e660c9406e83390eb204a413e85210ec208de6f385dd043207647ec90dc81bb02b406e867d0c26187409387331bce017c2ee87610756160a093c343068a104c00e40dd815a1ccc37f805f0596016c29087610e821c0c14485031ae2127c1f98eee815b1ccc345845d003a037419c82130e660ce402f86ff1bce148436080ad0e05037634587330dfe117400e8de7064a09f429086c10e06029c056c0670e7d029e0eb873e80171ccc19282b10016029c05687410a4209f2056c0a705620c94056827c814f3d3c1658733222a3d3c05690128017029c09382b10c26037400581db0e66070419a84fb046e004400f8283015a059412a824d09b62efc15d868b042a3b5a141c7332166049e165812682bb0a0c3df412781ba076c3999013015a0c3c093911481bb0d0c1a2801d08ba) (ReplayFast.packedGroup 6 0x2d3c5a68f630c5a18cc2288b4284ff119c3938312816b00cc0c380b50a2e09fc15b903f087a2cc42058b4f1f8a155c049888d0ba22d0c781910517dd102e2688033079e1474297896312be1c9c79281c307931b7c74783211e961324262871f0bc6102c0d38bcb10ae022c1b083b484ff02d428e8469147e1dbc0de80f307922cc45a18b4f05f61c9c316833a816b037424f82b7207e2cc47368727169e02d43e78fc511ee155c44685d51e061f2c0bd82c5059209fc35a904910d1127e06e851d08d228fc3b781bd01e62cc43dc8b430e4e08145a744698a3a3ddc3be8b4f0f1a1c9c41590af1e422cc2209c033169a2d2c04485111e2e10e41ff87d710ce14e4491882f0d522b2c0a780750ba21f1c209445da14e0e1c12b88ce888f0c7c1c681cb84ee0b1c0fd81ca88270354204c1eb057a09dc3af82c6880f2f6c1aa44038066462c51f40938dba14ac04943c981e61dbc5a1854116610e0e3ad87c486271ef425a89b485f714a42ec84291e420dcc43987711012194a157c07d10490a0e0198b4b038e111a134c3c90c0d09161578e6a83471d1c121414d9b42370405fc6711b7d00ce01980bf0e6a09a208cc78f0eda0462019c033017e1cd40df8c96806702fc39a803301ba08dc0a68a31048a3e140058b0b056e10dc03e81a301720bec58d4245846e053451880bf0a3a1cd401980dd048a2c6c7d48283056d0916591851d0e6a21ac15b81c10aaa2c2c2ec8dcd1f92152459241a3856e037c411880f184e1e4c0d1414d806603740a6800b056e02e405f8f850e6a09141c18a470626294217dc45905f50e0e122814d00160adc01980dd017202fc7c2873516be3ddc15b80dd16fa2d9c189c459086e01f417dcd3d230a343a122c14d00160adc01980dd017e3e141228b5f00160adc52391391a162232122c51d0a2e2fb436b912706a9053605f803301ba0bec18980bf0a3a1cd40a683831d523ddc122414d96be0adc05f851d0e6a2df45c28ea902990c4e01980dd05f60adc28b840316be0c4a201c425077a14a436e8bed1366295a189ca5910d62e1217dc51d0e6a07042aa8fa905f60c4c1c1cf7714a10c4e36e852b0a2e0ef4189906918663352189ca570a82291a17dc7350a3a3ea40e0855505f62df45bd8b5d1f921daa17dc1c10e6a15545af8529170a2d9c2ec837318661dc2141ca31164621ac21e903f16362c2c229805f1c3108de0c08187146102fe05f823706222f6c17d4237817e08dc0058382846f0c4c05f88af079a08dc14143cd9e2e20cc41586d50da2174435490ce86272e0452a8181017e22bc5c1803301ba34e418688730ffe3d8c732862d0c662de418982b7017210f45f283178cc61b52189c30f01ea099c1158aa885f70c9413e8c508583053c433417383d6130c84a40bf82e602fc78b88331e060b048238abc817f05cc1608b5f017d0b064d28173964205cc5c0873316be2e0c47b86a909d62aa20b9c17315522d7c17d8b8283130c547b44033831200cc39a918d06a90ac6281850521b109161228a56829b40fc5b340338312169c01981890a362c8c1588ff31616176439a85ed029a0adc20e844d00fa2c6c6e68fa31f921fe42e98b24856300cc0c481c1056e1cd4736903f1615062601983cf01122c840c486e5031e43645544189879e022418b803316420624160816715e205546ae832d05622aa2160c033079e0224590831706262e0c02f82c086270c4c6284317862e00cc1e78089078f2c841adcbdb15510c5e0e283cf011200cc590883915510b061e7808914aa0c3423d8c4283130f3c044803304d22c82019c2c111620b0401981bf0312169c7bb8a5683130b040c480330b4e2e12160c3cf011206245c1803317023f1c35488f6831300cc16085470e5e06240e08e6d06b61cbc18b8f1c86b70adc5b2807d090a40d20c4ce6d0a36154c3dc8ee7089a0adc52b8b6516f63f940c442c180660f3c04487e51701060e16085d2806700cc1aa818286af18cc204418380660f3c0448aa882e70bcc578403386560f3c044818306ae2e0c02f83cf06b63fcc0b98b6716fa3c842ec852908520dcc43d87710ff607ac1ca8033187d0d6e0df8a59060e1df423d878c86af017c0c18357079e02240c182fb06b60eae18a833286b706fc02f83579eee44e4184858485f7155c7e288f7061217442ec888d0d522d8c02f81eb0c8630f4045840e8307060c1e7808905f61cd428d8167059e18a437f870320de1b847078d7085f71f3c5c14183879e02245788af51f8a0c24446889110561e440c18a21037e3fcc7908ad6835f08bc7ce40b586120bec5a74089811206bc1ab80dd05e20ffc35485230dbe02d21abc089035e0cde2ad82f1169d06be0d78088822304446cd41af96be3c5c4198f03105602fc2ad81af15590cae291862918bd02fe2ad82f315e902be05f83c7032603a405742bb8836007215ac2f514410ac631489cb1ef208ac157cead0485031605f80c48397087c0e5821c855734043e38cf906060b1436b8efa85173c5c419882b0555036e0dd85b68113037406d82af1e2e148c0448b0314f218a40f48b250dbe18ec38241e9852235ea044c2910a461b94158808905160aec4c5818f03d20ad4170cbdb15590aee78b882f1d66395c3728a5911a2234c50785930c52272c1158cbf1f3a3af2145c2910562))) (q (q (ReplayFast.packedGroup 6 0x3c9439381e903851a1636089212256058428e87272332016484146818e623a5a329c6c10dfd190e30f86fc8977148436084bb02c23b6a31acef10e45187639289c68c370c845d9422984523d2a30cc6c1190511760e6845c871b39547b640af863e063c37582ed07161d3c1c5816f02e212dc29080af009e2d841c640af8a42063c07084870d8202bc60346139fba14322b4d077027a019a1ebc92108b611b423383932106315c2b3856907ad17ce31c851f03ba3f722f6c3430829178e171912305d1175e5c685d585063d522e3c2f113bd170e21e8f908b531f5c03645a5831e0c6c1768a82894f0d7c253406d9e2e20cc781882f1a021f1c036459995ee0bcc59340af9dba02bc7b84555882a00722a4c2f315f1151e0ec81db04c10e5e20f83968a830074856453d889a412a29cc5291cf90fb627a850707d9149e4e682f313b5142e17a8ab889f72f6c53544e585e22b0a26fd08f15f1136e7348cf889af3ddc59344d585ea29aa255c2f1146d11a61788468893f395c51b447d85ea288a234c2f5158511460ba81132301111e22684d4882707ac854440b8606100e67f8f308493146c12483f907ee117c76543c9831e0c6c73b43c785e22caa10cc1d903ae08621d6cd8b1b1e19b46ba438b831e18d21c3c6b917190d8665f90ee86b70dcc20f82d4869b146c2269002866f395484e43138a2a3cc447a902e85c30c841709137003a0ee2170c32105a203fc26481b6856b3e6430b8f4685571c8438f84c9216d0a0e32e801d1c9509fe17882f5138108de1788ac0840b0bcc51141e988ce26d20e9c2f11469072e30d85e10d3103462948f3708560dcc3b9880922b22072044c0b5011203440e58033133a1cac73d864b06423edc75584f30a0e12d42648cd11e5606e478e82b701ae037405c82f11636074c58540d181a2072c0f482f1164a02240fc80b483d3022405a8f85039607a40fcc34d06a907a61788a31046e0e2c58540d1811202d47eb80d1039607a41788b2483d3072c04480b51fae0adc7c2873105e22c2c03e88e71fce0dcc2e890cd1635072e0198089016a072c0f481f9046a0adc3988f85166201f488b8ed483f300cc5a78b031f8a22347818f851fae2cc479b82b683d300cc5a7852b12c2257451f81811eee2c0c1869155213e310c3988f85040a39940aa81511662175c27086db0db215943f841cb8e56192c5a181cb06423edc75584f30a0e12d42648f3f1e563c740dc8b31056e037406b80b903a73cdc7c3918e839739ec58181f9147d02260e5808903a60a0c78b882f03d20c6c0c782ab05c107a60e5808903a60a0c78b88331e0600cc19b90471af62c920e5c1d3011200cc5a58337160600cc18d818f1696144429e88331e0605ec03a9047159620ac36a85d1105e1f1c37281cb05cd074e0448fcf016902260198089075a439c52a82b514b207a478b4089816a3e5c13f81d3056e00cc05a8b4b147e022421d8f8f0929074e20180b50066071c02a8f9703a50a0e17883c6823700cc1d640b5862602d4141811b05e2101c5914313816a0a0c8738a5680b301647ff4283816a046c1418407059e439c1898a5906060bfc17a869d04d628844468803056e0d54387870d03d620e4854866d0cce13642728fb901b90c4e28e80330e4e43ec18e8e6f038618b432e90af14a20bec5234283816a046c13f828305e22c9418182ff05ea1a74135888d056e44a40798b1a8507147429786df0e4e3a3c1908bbb096a1c7c0de865d056e007481f82f1127a2c2c73683c884ff08dc64c81d385e228c2068cbdb01a106d641c8354823702d408d8b811e2e20bc4198eb30f8e20ac78182f11cae1b54823817b1646295c2e88af31af601d4372818f088e2e1208dc0b500660c4c14182b7039a09ac81f80b9087a17cc17f827f036a3c5c1ff811b10661aa406b8f03119e074a0dac2b7079e2d8c52a8b83031e0e1c793831f036a12dc263912f12363f0213fc2b704d60bfc2f982f1087a02e481f8517079e09fc5858a31164a14e4491811b081639fc03a85d101ae12dc26384c9076e11f423c4283816a0c4c28b8413059e0a0c78b843907fe1f5c29c892315da437c41986a91af61a7403a85d11e060be40e982e10dca063c176803317b603c40d98a6911f22a4c73088bb02e235cc5c68e4b06c205e20e9c1d311a623445078a59213a164c5c68e54850702d4189841306b60a0a209c51704fe3c5c21c82f107fe1f5c4338539124620bc3548abd029e01d42e887c7081229e2205c0b904d60bc4590811b20fe1f8a189c0b50066037404483130816104c39c918d1551104e4c789910a4600cc18f8413039a0e1c17a8af11efe0e32209c98f132200cc2098b6308c6063c0d980af096e131c860902a88273c8443e877b208e2bc44448aa88817022405a828314aa2d6c15b4313811202d413fc2f11641081641591170da502d62098033169a02d45818205056e40fc598827f01ba102c5a78313080e28fa13fc03308262d3405a8b03040a0adc81f8b311fe6070c5ed80d4840b14745a6820504fe2d3c1898a3f0ede03cc598854916850c4e6218f6310563c0c3198f210daa05ec5a18d07166109fe28e8b4d0e4e42bc5988fc90bb23c8421a8ccd199621cc71b881d08b60dcc5a142058a3a2d3406e827f169e0c4c51f876f01e62cc41028b428627) (ReplayFast.packedGroup 6 0xe62033c54b1a690176319867b10be20246808f2e80b3133428c80592256053c02e81e900cd09fe7ee838c83d30bfc181884702ee22343a9870f10fe19ac36a406785e207a413f832500b2019c895814f233628da13fc05d00b244ac0b086c104fe1bd417281bd07ae1582172c0590dea0b944f981e900ba146426686c11d9e0d1c895814f0b8e02e421e90430eea05da172c0590dea1b0476c861503d2017417889df046f40fc58841e98a32016489581610d8239ac2668ecf03d2420c11b8e9d06ea2e3c393815f029e1f84505817711be1d4c856887f06aa0b9436a823f179a04a42e88c4c846f0c941ba81c30ac2107402c8b8f0e4e07a44f98519099a1b0476783472256053c5058177207a26aa02ec3c904fe08dc645805d078a293428b805905e228d446c912b02be05840a78519099a1b0476787e1078e0d5405890ad05c90f2613f8237191601741e28a4d0a2e01648958519099a053c1e489a8878b09fc11b8c8b00ba0bc40f48a3480bb08dc1788059225605840a78519099a1b04767827f00ba0f1458b851707ca1dbc099908306aa092c05883c687cb09fc02e823705e20f1458b85170a32133402c912b029e27741e4c0b9078f211c3c1888d1e8606621e2c05d046e016489581610a3213343608ecf04fe121c2978e6b031e420c2fb84db0941017611b82f100b244ac0a786c104fe3b6402e86150a16277403e817d0ee634041aa83e50a3d08de02c912b029e09fc192823700ce466c52e4237878a016413f86f5078e44ac0b08519099a1b0476784870a5e1b94735818f046d0f1613f80590d960f1c13f80590d9601745058a5c86eb09fc02c8519099a1b04767912b02c2121c297818f0dca39ac02e82378bee420c1e484a083d3016436081e193960d52033c6cb0d0901760c7869680b3017417a81e103d2019c02c8c8b099a14641818847111a44a43878a1f0c5a03d473a4059864a146402e81e100b21c9c17a844a80cf07a4192851900ba078402c872705ea019c26681c30e7a09c413583751916287450f80b9046e05ac42c8d2286eb289c573886b15dd07a6192851900ba078402c872705ea09fc5128c8b15f5078617a805d0a321dbc0f0840703d211a417888f3138108de26685191db6183435483470da22bac74841e980ce017417a84070a321dbc26683250e4e0b340f48237017234dc5e88858846f0bc44e041e985e22ae20f0c2f504fe101c11b405d85ea0dd402e81e105e2322c50b41e184fe0bd40f4805d078a146427287271f9207821e2c5d90d0107863938ba71c3d01761ba81e905ea019c0f0870919161cbc81f8f21143a267c41584350ba6287c1aa845b01ea08ac79088730f8e0c941668def1aaa0c0c1648be70b7201720f0c37505ea019c63a827f0fc2133428c8325078a112c3938f251f921534166812f03c1112e5058a26878b0dd40f482f5099a0c940e18f250e7a40fc56e437583d20bd4203837505e21a0481f8f21138220ac07985d315750dd617a8407099a0dd40de8f2509c90dd613f806705ea07a42038519064a129423487271f920b3469b8e1f0bb22b4c05c89c483d30bd40338c7504fe1f84266851903d228946458afb0e4e1b7c7e48927141a2b0417e911b029e18345d3910e83d30bd413f823704fe0bd4033823515b62b942528597139e17c405c8374836b203478d40678fc2133428c84870a5e019c736845f172a450c76c83591ffa05ac0f884730d6e1bdc1f990ff00520f140a185c080cf0c94266861b03d2112c13f87e105ea1cbc39e81b505e2322c50b8e9b144a2304372901900ce174c50f41b585e206d4561473d933e322c4e8461b8c2a112c13f8519064a1cf43938fc9059a186c4e789c50bb2387a30dc3250e7a0b3439387e102aa35f4239861a8e7b146413f844b0c2a121c17a89cf138a27442ec82f1203227042e9818f0dca304c4e4444b8fc2133428c84870a5e0c94081844b1fe639b422f8b9522863b641ac81c31ffa05ac23986b70dee0fcc87f83c5205617062c183790b820eba397ca1b19162b72340c2f1156d142e1788b0e8897040c13f84cd064a0b3428581c303d2276422583550ac2272c3548f5d029e065c30683eb1a49142e13f840705e20bd455b903f1581112e23482f105ea2aec2258ac0880b13ac1aa427f864a07e426685190e621a042028f1d1e7e142c397827e8a17133428c87311e3a3cfc285872f8d823b3c7fc8f088a170c940fc84cd0a321cc434084051e3a3cfc252850a8b2f41742cb450b864a0b3469b80b905e2142a252c4cd0a3243fc066816b09491c861868aa08797049c1e546ef8dde3b1a376c56721e10cee393833a80af1bb402b471f8a2a40ba27bc58d223d02a627b80a882f33b140bc405d812e0172389c1db1e15056e0ad8fac8c5f18bc6b6810b0fe91c4628c84cd0496090c05088588dfb028c42c46fba2422c4237ac6c120691b8e3638e4489070c8411441e18dd6133449383930d6e1464243852f221e088410f8483211607843b246cb8e4e21dc360919907d2248234bc6e5090e14bc3608f6d07ce24822d2d02b0b49136e181831b07923de436b827709b51a2e0788547230d0b961f1822b1c4211b485482a9024a04d4041813c81df048c2f340a785ca029a062c73110ed019e2338519090e0f0c03380ef0322031442e813c83d3)) (q (ReplayFast.packedGroup 6 0x11a6212843b16890c061808a4088bb3f743538e54889701644b2416f82de3772213c343068a1552207cb33083e2d1215ac625056901ce2648072881704a48964407814208e43a144058dbe4402201c05913d10196032887887db13d45f043e989e63fba151c50305450f9602c8b50857715f41a2828305750f5e2b386c48793005c33f80cc874b005c011863d01990e6e8118a3c837340ac0dc406b82023b8c035810087330e0423b42bb86860aea1abc38106d50d3e1d28ecc867b109c4f8430b8b46405a0fec5bb00c207f2180c301061a2d4a155c3210c9a0aaa182c1bd01e20c845dc42fd860a2d0417e8b18860b0c141858afe864b24841f485608607222c38542f582c6409c62942f18dca0c447d78f1919ee12dc35b804e85db2b1c1a48ac4858b0c3473242c1890e1bf2143c0b1068e213a0fbc5d30bb23a32049c423012507a67b38b0080cf019c69241d5862a40720d9c597094a337a059c429016505e60a1804e816718cc1b980b282e310347e240af896e2d848a6405d8bb2110c1ab85d306e601743fc810b073501b605c89c280b3439c0d9805903d202bc03682f1140a28447cb8f17106620ac78188670daa3cc40a791a307de0222036c171015e07a414881b3142a0bc4036417180b202bc0d98a10815f07a40bc8fcf02e23c5c4198f03015e06cc17888671e62053c04483ef14fa3f6c539417982e202bc14881b305e201b453f4171815e01640d98e5a815f0164192838b015e02dc14382c1011102be18d86e5031e0b9c14282e905da0c9402c838b02de05c426484bd096e075482b80af01c21754044801d0d7e3cc41898179067a1d4c1a381f7180e21fc37c910b0b59075637282ed052206cc02c88ff156212ec0ea808883d307a40d982f5073107a60f481b3058a0bd450142c59e2e20cc4158059064a0e2c05b86d101121aa4160c521058102be057845c83d306cc02c84d483670bc40f4418b82de062c0d942878d521b0485a808883d30c0c36f90e703d23c5c43383ff0fae02dc419814f0d5202244158f030d3a148436a817b05f2211c2e880751ea612d42678723050e33a47b6851f188e1c7410e825101c90a1e7a98bdb1cd63b1474d86250bad07a687383030dbe0164192834f1282250c51983211f9e2c9c0f4828701123d6479883130d521dcc3bc8753068e147c3e3886510fe07ac58a86d51e42174458682c51e26090c12581b3045a35cc01f902a858b3f3c59383211286250436f86090c4a185c7a382d10e462c74316828308463bb433c8277064e0b12143c30321ce0d3c02c8a3306423f3c59381e91286250436f84870d8214847b6851f0c4a185c58a8f470a2e0b443918b1d0c5a0a0c21183bd05f63bb458684cf07de20f442382871ee2200c1168e9883d3016487381e914650d3e36f805904560c745ed914905d23b1446a8505069e0e1c16143c78456178a160c4b705823b6a181c059064a0c0c78b83ff0fae02dc2d4882f10661aa40448eb30d3a148417c884706c212dc24f83ed03650c0e02c8325078e2ca417a830303aa2afc34e8089111a33e436b8f6d10b63cd21e3d0e700b20c943728bdb14b60bd40ea8a2301123db442d8b8e878b1b0429083c5171d0dd60f58374878b332439c42c38b261b941158e5505850e661788a5e86c30fb473c434f80b211f219ec3870b26148c72e8e6b197e1bbc75e42c386c239aa10dc493016907ee31c821b04ee07ec16142ff83f6086a0f4c05903d2458a0d7c1af1d7907a602c82f509f5074e841824a8343145428b80dc823b1cc422c81a080b3047402c91910111047608e81d30cc2016405a82f503ab3cc43b983130f8e0cf40ea81e885cb185c72a90991c85074e08e82ff069e0b940e9434f80b202240fc82f5023a0bfc46b88db03d10bfe17f80590112147417a82f1069e1dbc1cc8935126607a21ccc235069f0164044834f080e0bc417a8399114622840f4439984d6102a1a7c2f105ca016404482f5080e0d3a17fc0590112055c3ab82ff05e20b9402c808905ea0d3e4a2894703d10bfe11a82e500b2022428e815705e23d6435482ff080e27742ec8f211c1a40641aa887513aa174c74586290a3e275c38f85030a790bfe02c808902ae01f40be87750ea63a2c43f871f0daa0e14473405d8bb20172172c73100b202247ac86a9080907867168a8b1a790476172811d00b21cdc05a411d85fe12ac02c82e5016a297408e81e1149211b47988753062621fc1a390e10da907867ac86a902ae38340f089f285ff0bc408e81bd17760474079851d0ede016417280b509020bfc5958b11163e176429483730ee10bfe11a811c85cb0bc408e873108e226c425a8fd1023a3f5c0fc8a36823b047402c82378e6e022208ec2e50b8e0d5417282ff05e201640448481165609ac7ac86a9046e13441a789f3017210f479887730ef21d4c18984890eda21fc1a384dd023a1b5440e80750ba21cea1a7c51d0c52147c281845f069e0fca1bac40f19050bfe02c80890e623e1427585a70d5227cc2e381571af212640c3881b0ea61bea172c32505ca43ec20381c285cb0d5417281f90a2a1b945ed89ab14ba055c1358b9f0d52100c28f82f913e639e40bf848885cb016404441e982ae14545cf82f10606102c798869d0ee61d4c5d48313111a21fc67c870f0daa1b6c33585b1070a) (q (ReplayFast.packedGroup 6 0xf8a0b6cfdd22a502b6019816702d9026e02d80ad0e6a0cd417c809b037e0a645af83331bf607ec17f82d90e6a147419c82750c3e3e1437f8e1b14550ce681f8a2b1cda3aa45168a2f178232540858f7c85ff268434b83b883f7026c0df873500b626ac51b818705e6289c23d87830cf2293c3148e6d0dfe386c52441c59e3e31fa056c09b0532016c0e28189015a061402d81fb06120b662c28fc483f7016c0fd8abf06720b1e0f58c830c72053c13b81770ee61d4c3e3887f058e0bfc36a41fb897a0b62056c05b038a026c056829916be0614594854903f60ce6354868483f707ac59481871332320c63f814f0ad615c40bb85f30eea455c5bb40ad81360a645af833300b602b419c81850a4e07ec4ed433989ae2802056c9ab134202b418486dd0aaa267a0fdc1eb1f8a22343e586dd061223dc7e586a90ba207ea199c05b0666147439a833505f241f488e878d20aa00ca199c19b038b071404d42998a7a0f1c39a914e8517428c78b420589b20b1204dc299092a0a2c04d805b05060ccc19c82f90e6a28cc36e855504091256145809b0c86125452d428b8d3a026c02d8f4f16be2a941998315051629742ad8a3485170ccc17c828b088a144434590e4851728dc179828b144d1a2e34589228d3b026c02d869d06660ce418a8735134d0bfe2e882fe8d3b1a7404d805b154a0ccc18a855b13411a76321809b09ae125450046438e521a7226bc1851355026e04d84958e6a1a7204dcb5f00b63d3c552833305f2026c83e8eb3105e3c5c26b8b868137026c5af805b154a0ccc17c84950c863d8c6cd866b0fe5190e0c0819f0f1a2ca423d8548892b111424a409b96be016c55283390e6a026c0cd864303023ddc0cf878914011a9638e89fc8d3b016c19c46978dba155231ac1550c691a2e3358d9a8baf31746be4585911a20ac78187cb0bad0ae615f8147057115562c2870c878f016c85943ab8f1a3c0c0ba429980b60eaa141c05b154902b64d087cf1355017e141872280b70a6402f80ad00b60f1c345818505e6250c2aa468b8fae0bcc340ca3321d60be44208c6c85b33ec401942998d020f1c02f805b0532133416c8735108245f417981550d1610740bb87730eea3acc84089a11f361bfc4908629068e3e44516468b93be28dc0bb81810ee61dd4759878121123dac58f844d16311a0634087330c3e1bfc3548f5b00b51a167ac86c100651a0602d805f078e1f5c17984bd82aa148459389db208e1dd425e8f5d161a1aa4267855f1d9e2c541a385c28cf71b7c79a46799ed6122433c427584ea28d233cc14f225600ca321c9db13be41344d046378186058c623463582ee399c81b46318d463152020c04105e90f1e18783c68c3745343df804e878f017c29086e505960f1c77f8e6b0a3e186c64e85f68c371b9430d82f5008e42a230dc5211cd6311c85443c78dca1adc1e345f7a29207b438e90270d4917c649290a88bab1aec5c645c783d607fc7b882be8a7b1b9486c41f58496091c0fa889a894f285c6848a2688a3055c3c5878d0f023c0c228440990663c0c4188781105e3acc0c08157206e39648c042bb8ada0aea05bc0b700650ee6179899e85430a841bf8fbe87172a1c318835a85cf0bcc4e141af8d921b1c72a86df2202147c38a81ae854f07747cf41a38346092a139c6631c0506163eb82e7081209cc0c282a70a6e073416687251b650b9e204827300b23c5c4198f03105605dc36886d51e62053c354853d15950a9e139805908123c5c4198f03105624344878185138614dc0e6838b02ee1b441ea8f31029e1aa45628acb0636129c1dc427386323c5c4198f03208e09cc188818f0dca0b9c2048f17174e20bc3e3883304ee0a9a139cf1710663c0c8238511081206142e38f1710663c0c139855b0ba909ce78b88331e060f54798827315b9175e8848c008bab0f547988ab704e709cc01945c793a234244e042a1890e0a820c2c7d7030909661dd8258830b171c02c84091e2e20cc781882b030a05dc1ff86d51e62053c3548acb0a7a016478b88331e063cc456583ff0d52035439286428a7b016480f853c87170164568855b156906162e384091e2e20cc78185d5208e3c5c4198f03081214dc02c855b156a0e2c25b8f31030a2b2a2eac059208e2b422e9c6a91e65171e0dd8409062a245425b85c70c6e15522e3d013066510fe21f85d9124510261e68f1707fe20bc41988670d521f1c4158f03029e1b540bd85d100ea10220e9cecd03a517067988088879b0f342ddc05901a915560dd8315122a155484945b98402094431a43c980460f2201ccc7100711596213914489e700cc279430b87e20c2a006c00d02ed0cfe19f8564855f110c15740fb81fe007407d41f383e60afc02382408b6301644b345ad80b229122d4c42f1671165e02c8a408aab13d425b868a8a9b066c8c544a7899e129a155c0d7055514f66828ace8a270c748ae450b8a5a3abc3be409997e202620c1c5d90852060a0bac15702e913ee02c895289e7016451f44eb80b2274a272c0591471137602c89e089b714ac47844d5830228a202ec6dd00b9044667781111a4912f603e87511e4112ee2948f48877344dc1dc40a7814e41a2255c43120e912962899194893f043c08a8cd68227044c6894493867a27fa23ec15f07dd103e207843308422cba23bc12d084d) (ReplayFast.packedGroup 6 0xc3e00b856885eb005c8cb42b5802e0ad2178c017066d08a600b822885b3005c7ec42cb802e3eca163c0170c390aee00b902a8563005c3894295802e1192144c01720cd0a0e00b8cbe8503005c606427f802e15ea13ec017179909ce00b8bb2814b005c052413d802e04f2075c01701d5099e00b8fdc848f005c7b84245802e3d1a121c0171de108ce00b8e928457005c42b41fb802e3a520f9c0171ca9079600b85828053005c0144173845602ba093c059147504663ea8b33168a10a45a840db8232036c0938425085e2dd2093c493023327d408c842d086227ba08cc9f513da11145b540db96fe0cf421d8b6c81a7187c057402d80b6016401687d7121900d687480ae805b016c2bf81db03ae15bc0ee8173089602dc23982950dee00d436280cf002a0084016887701a604b40df40cf87c602ba05bc243015d00d62bf856f0aa21b1200ec05b0039009e06f81192111008e4e580ae803b0164567401780b6005c00e8059119206143f085b0803b005c00e87e10a99007602c81f3002e225c3f0895107aa16c200bc059002e049c0678035002e049c067803303f602dc47d88d4802f009c00e8017089a036c33f81f3004622b2013c0db016a016400e8017089a0f242298341004e26144b7897d01720d2439a8d3a804f016400e801708a6113406d802712a225d4011c7350045009e02c856d0ae6036c00e801708a6179c22683410bb2009c02d863e804f36f42a58e2e802f049c02d801700b2232200bc0590cfe049c02d8017004e258c0b2842701ae07cc0e190370302055c2288d6281b7007422c80da824f049c02dc05b015d049e0c285b103ca007407981f30a3a262c02c8963024e24c20f2c01d002e0d14013858101f639c2093c157030e01644a8900d12aa191c3148dda819f2d7c02c801d002e0d0c0f289550a4608cc3238127089a32343938629019e41c2119c0590b0208ca0f2c0590b02079439382338b620614464902d01ae0aea0f2c05912c607944b78515003a08cc12285b10872061429d88c9105e3acc123877d1261091e289801c848b1474754423392de0d042b9856d0bce324c4a841e580b200741a0834506861c9431e8bab03ca25541d281f311722542067c2330aa5008e00e851d079e005c2bc80230ada016c7d4862b019e1c0c3a08603031108ce0968121084d080e19c878a83e701644544189848e02ba093c01d06820d148c140db8c9e049a06ac65b088d02be02c80d516be02bc0c4835501b629ac55881bb861a43aa057c18901b6016406a835514d628447d881f3015e1484178847e8313036c02c80d5030a02dc2888189140614841798a050dca0ffc35487010e0a1ccc509843f1412133c2508ed90bb63b6c2bb85fb17ea178c19682968313016406a80db209a2d7c3eb8a6e81b70d54148805901aa0f3406d8a1103022d7c5588f77058a455464786d902a21c1c14040db86aa016406a80db04fa0c542db40af80b203540dd80ae81b7016406a83150b6e036c057c535090e01640c280d513760624535852108fe0c448a786e508ae0ba428480af0c0a33ec557903f0abe2a52057c0ff1cc202bc7da4189831206144dd855f153e02e4101423184661692101c55f153e145c267805901aa080c1f785210d822ac40a78847136e05c43c18803068e29ec0cc8e6b09ce18241f04189830a016406a89bb152a0b2c81f8189155d07ce01985ba815b02b40a241d580b22cf20e0c5211979064e02c896a82e70164486416d82da37fc70286651c0d05b60b6866f0cd238220b6c2731c010516414866d0ce638ea056c66b0cea38e204dc09b020e043c69a409b9aaa045468a405b8136002c0b680ad0136016c0b98145006505b6056816d0a421b044e5805b180a057c0b082a7171e026c141832f1ef20ccc1549141215211dc16c416d815a016c0f941459eb21aa416340ad82da07040c9809b00b602b40a284df0b32075455f86dd1f8a0c242ab86a1111a174456c87cb221232220eac1c10326026c02d82f303aa1a020a2c5210382064c18c87290dbe05143808abf1b3a288a056c1c10326026c02d803302ce02b4118815703763572056c729015905b60c981c1115e134c11880b5048a05b451142458326070445784d3046202d40b68af9191e09dc6b542319f622be447d8a228383026c02d81c10f99080e394867a8327016c04d8193040602dc0b9c6c1054e07ac30c84c318fe0ae42be86b102e5080e0c987d7016e148410181850a22129c78b904d046220ca101c0b70a421ca436f863b0e01064e05b85210dca22bc04d805b048a1b047b682a713963014312861702c2057c29e8aa5061e08ac1588f790666064c13082850552099c10190a90cbe09fc09685ec848b02dc29086e5013620e429e830f045606448bb8e6b0c6e17dc854423195f62bb442384cf15b907ce1e3830f04563de46bf82450dee07cc1ba416d8dca0a4404d805b107214f418782f482d7064c1188124828b016c3b08521052214cc36f832b18be192414486250bae11cc0b5814502da0ad437486570bfd0bd6115819122ee1b9429082911cd61a9431b85f105e90ce6745878123020f4438f4335830223ac83e433381ea150217fc3ab20f90b660f585c7057208b40b94289a0de3c7c14442998b4e133469342758a4232da0fdc0b7133106fe0108015019a))))) (q (q (q (ReplayFast.packedGroup 6 0x16400587e5158d002e0ce805900161cc4566400b80b2002c0c28a18801701640058e47105e3acc840877d15a23e5c19e419d801601640d98acd030a28640c0819d159207242878ac6839301640d98acd030a002c0ce8ac9085e040c0e481e1158a11846e341e180b206cc56681851432002c0ce8ac90a220e720cec00b020606cc02c8acd030a07240ce8ac7089e2f0c77c8ac4833b002c08181b300b22b340c281c90876067422a8dc6833b016400580b903662b3421d864f030a28640c08511158a210c41788311d6620040f08371033a035c20d84f10615078602c800b03662b340c28511158a210c41987f90876040c0e486611ba6034c6e886911b5217ac2e8839506963b420d9c05900160a6456380b9036611643278877174a2b2c56282ed086e07820d9cf8500b22b14564800b05322b1c05c810300fa12940d98aca821b0604101907c80170164005810d08ee2b32086c10d227e11ca086c4730016016423d8acd037a016450c890b08960cf473d810d15a1112e02c8a191eee112c568447b8016016423bc18514323c5c4178eb308ee1df419e44778016016423b8f9715a111de0058059030a413450c400b801611ce02c846580b6270a0f6c70103da1bfa22ec6050bf202da225c6df077110b62d08318802f076c00b43e7883e16ba1e2c02d04cd08c60ed8230854f0a9c016436180b60d82195c34106550b6602d83c4821f116407f810e858b0d241f341ed8dc20b62099c13309c6138416241338a561fc46214115899a146414c84710d1a11ac099842c821f193c20b410d861a43ac0a84109819207b204dc09b1a5a35440848df2820f041c0868d11022a3502086c10f217d042e1988da11a8e042c6784007820a001c225810d19c507b60f6824a87a736846d283d31b3d088622c864f08ba1cc420b4113859a0882082c1050225117607a80ff04a61cc422c8877184e047220bc419082e12cc86543fb86860fea22bc13d05d5112e225859b000d112e2cd849e846316f411843e7883e38b21f0c18513cd045e6fa86631bf10436087810919b5041608681048227345c08b8112820f368469481071a8d0e4e1c989e7087a0cca1c9c43b087227a208cc05902310e2e1de853f0c120e2a018c03106dd0cf602c8ab485ef016417b41058b36345c0828d30866f0164582416d8b1e183a0a2c2bb036102b60b680ad0ce205120dcc25503710c9613381f30e0903ae02d805901d62b3c3968059067a0c9402c833d06660cdc28e84cd0c8a0cbc52140eb80b20cf40758325830a413452140eb80b2000419e833301d60cdc24384cd0a320c9452186c1136e0d1c1c9818f0dca39ac37483e70c120eec59f88470172145c40183e08727133428c8171160d0c961998059066e03ac19e819b0a321334081912b0d82053c0e18f77160e39ac1928f8b167e0e4c8d38271168d05ae37285d2815f05ac05741c1838202ba13ac275015d06fe0df80ae8183030405741a3834602ba0d7c1af015d074e0e980ae888f3164057432b865602ba202c405015d0b0e16180ae86c30d8405742e585ca02ba21fccc9015d0f161e280ae862b0c540574413882602ba188c311015d10b638880ae81cb03940574249849202ba15ac2b5015d072e0e580ae85e30bc40574427a2ca02ba212d101015d0ffe3aa80ae87cb44cc05743e39d3202ba1eaca71015d0f468c680ae879b3de405743c99f1a02ba1e3d09d015d0ee628680ae84fb09f405743aba1ee02ba1d2ce79015d07ce0f980ae871b185c057423f847e02ba0f6c1ed015d08e611c80ae847b08f405740c9819202ba11dc23b015d08be11780ae845b08b405741eb83d602ba1c2c621015d092e12580ae86eb189c05743418c4a02ba0f7c1ef015d090612080ae817b02f405740c3818602ba19bc05b016a0ccc19b833d0a560d021aac51f015d0d0e31480ae8683120479887730ea60c4c40e887f068e0dc436a85d1070a2cd4268845f075d0cde02d80b5066603ac19e8059167e0d0c05c851512d214740ab8355160e0cdc5218f310ee61dd45cf8ea10912340440086a9166a139c274870b1cd618b4304834107bd0d5629581870dba0ce43ba8f30868b0ce4445434380b6016459f80b50d6600721a0c41d084a39cc5a3433f9ff21af4490430b8776140c7dd40eb80b6100c02d833301d601645aa851d037a290c7bb8b070dca0c2c4b48336861700747d8815521d63d7405a82f90d52133430d40eb8666147402d8e9d00aa0cfc02c8a4316aa2cd41a080f3168e0dcc0758342818f031c05740eb80aa290c0798b47016225ac28e8e9d099a18542b086c121fe2cfc20e892101d6145c1a3830b05f23a0473587ff11fa2c1a1a0c0550a3a3a745218b55166a03cc5a3837306820d0e05a8481046a136c583434192d6147474e86150d8244ac490839302c2420c2b3856b03eb07d4057433f80b6015400e805914860bcc0578bdb160d0cf602c8b54866f0a440a8433380b60f92197cbdb015d08c630081e482a33ddc0c0852b061a0b1469c8c43213e446c27086db0db221cc0a887f10da21b542c4833e802f005c1184275802e09d20fac01703e903e600b80f88543005c15040c1802e03020d7c017035d0cb600b85b88657005c22e41b9802e06e2161c01705850b9600b82e48633005c2414315802e184a188c0170719) (ReplayFast.packedGroup 6 0x2b42066c05b16a5012602d8b08803f0a34110864f003e0824132401f8532023c11081890c9e11640eb804901f2007c07a80cc811f116414686890cfa105c07a808e852b389c1c78e28851b1cc48664285886e10e2140c28508ad08d614282e28007121c0018eca845308a46ca829f1ab508a614e829b1acd063e02d818516a5062e1f38a870cc60d6a08ec3b3002d044e02d80591601043e7f9801681e741f417f878b071e3a2c38f40efa06a0f2439385a10451023e02d8731021e047201ec0d30c9a3e6414090a5051a1b242788de703ca08bc01e405580b610a420f8b3e809b016c02a4037811e005c7e782311d3e016c7e780cb011e013402c8037002e0aac1578230809b016c00b808f01960aac1b98fcf02320c8411886df01e2062c2a38f2105f60afc43d84bb0c5a0d1c3fd80890e460f047b78521096a132436481ff00ea128c07782f502c20134089408f8e4e0c1402d80590e4e03cc0449035079216840478017006e0c6402d82d5135a13ea079d0350792168439386df1e6a00b418c40d18e4a1b7c79a802d058d023e02c805b002e034401b818f030a0cdc0de80f3206a1c9c2a887b916021aa4044808f15fd063e11a8295031e197400b818f0c5a08c417d82aa831f063c375842481a3005c21380d08557016c1f44295863e3d4a068c05b030a0cdc81a86a901a23cdc58387530bb221fc36940d180b6192c3958b0105560342065c0ff01950a0e81a82830675078681a851d0e4e10b435640e1a06a1474393844b0d59032e16880e10cba032a00bc059002d056e3938404802f016c00b815b09c9005e00b805b158a0cbc230401780b60e1c1fc81e115fa005c78088631661078602d83f9052a2cdc7e2805b07f20a5459b83870a3a222c44681e120aa2cc2230c2f315f90a5602d83870a3a253c14a903518762bf42d0831909ca43f4562844b85060ad20f0c05b1d161e0436e852b030e0ce48c0871f165a02c41a381e0802f44ac3728161002d0fe602d815b14720e1c28e8727166e0cbc57e83f9099a05c21fcc05b166e221c598415b80b60fe457e8387129a253c14a8b3708962cc428a815b02a1112e02d8387129e0a5459b843b8a3a133432243f980b60e1c7bb8b370e4e016c36f90350d520bcc7ac844b15890e1e02d843b07f213941c385f515f9112e79a8b30870f016c1c38b3707f21394826843a870f016c21d894f0b261f5c562838705e110ee02d80591665073602d81cc8873055c121442f8e4e26c2021c03f0086092a1fcc05b07f1109602d832109621c8a05dc05b017610ec2d440d586fa035220dc05b030a0752207c05b00b245d208cc05b0231101e02d854c85ab075c0ed83ca832f0b540cb81c88403080413043f9830a2cca1f4c059030a2d121f0c9210e7106be393855280bf1b7c1aa86b90d7e06bc02f4025804a00b21ebc059030a2b321e5c343016d0a3637386e284ff178413f828c87931474356439d8256441c12542958dd614743938e630d5a168414a438380b2188a1a9c43d08760cca1a5c381035908962c385ef0b6a08943d4402f807e027401741b784ae09540db4231830a0cca0e5c6990d2a072c118431b8ae215ac1338354861712d4835430980b2103a176c09900b206145a98309066d0ba635b86bd03c90b9e4418ff31d950b96379850885871a4c07541b984ae06e215fc5d921b50ade0c384d4851b0914391415d8b2e10e4093401d8016007200bc18f0636057400b82e884e7003c34f83d6815702ac75342438172418a0f0c42506860fa2012c1dd002a009479641c987ba1fdc758415989323a1c8c0413f83ae076c05b4133863a0f341428ec507921bac0b982e90a0a0b0a03fcfb1056e00dc4d190eb114e018416389e905f209cc393816c80c300dc03f89e902da268c03082b7099a27ac28e864480c327ac03089e8806f00dc0e489ea806f00dc0f089eb07c204cc18f88a70e4e09ca099c9d3206a1b04173407f934627ac03f904d13cd01fe4f58f7703f2274a030cf7722aa323c3908d390266056403088730ee61b44790817b00fe0e0c09f416d93ce1f5c4e1816d10663c0c0bb8157056e053c57683ef09b900de15b873713ce0f8485a89a30d5e00da101c9d313ce0f842fa89a283df133429081708393078415b8f310ee634047e281c883c30f8428e84cd02e2072619784ea82db3c5c4f34165845e062207cc0f9079502ee23481d480db03fc20c403d84861904122871a8077290c88e80b4805f018c0144003805e000c24385ab091607ac362402f890e000c44184ff06a9000e0f5848b090e383c0014005845a0622001c005007a016c0178003090e02341088059011200ec563815700da2ec2017c4af09720ed42cf848b090e1b14017403b995a0a7c5fe402f89fe13bc38284af03ae122c17240059f02122c24381ef0d8a02ea001c4fd09de000c1a183f8800708e4002823f00b6072422f8463079e0e04243848d039a430c0018c2d18362fcc5c8858f005e0d4c3e4885302d9000e0e68c1b079e075c243848d008608540b28c2917e6162c01d83530fce3b240f0823f080e1e84616800500062f620f0c1971769072625c84af076208541d7419d833a0ae40a38297001506ce152828c833b0afc4fe800a81fb0dfc07e8414806700cc565400b80b601640058ac705322b340c28a190ca2)) (q (ReplayFast.packedGroup 6 0xe34069823f048a0b8c236854b02220182042c00100a2220c76685ab20161c7404d80d30122021426781d70e9a0cac154914c800f001c055c13500c102164418ecd073e158c02885ab2016133c042409b83ae133c38284f904ce0de42b1808583d605e2000c04501360004055808506d102ae000809b008a068c2908011005a000404d8e15008a0234040836b035a074c1ce827d0ad6070473581290dbe158405580eb052a0532055c00b033a36440d982288023000404d804501560dac0d683890ade068c05b84470102028414480108157000404d8045010b02340d1400181363854022838d0682034c0f391932016133c1d383a3003a00041f7847d0d82036c152808d037e02141058247015e03ec2b1832b0b9e43d4055854f059619640a140ab831a121c1c681cd035621dc13d86f3194202ac120414385c6371a07dc24501f60a7c0e18143042d03ee000822d01f6099407285c504ce0b0206dc1e72326007402283412016026c06d91508287070c2a782ca81b7023406d86f3099e11f400082c10286104c14741438002133c16086c1054e0fbc24386a300ca091c05580e481b71b045c781c4803b464c1d380450682402c0f3809b1c2a0d1c06d86f704f20b3470c8de11c3e35f414d801d0cea37ea06dc2cd099e01d404680611db6053c8a68297003a01640be84250b861dd204dce15008a16ac00188831d9a441c80583a302860a8c0f5821101a6026c297853101b632a204dc0d3099e026c2b181790dee21dc1658e1882f305e438e409b871a075c1228061047e026c06980eb04e2384c70c8df30de61bdc335871d1c2e409c208427180c2034c15c82cb04e203fc0e142a3811a3b320a1cecd011a0a8c76680450b56402c883888302860b0c1a686f110ee07321a6c559099e0b02161cecd0286220c10882a3099e01142d5900b1b661bc460a82c082870a8c76683a3008a16ac80591071106075c70a86ff0e0a1c7427c86df04ce0b0c20281430b8a1a4c1714143899e158c0a181eb009d0b0e0e6855d03d62b8a151cecd011a3b341d180450b56402c883888303ae385415182110d6e01845ce809b05861c0c1f080eb0e4e0b2c0e68dae85871b7c378861101d50a8e26781d70e0a1c7436f826703d6058c1088143137a17145ce82c283db1bcc15141a78ae21ae40f641a5834a069a0d4c7310699069e0d381a904550d3639385d901d50b2e02c8392857310c421e805908590756220843703a90a5600b840f086a0752140c3b3072106d629481b50959094673880168467114c00b422f81820d3210bc0991b6901a61178068841f0dfc63c41cb83ca08cc140415d852a340a093c26504c603c414f4069871a02da008c24b018e02dc050840b0256004401b815d036e004412580c7120e02dc050840b027e01a409341b79b82370c3338da082bb004401b824b018e04ac05b80a10816030c09f815d024e37046d08671032736fc10b8dae824f02dc12580a1018e102c0268011816e092c050813f059602dc125812700221a0c095821703961ae415c41278496031c0088e150cc2241c09580b70142102c081813f080e2474165820f002e05bc093849307a610cc6e18d470802365a008c24b018e04ac05b80a10816030c09f86930022057615d81b68023092c09584070d2619840638907016e028420581030022351c6df8da121e609446cb40118926092c0638127084200440c9404d806e01340ae432d8bca005a184c38106110936126832c85fb0bf409343b5876a005a222c137020e0182098c25304810466130865d053d020e098862f00c101a60b780bd025600fc13e82bb010601a40d88c2b023110162b082e685cb02dc22e82e487230e4400b437783d60b32101c6d71ec905b6042801680ff0ddc00b406180b201fc232816d00c21184070416d82da0164030416d80b2080c0b68f9708050fa6268801687270e4c1fc83e9088a1012201c0370805127e12b8240832701641c3403780b2127c075819301de0be428e8037206a016401dc2d1007643ac360801c85a30164168449f8462101c16840378ede00da1cbc48b072e088602c838e803f088400f4495891612340ab83491fed023e0ab8f50803f007c04780b687c31a4c12b818880b7016c1f042ed80b60bb21c1c05b07050f5e02d83d68613016c184415d80b6057215bc05b056d0c0602d83008077016c01d407f80b601fa030c05b00c105b602d816c8407016c101433780b60cda093c05b024d124e02d85968327016c0c9439380b60e4a19ec05b0679075602d81d4891b016c2d6409980b602621cdc05b0735100e02d840285fb016c17e41e980b607a2245c05b0ecd120e02d90308003016c000409180b6024223fc05b12ad11ee02d890a88ef016c4b5447380b62562234c05b12d1118e02d896c88c3016c453445980b6231a225c05b12c9071e02d81c68387016c0e142cd80b60b3221cc05b168110b602d8b38884b016c563441780b628ea202c05b167d0fe602d8b3c87d3016c4f143e780b62d0a1e0c05b15910e3e02d8b48870f016c51e435b80b62d1219dc05b169d0c8e02d8b4a863f016c497431980b624aa182c05b15fd0bee02d892c85eb016c56642e380b61ce216ac05b12e10b4602d8a42858f016c51f42bf80b628a2157c05b14890aae02d8a18853f016c191428d80b6) (q (ReplayFast.packedGroup 6 0x1984194870f175218b40f4837100d9077e082817b0ee603bc0248125013217320b5c0c5020a40220a5c0c707f504160a58105024a06b40b5410581de012408280891f6204840a8416b80ea052c0b58127020a02240ab80c5022e07ec07880c3017a05bc706814283af0fa40eb416b837a077a0a5c105011201d407780490a5601f41f484811e620c4c3b98753068e207443f83710daa17441da410580ea045c0828127023a06f4063887703f602ac1a1812501ae07b47b6863506790476266851900ea01f400781531d9e04740a6834320720ba2082c4cd0a3204143068adf1d9d04160778049099a1464082816b022606e40a5416b820a0d1c06280ef0092133428c81f7010a052e2b081ad0c8a0492082c347079e133428c811700fa052c0b5810502263a444238802820b133428c848700ea14bc119807f0ac2005c09d814d01fe099c08280db8146126a062c03b0e62036c2668519018a00ec43b807100fa0a640938517003e044c05c8fc3068e121476740db80760a6409380c501121cc414283e900e226c2062c03b003e044c14c81270366031404481570e62036c1f489b0818b00ec0d980c483c31c9c19f827481a3091406841af8a3a06ba0bcc37102f103be08b81e101dd014e87f8161110220ec0b5805281df045c077812505f241f4035c78d10563c0c03540af8a3a1c9c32e80ae83ef0dcc21481f681d303a4076824683f706b4078808283eb06b407880c30105077e063806083b301fc61a41d7810a153a0a1c2bb0052050c53041d38156018407881c681d7005c5e481788077016401d84770462078407541cd80fe1052081c1031985071608183988387040c23c4101820604020dfc103039904ee08181c280c304ec0304137826e018209cc13900c102360468060818f031c03041bd88ce01820dcc45b00c104b60968060836711c4030412f825e0182095c12b00c1021e043806081eb03d403040f181e201820d6c1bd00c102060408060823f047c03040ed81da0182073c0e700c102f605e80608187030c030412982520182074c0e900c106ae0ed81b8834710dc121410d8a5a04320cfc3430a85001e0c28006833b0e041b3419587020db20c6c38106d1005e1db801682fb0ebc00b41798762005a0b5c35f002d059622a801682a70d6400b408d811a005a045c08b002d05362ef801682970d7400b4149899e005a0a1c37b002d04d61bc8016824f0164182412580b20afa024c0590091048602c83188237016423f411780b20bea088c05905a903ee02c831e81b7107c1c540d9827e07d2068c1d9049900ee201805908ee03ac06880ef05f200ea068c2d101a20ccc7888409016a001c24140d19e2e0cca057c2b5187502a60b982ea800f02a4290800705a218ec21f4007859e01640038f9708d2118c00640078a6e016407582d9000e002a054c0591e2e20cc78180a9015e411c15540af8a6e02a433080af00b2116437585930baa0c42057c2e3171d02a629b8f17106620ac33080a905c605ac36840a99e2e20bc3e3902d01ae0c741e6817304ee4214130400d8a6e3c5c4198f03105620bc3e3902d0a22240c203815300c20364006409f8e3e0d1c0c3918101620f5204dce8b0e3e0d1c3c0852b0a2a12040c386dd2302207c0588258812b016414682f30091024617983d6810b005c236806080e311ac00b406b8b821b4481d8176809b013479b8016807703ac01d903480a301641798343088e0bd2026c05902ee3cc4823814f06460fbc17a40378a460d0c82f400f88be005a003c00703363c5c7af8833023620ac2908f41087d001e0cd82b705da0a2a001c37711063b3426780510b56402c00181d7001e17441a783a1000e1adc36085e50bbe08240f981e5078a09d4048803704720134265806b0a0a181c38a85be80d7075c0288ecd001e001c2f282090bbe220c35b81f30b5607943608275006e08e480585d1069e013400180910bfa098c4418ecd099e0e8400180910e2e132a026c003012216ac1e280a30472075c0f286a900a20aec026917705f2052c0fd817f0a0a1b3c30388730c5a1c647598d01033e1c3c246404d80060244051805103ae0aec26488831d9a133c03885fd04d209940358121080a01346d7407180a2075c15d8149032900de44180071d9a003c2d581d70bbe1adc0f281f302c9001e007834f00a216ac8058ecd1106075c0ef80010e3a07ac2f285df041209d413380910e0a0e3411f823b03e6001c01b82450d4601c481386e880e302a4042807101d5021667a8de91bde385c04a8d3480e3141409280a9024e09c201bc0511d9a17942d5888303ae177c13a80912016133c00181790751003e2d5888303ae003c13a80011e99003e0eb85ab110601448058ecd099e000404286b70dee1bc410f800f076e12fc0388b9d01361a4c01b82c0813712fc26782c1092200da038c189049e001a007c001010a087c44181d70b5601448058ecd00060e7c007809b0dee172434382e9012218042fe85630312027c0a480710051026e37886f7015e133c06880eb077211bc0e68c150135034629980d10e4e00dc04d400f8de21bdc26784c1001e03443938715013600dc057cc4b022e199c3388e1c813701840e682c10221003e10f85cb001d02160eb85ab00a2402c7668001010a0c2c04d870504ce172c10f409b83ae) (ReplayFast.packedGroup 6 0x74290803b1e2e20cc5768149108d007600c8f1710663c0c2e0400780323c5c4198f03105e3acc288818501a604fc00e82f920fa00bc00385c0805f003444f848d0e4a00f2013c2f30019007600c8f17105e3acc288818500b23d4c069801d001a0bb483e889f055d0076372836102e60f1c8bb401980b20064249802f1f9e00ec00e832f001a061c225803f02ee3d743ba87530d521e0443f80370daa3c8420d85d1011a145c179819907ae02c40f580e5004e01a410e834101a100fe02c8019092600bc36f80cb06423f3c00e844b029e055c0aa832307ae148402f803f1eda3b6c2548c470292000429281d2807f016435486c11eb20c8a017c0590032124c197800d0122063c0f5802f05da3f1444687cb0aae44f4164402f805e016400c8493065e003404881eb00d2063c36e852b003a03c40c3844b011a02040438129025e0694072824b0756088c11681ab068600ec176841b01663f141ad888b08321f4419c84c506fa0b7419182e904ee0caa017c0590032124c197800d0122063c7e2888b111a1e0478191050032124c02c801d01e205bc0f5832f001a061c22580ad010602c406180c7017a46040a28143057600a4191850703fe083c6268f350d1e149200ec0590032124c197800d037e00740c78fc5111a3c0c026401d88960b847e780cb00760d6c218802b03860d0c08440198142060402c844b003a02c400c817300820bd40aa802f05f20c7419a8205019900be01f83a5032204f40178c9a808307ac02c801902e60074050844b0796241c008804105f208d410082f08033007400c803b014201d40cd81c700b2003417982f500920be417f8041064600040a983eb018e110c015404980b2003417982f5003a02c400c844b00920d0c02f808b05c6194a024c059001a0bcc17a80490141007600c819b038e028402c801d001a0bcc02882f5009300441838041814201d402c907d05fe1e341918f030d823dcc03b401d804e01640b9841304820bd41088db306861bcc37b801d1b62059c020831d00b5006600c80d3004f01640c4824b02e607ac00682f305e9006605080750302016405880190646460475d81748033034c0cd81c7003200ac05080b100ea0164013808d018e047c1fc83090a2e193c67284191c2a12cc03240278336071c00c802b014200fc0248063013a040c080864f02090066050803f016201d40c08059083a04ac013835b089e059424d8019020502860cd80590896028405182f906020c1c00681730b2608d417840a3814207ac83e878d10563c0c3e58be902ed028602c82f505e60034875805905ea028406b86348143016417c83cd0dca05cc17a819b038e020c3a291770d560ddc114408b80b21d2c191406583021484251814f21a1012602c841d0092075405d83f903b20d4a024c19b038e0cc420e8107007e060402c83cf00920d6c218842b01be422401d832d1a823524228838504de0c8c6a587b702a6161c3f583511a89012602483c301fa040a025c28d0c660f02023c0f5026d00ae6e38da100ca00ac05b808b017e0904050804b1b76308461283430dee1be43798dc50146126c0238d63188e086a05fc0651b26012c6dd87ad039d022e0328d93009636ec0e787951d72028401d8c1f184609ac6d7808b0ba208346cb81fd0ee1022e050803b009636fc04585d901190286032802b0069012e032802b009602dc1f88240809700ac03280b7017e385467880a10b3a00ac0328d93048200c402584ed0f360d5c24787d91dbe05346e386f705ee371407785950d6a077434d81f2817f00ac0328d931b7e163405b824109da168c1f8804b06ae02840f1879b1dbe00044288dc70292123c0328d931b7e16341c686f700da371409a86b50d360792050c0651b260a7414d8dc504f2358a045cdbf19e20a046dd4065811608fc032408b9b4200ac6cc8dc10116081c10a8d971b7e02fc112408b805636642f7808b015a33c412f825d1b6a365c16982270f5e1e946d781d1042636fa045c065047e022c1098dae80cb042c1088dae805700ac05084450216095c03240a18056364c6948da1088a042c098849f1b6a02846e183270f2e1ed41378daf0cd63baa050c4f70325019611d8215011500ae6d0823d1b8208e46c980a100561fb43cb87b500ca095c06280fa814308f411c806503b601a40b9825704a60ac4062808b1b6a00ec13f809880cb02840ed8c21184a02b4089803f052208e46c9829d05260a6c6e28dab1ac636bc0a38631005205a424e80648227351c0568239047a364c6e091690f2a3ae40898d971882064a089c20b1b5d042e16d806081f705cc07d826e817f19cc05f4105818a022c196803a81f7003405b8d931b820c9c17785911b6a45a43cf88550c1617ac12a8dc281df366416b8daa818b06dc2248da70ce6373a056c10b0271022e05686930075019e0338d3680db05f4000801680930f0c0e6400d80920cdc0c2812501f60484006404982d603140778105009201b420e8085001e08cc09381131fce05ec1de86330ee61dd43bc89b910021db426c80b91a6619c41ef406d82d60fa406280ef020a012408b91791fce3b540bd85d10d521dcc78181df1a021f7c0d6806d05f207a4089843109563fd400480d70dae05b4045822b06aa131c000817c83d301fc07f817d002e01142b2406d9a02)))) (q (q (ReplayFast.packedGroup 6 0x133428c8f8b048e0d5c306402f83d60024003803d006a133428c8f8b008602f4061802f06ae0acc10c4043800e07ac00480cf048208b40178161225500d630481eb00020dcc004800700b200d40678413001a0eac044803b00aa1764070819700b500d630481eb00020dcc0048005016208f401a800d026601641ff8089007617640e4849511f6105a01ac60900b200d4044803b090217640e480418a16105a01ec1eb001200040038015000a0f1c125813f025a02f4061802f031a003400383c90112026414f815d0073001c02c81a90e62016c02a82de805f00bc1ab860d0566425c123402f8a3213343618123189a0a22004c00702b6031c00484130019002600380c7037a00240cf912a8013031c003803d005e00e40de8009032a0114055403d8ace15ac1ba80d88073001c0de814a801300140038001037a035c004402f818e001c0de8001000a02340178019001a02ac06b80cf007200260048347029500e6074803c8063316c04f4009800e0a6401d805900120abc279863301361b741814009814e40dc3d58008805f001c0de8007003b0fa4217400980b21c7c19d4001800e001402c801d001200bc0dc803108b203d40208001017a146426690ff0d8244ac490828902be000c07e80f900d2004c32d823d007207fc08c400181ea06e405586c100022482020c1b90a32031c1a190028063001c0dc8519099a1b04895892102be0584018811101ea03e432a865b007217a400640398d821b94011817303820c4400881cb00ae08d412d8072806310ec003402f803a0082014c2990859002600e800500b200241c383e711f60882004c007003e06e400e8015001201d40438129011a00a428d83c320060fd41ba8194805300ec002818d082600a40188099005d00c6003805909e6105c0ab8349174206a4716402f85fe02d2014c059086a105c06e82fd01e50026003801f007603d40dc801d000a016405580c7018600c4014802f001100c61f4807f01d500a600381b901ea02ac063801f00760074002805900f201ec014802f886a105c06e8439061a03ca014c1eb01ea001c0dc800505220164014826d1bae354c01887950ec6038c04b8ded02e6026414f8dfc80531edc3d98ec10ec60dbc6a780e3012e37540b98099053e378a012c1330019007600387270dbe3cd411b4015800e016400a81b9003a11cc14180218236001402c838705220544110401d800e00540428373003a06cc01d85d9083a125c04486c1225624840a78347072a1ff43a98176803b001c00a8085036600ec2ec81bd037201642168373003a02d4240800500b2105c2968770803b001402c8417000e13340208f25001a029c21c4015802a001c2b080590a3a06bc00e910d03ae00ec05a81a90042011c09b806101ae01d41cb8183085a055c5d04021800e14742a784b3221a075c0d48561003a02d401d81af002a068400280590162125404786a9004201d408f8183004a39ac38280130dae10541c3842d07360432012c0b1000a01643048f2110ea1e0440083dd082e06048c04021802a001c28e81d7221a06a42b0801d016a0684002854f011e1aa406180bd095e14bc09c80f501da00841c686f3047e3284012813d014a16cc15e4021800e158405a803b03d6001c28e910d035215840d0808f0d523c4c2a784af0a5e0b9412b80c4802b001c2b083430296031c173824a800b005401780050072001c01080c3035a03c409f816f005204e2010c007002a06b400280208073001c0d680e7017a04da002c02f002a00e405e80048073001c00a81b3007600bc0d681bd010a06e409f803905c203c40a0800d00b20514021842d08721b7405940438a0e13d400a8007005e06cc07885171eda013405a40398186010c0fd402f800e005401781b3037a012401c81a1016a1474026c007035a06cc01d80850bb2013425b85450362141c7ba808e809b001c0d68141001a06cc01d80850bb206e40de80591e4a016c0268497071d01360c380590a56024c36e83450099016e02c8557087100e626685191f163a2404281bd06ae00e40fa4049802a03c2017c015000e06b428e80d3035e153c25984b701e205bc0d880f70a0a04e409b8415018615d4014c081005100860788136802b00bc003802107d2016c032801501ba122c28c832f02e2003200ac05b000e00540a7912b0111005600a802100ca10f40038049068e3a2402d8088809302e4821888b0a2e001c02c832f001a061c7b58785100a3a441ed80490099019602d80070dea022202dc007091e08dc017805b0916018e19788870019017e27384e90b821dcc3ba87531a02200443f870b062e0f7a02dc0b9000e016c213800d030e456c0ac405b8172005421e85150902001c01083e9005e0164197800d030e46040ac877f0f0a1aa428e8d01100a2194028804d01fe08cc03f806d083210542e8862d0cee004a028c3bd0a72080c1ef404d9f8a0e3a024c3bb01fe0942020c6e50d8244ac0e0892102c20d5a01fc153124100f60a9860c805f0cbc0038021005e0224007800d030e14541a18157006e438c0094037800e146c1f9828707ed00be0a98e88804340fc00ac03b000e0a6400a802f13ca0c542ee8020805f1cc400340218a3a034c0d389e50c21005601080150936033a00ec7310366443200cc343018e0f92003c0070032) (ReplayFast.packedGroup 5 0x1ddc0bb4015885e04b479240098012005437280268013002401d843d0172001c00082cd00cd00260048006802b001c0058519099a121c29790ff01b50046003800b0a321334000804f02c60d2c306400b801600ec0d08001000e01640088033084a005421e81570346007c1e0801d002e0a34031813a803f02e42408001000e147402c91a705560cbc00681871fda3dac354877f0f0a2014028401d800200b40578006802b002c01d8059000200cc212847b000e14740b38157002a0074393828d003e075c0d6802182a20aaa00fc5d9086a0d246c38d830b3a067200ec03b13620eb41f485d9086a361c6f385bd20090056000800700b202140dc818b078100460058fb10169002e00080070016002617981f90019001683b822e80030004002813b001200441428437005601f400e8015207e00ea00ac00700b2007c00a83e6803b0f3c0008005000e01641fe8769038a0b1c00ac1150aa1004600383e90012004420e8071002a0074000803b10d6145c1e78005027614bc02c851d1e4a0abc049800d0dca12241638413090e014c06d401d8012000401d886b0172145c002813b000e0164274851d1e4a0abc7fa840d00bd00460038001000a04ec1f48010802f007c119803b087a00aa00ac00707d20004002813b002208cc0038001000a04ec7928020802345e400340098002001409d800700b200241f4810f002210b4119917880230004002813b00120164003810f082e0604035908880130004002800700b240fc01d82990012205c20b4009800e016400f8028800301640048001000e001420b8015005e14641f486450bd200942454001800e0054042802f10ee00d428b8007002a021401783e90012000400e80390c661b048958921029e0d1c0088003007a02c400b86090495005e21183bd07b221c4400837110c20efc00b403d88460ef428b904307b6222c4038ff50f0e413a01cc00108460ef428b802f000e00540428009000a123408881810d8244ac490814f01d20d1c00880ab01623d5c0cc40358e6200ea017c007002a02141f489b10e6200ec000803508460074044802f000a016401c82af0c66120400383e9062606d41a381788073001c0448157002a02141f489b10e6200ec000803508460ef400e8009034200140c081eb007205cc20983e30162201c3c391808073026488d4035803a0224004800500b2105c47d8438803b001c00a8085003900be046801583d600240038015005e04a40978081010e033c1258241082608b401a81e70072003400083730012001402c808909020b1402040398826033c00680090002001c002808901c2026414f8038806b)) (q (ReplayFast.packedGroup 4 0x4430683eb07c90046003800300121bc40ad80010016003c1a183e500220324813400f8006001c226800f037a000414c803b001a025402e838280170024003800305320004016815b068600ec0058fe30c1a052c1f6814f0022003404a838308ea223408e90c680230ab4054400b8016001c000802d00060a6401d81530bb20d9400483470d6e1aa4243805900320cbc0b9830f08863ce43c685e30d9a0be41b9907d070d002e0038001005a000c0a98299007617641b2834700121aa40ad8059001a02541798c1103ee0aac1e083c301fe0a8420a40098002001c001829902b600b401d851b00b20c6c0118921007e0d8c192800d012a0d1c0fb80d505e60f02001c0590006000421280270006016419784170012000424581bb0849000e0008059000611ec004828d00160034197802080170004001800900b20a3400381ef001500260058001005a004400340038012000a008c72703c20f2432c82b480070bcc00686e5000e002c28c84cd000200b40b982411076000c30681f102c6051c22b40098012145c003800b0a321334000802d21fe0bcc00686e5038200540eb801106ae006c30681730e8a115a00ac0070016133400a82f3001a02c40d68155002e123400e8783111a06640bf84e91a5e0e9200ec0070016146482a40178302) (q (ReplayFast.packedGroup 3 0xa6401d800100b20254179852b0dba00cc24085150016222c007881310420eec009844d00961c2a009c05900020024019815700060d0c002800d030e00da007c05900020024002800d000e000c17980330686146c24c871f0d520d1c009800f07e5002e02c800100120014006800305e600cc3c08e8b00610016004800700060a6405a85150002008c3768c030d5200ec0ad86e50686002c016852f02e602a42808505032209cc12480050182197c0ff826500de0fa42ec808e8023001c0ad80028017000c004817300463ab41e54009800e1334001815b001226d41e8800e80130024003800302b60d0c378800b001e) (ReplayFast.packedGroup 0 0x88005001a061c00480070006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32811 : (runProg 6 (evenMask 217) (s32811,get4 s32811 0) p32811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [24, 51] [40] 0 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6609 := (m.poolC false [30, 51] [40] 0 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6687 := (m.poolC false [51, 63] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h27 h30 h60 h64 h76 h78 h84 h87 h88 h91 h124 h126
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u28 := (R u60 (R u27 (R u12 Z1423 12) 27) 60)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u12 Z2252 12) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have u62 := (R u126 Z3158 126)
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s32811 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u84 Z969 84) 87),Z4897,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨Z2006,Z6208,Z2006,Z2006⟩,⟨(R u113 Z2720 113),(R Z7674 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u84 Z173 84),Z3866,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1279,(R Z5464 u22 22),Z1279,Z1279⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6442,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2869⟩,⟨⟨Z348,(R Z4355 u22 22),Z348,Z348⟩,⟨(R u27 Z1578 27),Z5710,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2324 109),Z6857,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u126 (R Z3207 u94 94) 126)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z4628,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1837,Z5853,Z1837,Z1837⟩,⟨(R u113 Z2520 113),(R Z7271 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5241,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z2051,(R Z6270 u16 16),Z2051,Z2051⟩,⟨Z2776,(R Z7763 u28 28),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z226 65),Z4005,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R Z5484 u22 22),Z1327,Z1327⟩,⟨Z2202,Z6508,Z2202,Z2202⟩,(R u113 Z2928 113)⟩,⟨⟨Z381,Z4455,Z381,Z381⟩,⟨(R u87 Z1618 87),Z5738,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z6916 u64 64),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3262⟩,⟨⟨(R (R Z749 u11 11) u16 16),Z4773,(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨Z1866,Z6006,Z1866,Z1866⟩,⟨(R u113 Z2553 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5272,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z2067,(R Z6312 u28 28),Z2067,Z2067⟩,Z2815⟩,⟨⟨Z283,Z4202,Z283,Z283⟩,⟨(R u27 Z1371 27),Z5604,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2236 107),Z6660,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z2991 126)⟩,⟨⟨(R Z429 u11 11),Z4534,(R Z429 u11 11),(R Z429 u11 11)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5767,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2476,(R (R Z7056 u16 16) u88 88),Z2476,Z2476⟩,Z3320⟩,⟨⟨Z823,Z4827,Z823,Z823⟩,⟨(R u45 Z1905 45),(R Z6056 u88 88),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2604 113),(R Z7384 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3557⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5433 u22 22),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2087,(R Z6402 u88 88),Z2087,Z2087⟩,Z2840⟩,⟨⟨(R Z321 u23 23),Z4251,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1504,Z5626,Z1504,Z1504⟩,⟨(R u45 Z2307 45),(R Z6732 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨Z505,Z4567,Z505,Z505⟩,⟨Z1773,Z5798,Z1773,Z1773⟩,⟨(R u49 Z2499 49),(R Z7181 u16 16),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3378⟩,⟨⟨(R (R Z904 u20 20) u22 22),Z4859,(R (R Z904 u20 20) u22 22),(R (R Z904 u20 20) u22 22)⟩,⟨Z1968,Z6120,Z1968,Z1968⟩,⟨(R u84 Z2667 84),(R (R Z7452 u28 28) u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3680,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1019 84),(R Z5213 u22 22),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2021,(R Z6240 u16 16),Z2021,Z2021⟩,⟨Z2734,(R Z7682 u88 88),Z2734,Z2734⟩⟩,⟨⟨Z180,Z3881,Z180,Z180⟩,⟨(R Z1302 u91 91),(R Z5468 u22 22),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z6456 u28 28) u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2877⟩,⟨⟨Z357,Z4428,Z357,Z357⟩,⟨(R u27 Z1585 27),Z5716,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 Z2328 109),Z6870,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3211⟩,⟨⟨(R u45 Z634 45),Z4652,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1844,Z5903,Z1844,Z1844⟩,⟨(R u49 Z2524 49),Z7280,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1065 u22 22) u23 23),Z5258,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z2055,(R Z6274 u16 16),Z2055,Z2055⟩,⟨(R u126 Z2780 126),(R Z7807 u64 64),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4012,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,(R Z5494 u22 22),Z1341,Z1341⟩,⟨Z2206,(R Z6548 u28 28),Z2206,Z2206⟩,Z2946⟩,⟨⟨Z390,Z4468,Z390,Z390⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5746,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6926 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u126 Z3294 126)⟩,⟨⟨Z753,Z4780,Z753,Z753⟩,⟨Z1877,Z6016,Z1877,Z1877⟩,⟨(R u113 Z2557 113),(R (R (R Z7342 u16 16) u64 64) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1146 u94 94),Z5284,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z2075,Z6336,Z2075,Z2075⟩,(R u87 Z2820 87)⟩,⟨⟨Z292,Z4216,Z292,Z292⟩,⟨(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59),Z5610,(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1385 u11 11) 27) u28 28) u59 59)⟩,⟨(R u107 Z2240 107),Z6684,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z443 65),Z4540,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1742,Z5773,Z1742,Z1742⟩,⟨Z2480,(R Z7063 u16 16),Z2480,Z2480⟩,Z3324⟩,⟨⟨(R Z827 u78 78),Z4831,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1930 109),Z6076,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2614 113),(R Z7388 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5437 u22 22),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2091,(R Z6412 u28 28),Z2091,Z2091⟩,Z2846⟩,⟨⟨(R u87 Z329 87),(R Z4329 u22 22),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R Z1516 u94 94),Z5632,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2311 45),Z6758,(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z509 u76 76),Z4573,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1779,Z5817,Z1779,Z1779⟩,⟨(R u113 Z2507 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3392⟩,⟨⟨(R Z908 u22 22),Z4864,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1981,Z6148,Z1981,Z1981⟩,⟨Z2681,(R Z7525 u28 28),Z2681,Z2681⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3694,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1029 84),(R Z5217 u22 22),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z2038,(R (R Z6248 u16 16) u88 88),Z2038,Z2038⟩,⟨(R (R Z2760 u22 22) u62 62),(R Z7745 u28 28),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨Z194,Z3885,Z194,Z194⟩,⟨Z1307,(R Z5474 u22 22),Z1307,Z1307⟩,⟨Z2174,(R Z6469 u88 88),Z2174,Z2174⟩,(R Z2888 u88 88)⟩,⟨⟨Z365,Z4444,Z365,Z365⟩,⟨Z1601,Z5724,Z1601,Z1601⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6885 u16 16),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R Z3237 u59 59)⟩,⟨⟨(R u109 Z663 109),Z4676,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1853,(R Z5966 u16 16),Z1853,Z1853⟩,⟨(R u49 Z2529 49),(R Z7296 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z5262,Z1076,Z1076⟩,⟨Z2059,(R Z6284 u16 16),Z2059,Z2059⟩,⟨Z2793,(R Z7831 u64 64),Z2793,Z2793⟩⟩,⟨⟨Z247,Z4028,Z247,Z247⟩,⟨Z1348,(R Z5502 u22 22),Z1348,Z1348⟩,⟨(R u107 Z2227 107),Z6604,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u60 Z2961 60)⟩,⟨⟨(R Z400 u88 88),Z4516,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1670,Z5755,Z1670,Z1670⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6976 u88 88),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u126 Z3304 126)⟩,⟨⟨Z772,(R Z4803 u22 22),Z772,Z772⟩,⟨Z1885,Z6034,Z1885,Z1885⟩,⟨(R u49 Z2576 49),(R (R Z7360 u16 16) u28 28),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1187 87),Z5292,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2079,Z6352,Z2079,Z2079⟩,Z2827⟩,⟨⟨(R Z297 u78 78),Z4230,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u30 Z1467 30),Z5616,(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u107 Z2273 107),Z6696,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4556,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1752,Z5779,Z1752,Z1752⟩,⟨Z2484,(R (R Z7108 u28 28) u88 88),Z2484,Z2484⟩,Z3337⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4837,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1950,Z6092,Z1950,Z1950⟩,⟨Z2628,(R (R Z7394 u16 16) u64 64),Z2628,Z2628⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3854,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1224 u20 20) u22 22) u23 23),(R Z5454 u22 22),(R (R (R Z1224 u20 20) u22 22) u23 23),(R (R (R Z1224 u20 20) u22 22) u23 23)⟩,⟨Z2095,Z6424,Z2095,Z2095⟩,Z2853⟩,⟨⟨(R u87 Z334 87),(R Z4334 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u30 (R u14 Z1522 14) 30),Z5638,(R u30 (R u14 Z1522 14) 30),(R u30 (R u14 Z1522 14) 30)⟩,⟨(R u109 Z2315 109),(R Z6773 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u126 Z3185 126)⟩,⟨⟨(R u107 Z556 107),Z4586,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1784,Z5824,Z1784,Z1784⟩,⟨(R u113 Z2512 113),(R Z7201 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3403⟩,⟨⟨(R u84 Z923 84),Z4879,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1988,(R Z6168 u64 64),Z1988,Z1988⟩,⟨(R u49 Z2694 49),(R (R Z7596 u28 28) u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3712,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1036 84) u88 88),Z5237,(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z2047,(R Z6264 u16 16),Z2047,Z2047⟩,⟨(R u126 Z2771 126),(R (R Z7758 u28 28) u64 64),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u1 Z211 1),Z3984,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1317,(R Z5480 u22 22),Z1317,Z1317⟩,⟨(R Z2178 u44 44),(R Z6484 u88 88),(R Z2178 u44 44),(R Z2178 u44 44)⟩,(R Z2892 u88 88)⟩,⟨⟨(R Z375 u16 16),Z4448,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1608,Z5731,Z1608,Z1608⟩,⟨(R u109 Z2356 109),(R Z6900 u64 64),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3246⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z4708,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R Z1861 u44 44),Z5980,(R Z1861 u44 44),(R Z1861 u44 44)⟩,⟨(R u113 Z2549 113),(R Z7326 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,Z5268,Z1127,Z1127⟩,⟨Z2063,Z6298,Z2063,Z2063⟩,⟨(R Z2809 u23 23),Z7837,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u14 Z262 14),(R Z4193 u22 22),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1355 u94 94),Z5600,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2232 107),Z6620,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u126 Z2979 126)⟩,⟨⟨(R Z404 u88 88),Z4524,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1677 u88 88) u94 94),Z5761,(R (R Z1677 u88 88) u94 94),(R (R Z1677 u88 88) u94 94)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7016,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R Z3315 u124 124)⟩,⟨⟨Z776,(R Z4807 u22 22),Z776,Z776⟩,⟨Z1889,Z6044,Z1889,Z1889⟩,⟨(R u49 Z2588 49),(R (R Z7376 u16 16) u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3820,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1191 87),Z5302,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2083,Z6384,Z2083,Z2083⟩,(R u87 Z2831 87)⟩,⟨⟨Z302,Z4238,Z302,Z302⟩,⟨(R u30 Z1474 30),Z5620,(R u30 Z1474 30),(R u30 Z1474 30)⟩,⟨(R u45 Z2300 45),(R Z6715 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R u12 Z474 12),Z4562,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1768,Z5792,Z1768,Z1768⟩,⟨(R u49 Z2491 49),(R Z7166 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3353⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4853,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1964,(R Z6106 u16 16),Z1964,Z1964⟩,⟨(R u60 Z2645 60),(R Z7434 u28 28),(R u60 Z2645 60),(R u60 Z2645 60)⟩,Z3602⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3861,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u27 Z1255 27),(R Z5458 u22 22),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2099,Z6432,Z2099,Z2099⟩,(R Z2864 u64 64)⟩,⟨⟨(R u87 Z342 87),(R Z4348 u22 22),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1572,Z5646,Z1572,Z1572⟩,⟨(R u109 Z2320 109),Z6812,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u126 Z3198 126)⟩,⟨⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),Z4600,(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,⟨(R u107 Z1818 107),Z5838,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2516 113),(R Z7247 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3436⟩,⟨⟨Z934,Z4889,Z934,Z934⟩,⟨Z1994,Z6184,Z1994,Z1994⟩,⟨(R u113 Z2713 113),(R (R Z7649 u28 28) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z981 87),(R Z5209 u22 22),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2017,Z6216,Z2017,Z2017⟩,⟨(R u113 Z2725 113),(R Z7675 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z174,Z3868,Z174,Z174⟩,⟨Z1286,(R Z5465 u22 22),Z1286,Z1286⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6444,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2871⟩,⟨⟨Z353,(R Z4366 u22 22),Z353,Z353⟩,⟨(R u27 Z1579 27),Z5711,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2325 109),(R Z6862 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u126 (R Z3208 u94 94) 126)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z4632,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1838,Z5856,Z1838,Z1838⟩,⟨(R u113 Z2521 113),Z7272,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1042,Z5242,Z1042,Z1042⟩,⟨Z2052,(R Z6271 u16 16),Z2052,Z2052⟩,⟨(R u126 Z2777 126),(R (R Z7767 u28 28) u64 64),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z227 65),Z4007,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1335,(R Z5487 u22 22),Z1335,Z1335⟩,⟨Z2203,Z6513,Z2203,Z2203⟩,(R u113 Z2934 113)⟩,⟨⟨Z383,Z4465,Z383,Z383⟩,⟨(R Z1621 u91 91),Z5739,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z6920 u16 16) u88 88),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3263⟩,⟨⟨(R Z750 u11 11),Z4774,(R Z750 u11 11),(R Z750 u11 11)⟩,⟨Z1867,Z6007,Z1867,Z1867⟩,⟨(R u113 Z2554 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z5273,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2068,Z6320,Z2068,Z2068⟩,(R u87 Z2817 87)⟩,⟨⟨Z285,Z4204,Z285,Z285⟩,⟨(R (R (R u27 Z1382 27) u28 28) u59 59),Z5607,(R (R (R u27 Z1382 27) u28 28) u59 59),(R (R (R u27 Z1382 27) u28 28) u59 59)⟩,⟨(R u107 Z2237 107),Z6664,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2992⟩,⟨⟨(R u65 Z434 65),Z4536,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5768,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2477,(R Z7060 u16 16),Z2477,Z2477⟩,Z3321⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4828,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u109 Z1918 109),Z6070,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2605 113),(R Z7385 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3828,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5434 u22 22),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2088,(R Z6404 u88 88),Z2088,Z2088⟩,Z2841⟩,⟨⟨(R Z323 u23 23),Z4252,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1513 u94 94),Z5627,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2308 45),(R Z6736 u88 88),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4568,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1774,Z5802,Z1774,Z1774⟩,⟨(R u49 Z2500 49),(R Z7182 u16 16),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3382⟩,⟨⟨(R (R Z905 u20 20) u22 22),Z4860,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1969,(R Z6124 u88 88),Z1969,Z1969⟩,⟨(R u84 Z2670 84),Z7462,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3683,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z1023 84),(R Z5214 u22 22),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z2022,(R Z6242 u16 16),Z2022,Z2022⟩,⟨(R (R Z2756 u22 22) u62 62),(R Z7695 u28 28),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨(R u84 Z183 84),Z3882,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1304 u91 91),(R Z5469 u22 22),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6464 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2878⟩,⟨⟨Z359,Z4429,Z359,Z359⟩,⟨Z1588,Z5719,Z1588,Z1588⟩,⟨Z2329,Z6871,Z2329,Z2329⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R u109 Z657 109),Z4656,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1847,Z5956,Z1847,Z1847⟩,⟨(R u49 Z2525 49),(R Z7282 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3462⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨(R u87 Z1070 87),Z5259,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2056,(R Z6276 u16 16),Z2056,Z2056⟩,⟨Z2783,(R Z7816 u64 64),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z237 65),Z4016,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1342,(R Z5495 u22 22),Z1342,Z1342⟩,⟨(R u43 Z2216 43),(R Z6560 u28 28),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u60 Z2949 60)⟩,⟨⟨Z392,Z4513,Z392,Z392⟩,⟨Z1657,Z5749,Z1657,Z1657⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6931 u16 16) u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3298⟩,⟨⟨Z755,Z4783,Z755,Z755⟩,⟨Z1879,Z6020,Z1879,Z1879⟩,⟨(R u113 Z2558 113),(R Z7347 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5286,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z2076,Z6340,Z2076,Z2076⟩,Z2821⟩,⟨⟨(R Z294 u78 78),Z4220,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u84 Z1450 84),Z5611,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2241 107),(R Z6685 u64 64),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u65 Z446 65),Z4552,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1743,Z5774,Z1743,Z1743⟩,⟨Z2481,(R Z7064 u16 16),Z2481,Z2481⟩,Z3325⟩,⟨⟨(R Z828 u76 76),Z4832,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u109 Z1931 109),Z6080,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2616 113),(R Z7389 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3843,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1221,(R Z5438 u22 22),Z1221,Z1221⟩,⟨Z2092,Z6418,Z2092,Z2092⟩,Z2847⟩,⟨⟨Z331,(R Z4330 u22 22),Z331,Z331⟩,⟨(R Z1517 u94 94),Z5633,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2312 45),(R Z6763 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3147 109)⟩,⟨⟨(R Z510 u78 78),Z4574,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1780,Z5818,Z1780,Z1780⟩,⟨(R u113 Z2508 113),Z7191,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3394⟩,⟨⟨(R u84 Z920 84),Z4867,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1982,Z6152,Z1982,Z1982⟩,⟨(R u49 Z2682 49),(R (R Z7530 u28 28) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3707,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1030 84),(R Z5218 u22 22),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z2043,(R Z6249 u16 16),Z2043,Z2043⟩,⟨(R u126 Z2762 126),(R Z7754 u28 28),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R u1 Z195 1),Z3886,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1312 30),(R Z5475 u22 22),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2175,(R Z6472 u88 88),Z2175,Z2175⟩,(R Z2889 u88 88)⟩,⟨⟨Z366,Z4445,Z366,Z366⟩,⟨Z1602,Z5726,Z1602,Z1602⟩,⟨(R u45 Z2334 45),(R Z6889 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3238⟩,⟨⟨(R u109 Z664 109),Z4680,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1856,Z5972,Z1856,Z1856⟩,⟨(R u49 Z2530 49),(R Z7301 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3760,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1082 87),Z5263,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2060,(R (R Z6289 u16 16) u64 64),Z2060,Z2060⟩,⟨Z2795,Z7833,Z2795,Z2795⟩⟩,⟨⟨(R u14 Z249 14),Z4032,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1349,(R Z5505 u22 22),Z1349,Z1349⟩,⟨(R u107 Z2228 107),Z6608,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u60 Z2962 60)⟩,⟨⟨Z401,Z4517,Z401,Z401⟩,⟨(R (R Z1672 u88 88) u94 94),Z5756,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6981 u64 64) u88 88),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u126 Z3305 126)⟩,⟨⟨Z773,(R Z4804 u22 22),Z773,Z773⟩,⟨Z1886,Z6036,Z1886,Z1886⟩,⟨(R u49 Z2578 49),(R (R (R Z7361 u16 16) u28 28) u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3545⟩⟩,⟨⟨⟨Z87,Z3816,Z87,Z87⟩,⟨(R u87 Z1188 87),Z5297,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2080,(R Z6356 u88 88),Z2080,Z2080⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z298 u78 78),Z4232,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u30 Z1468 30),Z5617,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2297 45),(R Z6700 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u60 (R (R (R Z3076 u28 28) u44 44) u59 59) 60)⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4558,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1754,Z5782,Z1754,Z1754⟩,⟨Z2485,(R Z7112 u88 88),Z2485,Z2485⟩,Z3339⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4849,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1955,Z6096,Z1955,Z1955⟩,⟨(R u60 Z2633 60),(R (R Z7396 u16 16) u64 64),(R u60 Z2633 60),(R u60 Z2633 60)⟩,Z3598⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨(R (R Z1226 u20 20) u23 23),(R Z5455 u22 22),(R (R Z1226 u20 20) u23 23),(R (R Z1226 u20 20) u23 23)⟩,⟨Z2096,Z6426,Z2096,Z2096⟩,Z2856⟩,⟨⟨Z335,(R Z4336 u22 22),Z335,Z335⟩,⟨(R u30 (R u14 Z1525 14) 30),Z5639,(R u30 (R u14 Z1525 14) 30),(R u30 (R u14 Z1525 14) 30)⟩,⟨(R u109 Z2316 109),(R (R Z6778 u16 16) u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u126 Z3186 126)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4588,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R u43 Z1789 43),Z5827,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2513 113),(R Z7230 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3432⟩,⟨⟨Z926,Z4882,Z926,Z926⟩,⟨Z1990,(R Z6170 u16 16),Z1990,Z1990⟩,⟨(R u49 Z2700 49),(R (R Z7646 u28 28) u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1037 84) u88 88),Z5238,(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z2048,(R Z6266 u16 16),Z2048,Z2048⟩,⟨Z2773,(R Z7759 u28 28),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z213 1),(R Z3991 u22 22),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u30 Z1324 30),(R Z5481 u22 22),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R Z2179 u44 44),(R Z6488 u88 88),(R Z2179 u44 44),(R Z2179 u44 44)⟩,Z2893⟩,⟨⟨(R Z377 u16 16),Z4450,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1612 87),Z5732,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2357 109),(R Z6901 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3258⟩,⟨⟨Z724,Z4720,Z724,Z724⟩,⟨(R Z1862 u44 44),(R Z5984 u88 88),(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u113 Z2550 113),(R (R (R Z7333 u16 16) u28 28) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z5269,Z1128,Z1128⟩,⟨Z2064,Z6300,Z2064,Z2064⟩,⟨(R Z2810 u23 23),Z7843,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4195 u22 22),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1356 u94 94),Z5601,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2233 107),(R Z6628 u64 64),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2982⟩,⟨⟨(R Z405 u88 88),Z4528,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1678,Z5762,Z1678,Z1678⟩,⟨(R (R Z2457 u16 16) u44 44),(R Z7021 u64 64),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3317⟩,⟨⟨Z811,(R Z4808 u22 22),Z811,Z811⟩,⟨Z1890,Z6048,Z1890,Z1890⟩,⟨(R u49 Z2591 49),(R Z7377 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3821,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1192 87),Z5306,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2084,Z6388,Z2084,Z2084⟩,(R u87 Z2832 87)⟩,⟨⟨Z304,Z4239,Z304,Z304⟩,⟨(R u30 Z1475 30),Z5621,(R u30 Z1475 30),(R u30 Z1475 30)⟩,⟨(R u45 Z2301 45),(R Z6719 u88 88),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u12 Z475 12),Z4564,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1770,Z5795,Z1770,Z1770⟩,⟨(R u49 Z2492 49),(R Z7173 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3357⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4854,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1965,(R Z6108 u16 16),Z1965,Z1965⟩,⟨(R Z2651 u20 20),Z7442,(R Z2651 u20 20),(R Z2651 u20 20)⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3862,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u27 Z1258 27),(R Z5459 u22 22),(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨Z2100,Z6434,Z2100,Z2100⟩,(R Z2865 u64 64)⟩,⟨⟨(R u87 Z343 87),(R Z4349 u22 22),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1573 27),Z5649,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2321 109),(R Z6823 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u126 Z3201 126)⟩,⟨⟨(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),Z4604,(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R u107 Z1819 107),Z5839,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2517 113),(R Z7255 u28 28),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3437⟩,⟨⟨Z936,Z4890,Z936,Z936⟩,⟨Z1995,(R Z6188 u88 88),Z1995,Z1995⟩,⟨(R u113 Z2714 113),(R (R (R Z7651 u28 28) u64 64) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3675,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z1017 84),(R Z5211 u22 22),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z2018,Z6220,Z2018,Z2018⟩,⟨(R u113 Z2726 113),(R Z7678 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u84 Z177 84),Z3875,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1287,(R Z5466 u22 22),Z1287,Z1287⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6446 u64 64),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2872⟩,⟨⟨Z354,(R Z4368 u22 22),Z354,Z354⟩,⟨Z1582,Z5712,Z1582,Z1582⟩,⟨(R u109 Z2326 109),Z6863,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u126 (R Z3209 u94 94) 126)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4636,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1840,Z5859,Z1840,Z1840⟩,⟨Z2522,(R Z7277 u64 64),Z2522,Z2522⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1063 u22 22) u23 23),Z5243,(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨Z2053,(R Z6272 u16 16),Z2053,Z2053⟩,⟨(R u126 Z2778 126),Z7797,(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z231 65),Z4008,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1336,(R Z5489 u22 22),Z1336,Z1336⟩,⟨Z2204,Z6524,Z2204,Z2204⟩,(R u113 Z2937 113)⟩,⟨⟨Z384,Z4466,Z384,Z384⟩,⟨Z1625,Z5742,Z1625,Z1625⟩,⟨Z2382,(R (R Z6922 u16 16) u28 28),Z2382,Z2382⟩,(R u126 Z3292 126)⟩,⟨⟨Z751,Z4778,Z751,Z751⟩,⟨Z1875,Z6008,Z1875,Z1875⟩,⟨(R u113 Z2555 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1144 u88 88),Z5276,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2069,Z6328,Z2069,Z2069⟩,Z2818⟩,⟨⟨Z286,Z4212,Z286,Z286⟩,⟨(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59),Z5608,(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1383 u11 11) 27) u28 28) u59 59)⟩,⟨(R u107 Z2238 107),Z6676,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z437 65),Z4537,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5769,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2478,(R Z7061 u16 16),Z2478,Z2478⟩,Z3322⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4829,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R u109 Z1924 109),Z6072,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2612 113),(R Z7386 u16 16),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3829,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5435 u22 22),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2089,Z6406,Z2089,Z2089⟩,Z2843⟩,⟨⟨(R Z324 u23 23),(R Z4318 u22 22),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R Z1514 u94 94),Z5628,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2309 45),Z6742,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4570,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1775,Z5803,Z1775,Z1775⟩,⟨(R u49 Z2505 49),(R Z7185 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3384⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4862,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1972,Z6140,Z1972,Z1972⟩,⟨(R u84 Z2673 84),(R Z7487 u64 64),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1024 84),(R Z5215 u22 22),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z2026,(R Z6244 u16 16),Z2026,Z2026⟩,⟨(R Z2757 u22 22),(R (R Z7696 u28 28) u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u84 Z186 84),Z3883,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1305,(R Z5472 u22 22),Z1305,Z1305⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6466 u88 88),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2880⟩,⟨⟨Z360,Z4430,Z360,Z360⟩,⟨(R u27 Z1591 27),Z5720,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2330 45),Z6872,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u109 Z659 109),Z4672,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1849,Z5960,Z1849,Z1849⟩,⟨(R u49 Z2526 49),(R Z7286 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u87 Z1071 87),Z5260,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2057,(R Z6278 u16 16),Z2057,Z2057⟩,⟨Z2787,(R Z7822 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z239 65),Z4020,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1343,(R Z5498 u22 22),Z1343,Z1343⟩,⟨(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59),(R Z6562 u28 28),(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59),(R (R (R u43 (R Z2225 u11 11) 43) u44 44) u59 59)⟩,(R u60 Z2950 60)⟩,⟨⟨Z394,Z4514,Z394,Z394⟩,⟨Z1658,Z5753,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z6972 u28 28) u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3299⟩,⟨⟨Z758,(R Z4800 u22 22),Z758,Z758⟩,⟨Z1882,Z6024,Z1882,Z1882⟩,⟨Z2574,(R Z7351 u16 16),Z2574,Z2574⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1185 87),Z5288,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2077,(R Z6348 u64 64),Z2077,Z2077⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z295 u78 78),Z4224,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R (R Z1462 u76 76) u91 91) u124 124),Z5612,(R (R (R Z1462 u76 76) u91 91) u124 124),(R (R (R Z1462 u76 76) u91 91) u124 124)⟩,⟨(R u107 Z2269 107),(R Z6687 u64 64),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R (R u60 (R (R Z3073 u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z449 65),Z4553,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1744,Z5775,Z1744,Z1744⟩,⟨Z2482,(R (R Z7067 u16 16) u64 64),Z2482,Z2482⟩,Z3328⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4833,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1939,Z6084,Z1939,Z1939⟩,⟨(R u113 Z2617 113),(R (R Z7391 u16 16) u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3847,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1222 u20 20) u22 22) u23 23),(R Z5439 u22 22),(R (R (R Z1222 u20 20) u22 22) u23 23),(R (R (R Z1222 u20 20) u22 22) u23 23)⟩,⟨Z2093,Z6420,Z2093,Z2093⟩,Z2850⟩,⟨⟨(R u87 Z332 87),(R Z4331 u22 22),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1518,Z5634,Z1518,Z1518⟩,⟨(R u109 Z2313 109),(R (R Z6767 u16 16) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u109 Z3150 109)⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4575,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1781,Z5819,Z1781,Z1781⟩,⟨(R u113 Z2509 113),(R Z7192 u28 28),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3395⟩,⟨⟨(R u84 Z921 84),Z4876,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1985,Z6156,Z1985,Z1985⟩,⟨(R u49 Z2686 49),(R Z7572 u88 88),(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3708,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1031 84),(R Z5221 u22 22),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z2044,(R (R Z6256 u16 16) u28 28),Z2044,Z2044⟩,⟨(R u126 Z2768 126),(R Z7755 u28 28),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u1 Z200 1),Z3906,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u30 Z1313 30),(R Z5476 u22 22),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2176 u44 44),(R Z6476 u88 88),(R Z2176 u44 44),(R Z2176 u44 44)⟩,(R Z2890 u88 88)⟩,⟨⟨Z369,Z4446,Z369,Z369⟩,⟨(R u87 Z1606 87),Z5727,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6891 u28 28),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3242⟩,⟨⟨(R Z665 u78 78),Z4692,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1858 u44 44),Z5976,(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u49 Z2531 49),(R Z7305 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1083 87),Z5264,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2061,(R (R Z6292 u16 16) u64 64),Z2061,Z2061⟩,⟨Z2801,Z7834,Z2801,Z2801⟩⟩,⟨⟨(R u14 Z256 14),Z4036,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1353,Z5598,Z1353,Z1353⟩,⟨(R u107 Z2229 107),Z6609,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z2971 u62 62)⟩,⟨⟨(R Z402 u88 88),Z4519,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1673 u88 88) u94 94),Z5757,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6995 u28 28),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u126 Z3306 126)⟩,⟨⟨Z774,(R Z4805 u22 22),Z774,Z774⟩,⟨Z1887,(R Z6038 u16 16),Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R Z7371 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3546⟩⟩,⟨⟨⟨Z88,Z3817,Z88,Z88⟩,⟨(R u87 Z1189 87),Z5298,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2081,Z6376,Z2081,Z2081⟩,(R u87 Z2829 87)⟩,⟨⟨(R Z299 u78 78),Z4236,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u30 Z1470 30),Z5618,(R u30 Z1470 30),(R u30 Z1470 30)⟩,⟨(R u45 Z2298 45),(R Z6708 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R (R u60 (R (R (R Z3077 u28 28) u44 44) u59 59) 60) u64 64)⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4560,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1755,Z5785,Z1755,Z1755⟩,⟨Z2486,(R Z7131 u28 28),Z2486,Z2486⟩,Z3351⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4851,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1956,(R Z6098 u64 64),Z1956,Z1956⟩,⟨(R u60 Z2639 60),Z7417,(R u60 Z2639 60),(R u60 Z2639 60)⟩,Z3599⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R (R Z1227 u20 20) u22 22),(R Z5456 u22 22),(R (R Z1227 u20 20) u22 22),(R (R Z1227 u20 20) u22 22)⟩,⟨Z2097,Z6428,Z2097,Z2097⟩,Z2859⟩,⟨⟨(R u87 Z336 87),(R Z4338 u22 22),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u30 (R u14 Z1531 14) 30),Z5642,(R u30 (R u14 Z1531 14) 30),(R u30 (R u14 Z1531 14) 30)⟩,⟨(R u109 Z2317 109),Z6787,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u126 Z3189 126)⟩,⟨⟨(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),Z4592,(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u11 11) 12) u16 16) u44 44)⟩,⟨Z1807,Z5828,Z1807,Z1807⟩,⟨(R u113 Z2514 113),(R (R Z7237 u64 64) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3433⟩,⟨⟨Z927,Z4884,Z927,Z927⟩,⟨Z1991,(R Z6172 u16 16),Z1991,Z1991⟩,⟨(R u113 Z2708 113),(R (R Z7647 u28 28) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1038 84) u88 88),Z5239,(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z2049,(R Z6268 u16 16),Z2049,Z2049⟩,⟨(R u126 Z2774 126),(R Z7760 u28 28),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u65 Z221 65),Z3998,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1325 30),(R Z5482 u22 22),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2197,(R (R Z6489 u64 64) u88 88),Z2197,Z2197⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z379 u16 16),Z4451,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1613 87),Z5733,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6911,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3260⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R Z4769 u22 22),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R Z1863 u44 44),Z6000,(R Z1863 u44 44),(R Z1863 u44 44)⟩,⟨(R u113 Z2551 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1131,Z5270,Z1131,Z1131⟩,⟨Z2065,(R Z6304 u88 88),Z2065,Z2065⟩,⟨(R Z2811 u23 23),(R Z7847 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z276,(R Z4196 u22 22),Z276,Z276⟩,⟨(R Z1358 u94 94),Z5602,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2234 107),Z6640,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u126 Z2989 126)⟩,⟨⟨Z406,Z4530,Z406,Z406⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5763,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7026 u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3318⟩,⟨⟨Z812,(R Z4809 u22 22),Z812,Z812⟩,⟨(R u45 Z1892 45),Z6050,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z7378 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1193 87),Z5309,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2085,Z6392,Z2085,Z2085⟩,(R u87 Z2833 87)⟩,⟨⟨Z307,Z4240,Z307,Z307⟩,⟨Z1492,Z5624,Z1492,Z1492⟩,⟨(R u45 Z2305 45),Z6725,(R u45 Z2305 45),(R u45 Z2305 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u14 Z478 14),Z4565,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1771,Z5796,Z1771,Z1771⟩,⟨(R u49 Z2495 49),(R (R Z7178 u16 16) u28 28),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3373⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4855,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1966,Z6112,Z1966,Z1966⟩,⟨(R u84 Z2661 84),(R Z7443 u64 64),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3614⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3863,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u27 Z1266 27),(R Z5460 u22 22),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2101,Z6438,Z2101,Z2101⟩,Z2867⟩,⟨⟨(R u87 Z345 87),(R Z4350 u22 22),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1575,Z5708,Z1575,Z1575⟩,⟨(R u109 Z2322 109),Z6833,(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u126 Z3205 126)⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4608,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u107 Z1827 107),Z5842,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2518 113),(R (R Z7256 u28 28) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3439⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4893,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1996,(R Z6194 u28 28),Z1996,Z1996⟩,⟨(R u113 Z2718 113),(R Z7661 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3679,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z1018 84),(R Z5212 u22 22),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z2020,(R Z6236 u16 16),Z2020,Z2020⟩,⟨Z2731,(R Z7679 u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u84 Z179 84),Z3880,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1301 u91 91),(R Z5467 u22 22),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6452 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2874⟩,⟨⟨Z356,Z4426,Z356,Z356⟩,⟨(R u27 Z1584 27),Z5713,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 Z2327 109),Z6869,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4648,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1841,Z5865,Z1841,Z1841⟩,⟨(R u49 Z2523 49),Z7278,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1064 u22 22) u23 23),Z5246,(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨Z2054,(R Z6273 u16 16),Z2054,Z2054⟩,⟨Z2779,(R Z7802 u64 64),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z232 65),Z4010,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1337,(R Z5490 u22 22),Z1337,Z1337⟩,⟨Z2205,(R Z6532 u64 64),Z2205,Z2205⟩,Z2942⟩,⟨⟨Z388,Z4467,Z388,Z388⟩,⟨(R u30 Z1627 30),Z5743,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6924 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u126 Z3293 126)⟩,⟨⟨Z752,Z4779,Z752,Z752⟩,⟨Z1876,Z6012,Z1876,Z1876⟩,⟨(R u113 Z2556 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3794,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5279,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2074,Z6332,Z2074,Z2074⟩,Z2819⟩,⟨⟨Z289,Z4214,Z289,Z289⟩,⟨(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59),Z5609,(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59),(R (R (R u27 (R Z1384 u11 11) 27) u28 28) u59 59)⟩,⟨(R u107 Z2239 107),Z6680,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z440 65),Z4539,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1731,Z5770,Z1731,Z1731⟩,⟨Z2479,(R Z7062 u16 16),Z2479,Z2479⟩,Z3323⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4830,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u109 Z1925 109),Z6073,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2613 113),(R (R Z7387 u16 16) u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5436 u22 22),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2090,(R Z6410 u28 28),Z2090,Z2090⟩,Z2844⟩,⟨⟨Z328,(R Z4326 u22 22),Z328,Z328⟩,⟨(R Z1515 u94 94),Z5631,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2310 45),(R Z6747 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4572,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1778,Z5806,Z1778,Z1778⟩,⟨(R u113 Z2506 113),(R Z7186 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3388⟩,⟨⟨(R Z907 u20 20),Z4863,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1975,Z6144,Z1975,Z1975⟩,⟨(R Z2675 u124 124),(R Z7488 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3688,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1025 84),(R Z5216 u22 22),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z2032,(R (R Z6245 u16 16) u88 88),Z2032,Z2032⟩,⟨(R (R Z2759 u22 22) u62 62),(R Z7732 u64 64),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨(R Z189 u76 76),Z3884,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1306 u91 91),(R Z5473 u22 22),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2155,(R Z6468 u88 88),Z2155,Z2155⟩,Z2883⟩,⟨⟨Z363,Z4432,Z363,Z363⟩,⟨(R u87 Z1600 87),Z5721,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u45 Z2331 45),(R Z6873 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u109 Z660 109),Z4674,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1850,Z5964,Z1850,Z1850⟩,⟨(R u49 Z2528 49),(R Z7291 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u87 Z1072 87),Z5261,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2058,(R Z6280 u16 16),Z2058,Z2058⟩,⟨Z2789,(R Z7826 u64 64),Z2789,Z2789⟩⟩,⟨⟨Z244,Z4026,Z244,Z244⟩,⟨Z1347,(R Z5499 u22 22),Z1347,Z1347⟩,⟨(R u107 Z2226 107),(R (R Z6565 u28 28) u64 64),(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u60 Z2960 60)⟩,⟨⟨Z397,Z4515,Z397,Z397⟩,⟨Z1661,Z5754,Z1661,Z1661⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6974 u88 88),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3300⟩,⟨⟨Z762,(R Z4802 u22 22),Z762,Z762⟩,⟨Z1884,Z6032,Z1884,Z1884⟩,⟨Z2575,(R (R Z7356 u16 16) u28 28),Z2575,Z2575⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1186 87),Z5291,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2078,Z6350,Z2078,Z2078⟩,(R u87 Z2823 87)⟩,⟨⟨Z296,Z4228,Z296,Z296⟩,⟨Z1466,Z5613,Z1466,Z1466⟩,⟨(R u107 Z2270 107),Z6692,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,⟨⟨Z459,Z4554,Z459,Z459⟩,⟨Z1749,Z5778,Z1749,Z1749⟩,⟨Z2483,Z7076,Z2483,Z2483⟩,Z3333⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4834,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,Z6089,Z1943,Z1943⟩,⟨Z2626,(R Z7392 u16 16),Z2626,Z2626⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3849,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z5442 u22 22),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2094,Z6422,Z2094,Z2094⟩,Z2852⟩,⟨⟨Z333,(R Z4332 u22 22),Z333,Z333⟩,⟨(R u30 Z1520 30),Z5637,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2314 109),(R (R Z6769 u16 16) u28 28),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z551 107),Z4576,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1782,Z5823,Z1782,Z1782⟩,⟨(R u113 Z2510 113),Z7200,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3399⟩,⟨⟨(R u84 Z922 84),Z4878,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1986,Z6160,Z1986,Z1986⟩,⟨(R u49 Z2688 49),(R Z7591 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3710,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1035 84),Z5236,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z2046,(R Z6261 u16 16),Z2046,Z2046⟩,⟨(R u126 Z2769 126),(R Z7756 u28 28),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z206 1),Z3934,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1314 30),(R Z5477 u22 22),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2177 u44 44),(R Z6480 u88 88),(R Z2177 u44 44),(R Z2177 u44 44)⟩,(R Z2891 u88 88)⟩,⟨⟨Z372,Z4447,Z372,Z372⟩,⟨(R u87 Z1607 87),Z5728,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6895,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3244⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z4696,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R Z1859 u44 44),Z5978,(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u49 Z2532 49),(R Z7314 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1093,Z5267,Z1093,Z1093⟩,⟨Z2062,Z6296,Z2062,Z2062⟩,⟨Z2804,(R Z7836 u64 64),Z2804,Z2804⟩⟩,⟨⟨(R u14 Z258 14),Z4048,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1354 u94 94),Z5599,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2230 107),Z6612,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u126 Z2978 126)⟩,⟨⟨(R Z403 u88 88),Z4520,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1675 u88 88) u94 94),Z5760,(R (R Z1675 u88 88) u94 94),(R (R Z1675 u88 88) u94 94)⟩,⟨Z2435,(R (R Z7000 u28 28) u64 64),Z2435,Z2435⟩,Z3310⟩,⟨⟨Z775,(R Z4806 u22 22),Z775,Z775⟩,⟨Z1888,(R Z6040 u16 16),Z1888,Z1888⟩,⟨(R u49 Z2587 49),(R Z7374 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3818,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1190 87),Z5299,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2082,Z6380,Z2082,Z2082⟩,Z2830⟩,⟨⟨Z300,Z4237,Z300,Z300⟩,⟨(R u30 Z1471 30),Z5619,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2299 45),Z6713,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3105⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4561,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1756,Z5790,Z1756,Z1756⟩,⟨(R u49 Z2490 49),(R (R Z7136 u28 28) u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3352⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4852,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1962,(R Z6100 u64 64),Z1962,Z1962⟩,⟨(R u60 Z2642 60),(R Z7428 u88 88),(R u60 Z2642 60),(R u60 Z2642 60)⟩,Z3601⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3860,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1254,(R Z5457 u22 22),Z1254,Z1254⟩,⟨Z2098,Z6430,Z2098,Z2098⟩,(R Z2861 u64 64)⟩,⟨⟨(R u87 Z340 87),(R Z4346 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u62 62),Z5643,(R (R u30 (R Z1541 u22 22) 30) u62 62),(R (R u30 (R Z1541 u22 22) 30) u62 62)⟩,⟨(R u109 Z2319 109),Z6800,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u126 Z3195 126)⟩,⟨⟨(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),Z4596,(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44),(R (R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28) u44 44)⟩,⟨(R u107 Z1815 107),Z5831,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2515 113),Z7246,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3434⟩,⟨⟨Z929,Z4885,Z929,Z929⟩,⟨Z1993,Z6182,Z1993,Z1993⟩,⟨(R u113 Z2712 113),(R (R Z7648 u28 28) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1040 84) u88 88),Z5240,(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z2050,(R Z6269 u16 16),Z2050,Z2050⟩,⟨(R u126 Z2775 126),(R (R Z7762 u28 28) u64 64),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u65 Z225 65),Z4000,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u30 Z1326 30),(R Z5483 u22 22),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2201,(R (R Z6492 u64 64) u88 88),Z2201,Z2201⟩,(R u113 Z2921 113)⟩,⟨⟨Z380,Z4452,Z380,Z380⟩,⟨Z1614,Z5737,Z1614,Z1614⟩,⟨(R u109 Z2360 109),Z6914,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3261⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z4771,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨Z1864,Z6005,Z1864,Z1864⟩,⟨(R u113 Z2552 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z5271,Z1140,Z1140⟩,⟨Z2066,(R Z6309 u28 28),Z2066,Z2066⟩,⟨(R Z2812 u23 23),(R Z7852 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z277,Z4201,Z277,Z277⟩,⟨(R Z1359 u94 94),Z5603,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2235 107),Z6648,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z2990 126)⟩,⟨⟨(R u1 Z414 1),Z4532,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5764,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7035 u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3319⟩,⟨⟨Z813,(R Z4812 u22 22),Z813,Z813⟩,⟨(R u45 Z1899 45),Z6052,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2603 113),(R Z7383 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3826,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1194 87),(R Z5432 u22 22),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2086,(R Z6400 u64 64),Z2086,Z2086⟩,Z2834⟩,⟨⟨Z309,Z4250,Z309,Z309⟩,⟨Z1503,Z5625,Z1503,Z1503⟩,⟨(R u45 Z2306 45),(R Z6730 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨Z495,Z4566,Z495,Z495⟩,⟨Z1772,Z5797,Z1772,Z1772⟩,⟨(R u49 Z2496 49),(R Z7180 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3376⟩,⟨⟨Z883,Z4858,Z883,Z883⟩,⟨Z1967,Z6118,Z1967,Z1967⟩,⟨(R u84 Z2664 84),(R Z7451 u28 28),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3616⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u27 Z1267 27),(R Z5463 u22 22),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨Z2102,Z6440,Z2102,Z2102⟩,Z2868⟩,⟨⟨(R u87 Z346 87),(R Z4352 u22 22),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1576,Z5709,Z1576,Z1576⟩,⟨(R u109 Z2323 109),(R Z6842 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u126 (R Z3206 u94 94) 126)⟩,⟨⟨Z618,Z4620,Z618,Z618⟩,⟨(R u107 Z1828 107),Z5843,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2519 113),Z7268,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3451⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z4894,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨Z2003,Z6204,Z2003,Z2003⟩,⟨(R u113 Z2719 113),(R Z7673 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3671⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32811 ok32811)

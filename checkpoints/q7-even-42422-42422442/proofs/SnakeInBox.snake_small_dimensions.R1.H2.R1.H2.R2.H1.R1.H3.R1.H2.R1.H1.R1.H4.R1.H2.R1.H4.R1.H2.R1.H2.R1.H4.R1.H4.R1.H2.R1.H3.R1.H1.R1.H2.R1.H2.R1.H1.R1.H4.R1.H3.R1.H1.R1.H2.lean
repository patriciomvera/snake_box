import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s34142 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 8707745998485074772004) (lf 57349)) (node (lf 1384489) (lf 79173293604880) (lf 1384489) (lf 1384489)) (node (lf 106115557171377) (lf 1008919574685155406) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040927463) (lf 7010528436916257636364) (lf 16040927463) (lf 16040927463))) (node (node (lf 92919001325703) (lf 734173610880778264) (lf 7010591503803715354666) (lf 92919001325703)) (node (lf 59926672416781) (lf 756691601904173086) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 16376291444) (lf 1663051) (lf 1663051)) (node (lf 69826438291535) (lf 8781505941087655018510) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 44531361898509) (lf 13086916654) (lf 1098981675117740082) (lf 44531361898509)) (node (lf 91882494649641645491159056) (lf 92364614254632) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 132505178546321) (lf 140753059438696) (lf 132505178546321) (lf 132505178546321)) (node (lf 2023667) (lf 12617809956) (lf 2023667) (lf 2023667))) (node (node (lf 84122774184073) (lf 6198790635077291409424) (lf 1153052362329145452) (lf 84122774184073)) (node (lf 35737953558553) (lf 1080963973643681838) (lf 35737953558553) (lf 35737953558553)) (node (lf 1728715) (lf 1062952875280138248) (lf 1728715) (lf 1728715)) (node (lf 3473695) (lf 129755526299716) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3449251) (lf 7674638259462424887334) (lf 1597587)) (node (lf 57727112224777) (lf 6715371531134182948888) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 140751649439752) (lf 1613893) (lf 1613893)) (node (lf 132506789404873) (lf 6789203536828359393292) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 7379454317793767399558) (lf 89620399243288) (lf 9003074050948594499626) (lf 7379454317793767399558)) (node (lf 130304007577741) (lf 774706005782396958) (lf 130304007577741) (lf 130304007577741)) (node (lf 43435743043599) (lf 1062965521542905892) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129856716849) (lf 6272631656766815633428) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114908697059469) (lf 1008913531129298998) (lf 9002947957855609290808) (lf 114908697059469)) (node (lf 8855301943827363070096) (lf 900812290088566824) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12544308434414017740820) (lf 1152999579059339272) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17248755897) (lf 17181229094) (lf 17248755897) (lf 17248755897))) (node (node (lf 14832607381) (lf 8855148803294062952464) (lf 14832607381) (lf 14832607381)) (node (lf 12819341491) (lf 1080987063388209198) (lf 12819341491) (lf 12819341491)) (node (lf 193520556818512) (lf 846754804666581004) (lf 193520556818512) (lf 193520556818512)) (node (lf 3178801) (lf 846768000416923684) (lf 3178801) (lf 3178801)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 936852087726800934) (lf 11074117765)) (node (lf 128104984289445) (lf 83568521232408) (lf 128104984289445) (lf 128104984289445)) (node (lf 13893165191) (lf 950373879980359692) (lf 13893165191) (lf 13893165191)) (node (lf 7315742763) (lf 8707718963693170966540) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940491) (lf 107212987940894) (lf 936852088397889584) (lf 9731940491)) (node (lf 61026184060967) (lf 7600923336363444011038) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125297806) (lf 1062965522348212272) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 141303419363505) (lf 6789194534027151147028) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12013707411) (lf 105564056043584) (lf 1071971073140834384) (lf 12013707411)) (node (lf 7852040213) (lf 94566456082476) (lf 7852040213) (lf 7852040213)) (node (lf 1728663) (lf 6125057697579801018376) (lf 1728663) (lf 1728663)) (node (lf 69826975227967) (lf 129754184122416) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 122058542669966) (lf 8264916043329066860560) (lf 122058542669966) (lf 122058542669966)) (node (lf 1581245) (lf 100064014532662) (lf 1581245) (lf 1581245)) (node (lf 1925351) (lf 97865930522636) (lf 1925351) (lf 1925351)) (node (lf 3178821) (lf 6789194542823244169252) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208417415) (lf 864780748316999696) (lf 1153051258119880742) (lf 11208417415)) (node (lf 10994466657705893576714) (lf 864774699795087384) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 114912455614601) (lf 14966669354) (lf 114912455614601) (lf 114912455614601)) (node (lf 893029) (lf 12617629710) (lf 893029) (lf 893029))) (node (node (lf 87420906365067) (lf 864785697394393132) (lf 8707908134668730171440) (lf 87420906365067)) (node (lf 62125695688745) (lf 8855446048566051340318) (lf 62125695688745) (lf 62125695688745)) (node (lf 5436416017) (lf 129757338894444) (lf 5436416017) (lf 5436416017)) (node (lf 9445818464106941382832) (lf 1098981673104474132) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282175639) (lf 123151745450019) (lf 1153035866970128452) (lf 12282175639)) (node (lf 101717107859607) (lf 900814491930394668) (lf 101717107859607) (lf 101717107859607)) (node (lf 1843417) (lf 846773496096096264) (lf 1843417) (lf 1843417)) (node (lf 3178765) (lf 134152767569976) (lf 3178765) (lf 3178765))) (node (node (lf 1026915284316102818) (lf 7379562399781945344016) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 106115691372703) (lf 8855446067257749012544) (lf 106115691372703) (lf 106115691372703)) (node (lf 7315693605) (lf 8560027917512914272268) (lf 7315693605) (lf 7315693605)) (node (lf 3490127) (lf 7010591500505180471332) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1138821) (lf 3178857) (lf 9002947946860493013028) (lf 1138821)) (node (lf 57727112241189) (lf 6198817661073102192664) (lf 57727112241189) (lf 57727112241189)) (node (lf 869299194305118384) (lf 131949851967572) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16577847527) (lf 8707628891700623392780) (lf 16577847527) (lf 16577847527))) (node (node (lf 92918464454789) (lf 83565971005464) (lf 9002839863767970807850) (lf 92918464454789)) (node (lf 97318390292621) (lf 756691604454309918) (lf 97318390292621) (lf 97318390292621)) (node (lf 1053955576127045770) (lf 1004399484933111844) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913796814) (lf 1153052356020912142) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 26939175837705) (lf 131952334995502) (lf 8707746006181656166450) (lf 26939175837705)) (node (lf 106114751766673) (lf 7084369471799921393704) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080978823360086160) (lf 140753327874156) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 17249001717) (lf 127554355527716) (lf 17249001717) (lf 17249001717))) (node (node (lf 119307280490633) (lf 7084234350616960499728) (lf 119307280490633) (lf 119307280490633)) (node (lf 3825541145) (lf 105558753935406) (lf 3825541145) (lf 3825541145)) (node (lf 1843421) (lf 7674701293364533772296) (lf 1843421) (lf 1843421)) (node (lf 3195173) (lf 17181573200) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1153018272770555942) (lf 1409359877)) (node (lf 57728185999369) (lf 8264898033328603856920) (lf 57728185999369) (lf 57728185999369)) (node (lf 125907571875973) (lf 14966423564) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175145189) (lf 7010591487311040937996) (lf 16175145189) (lf 16175145189))) (node (node (lf 2885804043) (lf 89620801241118) (lf 846774598292095024) (lf 2885804043)) (node (lf 130304812884109) (lf 86867056115742) (lf 130304812884109) (lf 130304812884109)) (node (lf 100948774286038799349235726) (lf 140752454975524) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 62129454063665) (lf 846766899831537684) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 97316510998665) (lf 107214598553654) (lf 1153051259327840312) (lf 97316510998665)) (node (lf 12282388627) (lf 1008898681950863400) (lf 12282388627) (lf 12282388627)) (node (lf 778263) (lf 91268592222216) (lf 778263) (lf 778263)) (node (lf 1153056760913395896) (lf 107763548586026) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14765490324) (lf 6715371526736136437776) (lf 14765490324) (lf 14765490324)) (node (lf 16845873331) (lf 7600923349557583544374) (lf 16845873331) (lf 16845873331)) (node (lf 1013431976714764496) (lf 6272559594774731063308) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3424567) (lf 6494019616045590200356) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221798021) (lf 684626312694005776) (lf 140750106181670) (lf 13221798021)) (node (lf 101716705222793) (lf 7084369463003828371480) (lf 101716705222793) (lf 101716705222793)) (node (lf 57729796874309) (lf 1098994316951322636) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906726091) (lf 1153035863212032012) (lf 15906726091) (lf 15906726091))) (node (node (lf 95117487743109) (lf 819747502097350696) (lf 140750106263600) (lf 95117487743109)) (node (lf 61026049810471) (lf 864777998329970718) (lf 61026049810471) (lf 61026049810471)) (node (lf 5436465225) (lf 1004403883919212594) (lf 5436465225) (lf 5436465225)) (node (lf 132507057856689) (lf 9002803822876323872788) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5704425491) (lf 109962102210632) (lf 140753059151976) (lf 5704425491)) (node (lf 34638441930791) (lf 8264961094718503436332) (lf 34638441930791) (lf 34638441930791)) (node (lf 2023623) (lf 7231862342004387381256) (lf 2023623) (lf 2023623)) (node (lf 14093884494345342271550) (lf 101167015591986) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 352291) (lf 864770297587679248) (lf 352291) (lf 352291)) (node (lf 35738356211759) (lf 7600959383852160712768) (lf 35738356211759) (lf 35738356211759)) (node (lf 1990891) (lf 114358605185036) (lf 1990891) (lf 1990891)) (node (lf 3408201) (lf 8560081973902582349860) (lf 3408201) (lf 3408201)))) (node (node (node (lf 40133852209157) (lf 900827137522073616) (lf 846773498377797674) (lf 40133852209157)) (node (lf 11611234443) (lf 8855337958876459368472) (lf 11611234443) (lf 11611234443)) (node (lf 114912455598217) (lf 14966734898) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957302051044) (lf 846766899428884494) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 113810124972175) (lf 1008900885470511148) (lf 8781713125362212110384) (lf 113810124972175)) (node (lf 35737416605737) (lf 6715389554328785485864) (lf 35737416605737) (lf 35737416605737)) (node (lf 62128917192777) (lf 1062965523287736382) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662515) (lf 9002893894868871446548) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 131948912214051) (lf 1153052359644790852) (lf 12282224791)) (node (lf 135802505322663) (lf 927836089694666796) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777817) (lf 8707655911099364409352) (lf 1777817) (lf 1777817)) (node (lf 3408145) (lf 13960183888) (lf 3408145) (lf 3408145))) (node (node (lf 1368103) (lf 8855301925681393827856) (lf 1368103) (lf 1368103)) (node (lf 35738356228145) (lf 8265069196502723313736) (lf 35738356228145) (lf 35738356228145)) (node (lf 15638241477) (lf 1153011673955860492) (lf 15638241477) (lf 15638241477)) (node (lf 3473749) (lf 9002839860469435924516) (lf 3473749) (lf 3473749))))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 9003074047650059616292) (lf 1138823)) (node (lf 31338833174537) (lf 7084261376612771282968) (lf 31338833174537) (lf 31338833174537)) (node (lf 1153027620096901296) (lf 14966390792) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1908841) (lf 6567833600744187363340) (lf 1908841) (lf 1908841))) (node (node (lf 92919001391241) (lf 878301993096364056) (lf 1062952877561839658) (lf 92919001391241)) (node (lf 130303739125925) (lf 774706000413687838) (lf 130303739125925) (lf 130303739125925)) (node (lf 7315529741) (lf 1004403882979688484) (lf 7315529741) (lf 7315529741)) (node (lf 131957436235982) (lf 97866467393556) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 10035244958226898321416) (lf 864791194952532022) (lf 936852088934760504) (lf 10035244958226898321416)) (node (lf 132504104607913) (lf 8264961092519480180776) (lf 132504104607913) (lf 132504104607913)) (node (lf 680003) (lf 6493884492663606050824) (lf 680003) (lf 680003)) (node (lf 17249001657) (lf 93469628776486) (lf 17249001657) (lf 17249001657))) (node (node (lf 972878684850667668) (lf 684626316653428752) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 101717107875993) (lf 927851479636181038) (lf 101717107875993) (lf 101717107875993)) (node (lf 778271) (lf 8560226073697495678984) (lf 778271) (lf 778271)) (node (lf 3309863) (lf 17181769832) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3506557) (lf 7010591501604692099110) (lf 2483134469)) (node (lf 128104447402149) (lf 774702704428941336) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026930679425286276) (lf 950356287794053132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474212521) (lf 9002839847275296391180) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11476787339) (lf 864780749256523806) (lf 846777896827027504) (lf 11476787339)) (node (lf 8707709976289488486540) (lf 7084369466302363254814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967755) (lf 1004403883382341674) (lf 131405666967755) (lf 131405666967755)) (node (lf 13577312605488242360368) (lf 8707610881700160389140) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 792713258540826760) (lf 105564055699520) (lf 140750240579646) (lf 792713258540826760)) (node (lf 3825623061) (lf 1008898683964227624) (lf 3825623061) (lf 3825623061)) (node (lf 103367511432038938879508502) (lf 101164197019656) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 2056315) (lf 17181261866) (lf 2056315) (lf 2056315))) (node (node (lf 34636696870935) (lf 8264898028930557345808) (lf 34636696870935) (lf 34636696870935)) (node (lf 16845889707) (lf 864791192469504054) (lf 16845889707) (lf 16845889707)) (node (lf 827459) (lf 846758103201513484) (lf 827459) (lf 827459)) (node (lf 3350935) (lf 7010528450110397169700) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 774698303698001936) (lf 8707745999584586399782) (lf 2617368583)) (node (lf 8560118009301034123428) (lf 8264961083723387158552) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135754527527676485877828) (lf 140751649488910) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943787) (lf 9003074034455920082956) (lf 16040943787) (lf 16040943787))) (node (node (lf 1171471) (lf 927848736896958504) (lf 1153025970023153712) (lf 1171471)) (node (lf 91276186993368266130636814) (lf 8855337962174994251806) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 53331750412361) (lf 1098994319501459506) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303419314385) (lf 8707664924895688933396) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 83572884127876) (lf 1080973874818842696) (lf 140753864458356) (lf 83572884127876)) (node (lf 93696104730989123407757334) (lf 7600923344060025405484) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777753) (lf 6789149491433807593480) (lf 1777753) (lf 1777753)) (node (lf 17248821441) (lf 129754318340146) (lf 17248821441) (lf 17248821441))) (node (node (lf 1400995) (lf 79173293293584) (lf 1400995) (lf 1400995)) (node (lf 69823350956079) (lf 900825487046672448) (lf 69823350956079) (lf 69823350956079)) (node (lf 1990819) (lf 17181016076) (lf 1990819) (lf 1990819)) (node (lf 3391821) (lf 6789203550022498926628) (lf 3391821) (lf 3391821)))) (node (node (node (lf 40134926082057) (lf 1008885487811190800) (lf 8707655929791062081578) (lf 40134926082057)) (node (lf 26941055131685) (lf 927825094578389016) (lf 26941055131685) (lf 26941055131685)) (node (lf 119311039013001) (lf 14161526846) (lf 119311039013001) (lf 119311039013001)) (node (lf 130307833233580) (lf 7010528438015769264142) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7600770206283894702214) (lf 1080971124496269356) (lf 846777896961245234) (lf 7600770206283894702214)) (node (lf 62126769446957) (lf 774711500521963560) (lf 62126769446957) (lf 62126769446957)) (node (lf 123709085573321) (lf 950373883738456132) (lf 123709085573321) (lf 123709085573321)) (node (lf 958579) (lf 9003074038853966594068) (lf 958579) (lf 958579))) (node (node (lf 31337759301641) (lf 13087260756) (lf 8781713142954398154832) (lf 31337759301641)) (node (lf 9076626847213796245654) (lf 8855446056262632734764) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1007691) (lf 846777894142672904) (lf 1007691) (lf 1007691)) (node (lf 3522833) (lf 16376103028) (lf 3522833) (lf 3522833))) (node (node (lf 88859811120682653817520134) (lf 8265042144118633463824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 175926223028272) (lf 109959619182664) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906676901) (lf 846767998806310924) (lf 15906676901) (lf 15906676901)) (node (lf 3424599) (lf 1044938478649671716) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1204363) (lf 3408241) (lf 846770199574429734) (lf 1204363)) (node (lf 26940786647049) (lf 8855148807692109463576) (lf 26940786647049) (lf 26940786647049)) (node (lf 614467) (lf 1004399483054063624) (lf 614467) (lf 614467)) (node (lf 13282128667113555558440) (lf 8560081960708442816524) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 6198790635083801870468) (lf 927848735823216664) (lf 8707746001783609655338) (lf 6198790635083801870468)) (node (lf 97318390243469) (lf 7600833264370896437278) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495254455284219916) (lf 950373881590972452) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 62129856946257) (lf 127553281785876) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10035389090457605750792) (lf 927848737836482614) (lf 140750106329144) (lf 10035389090457605750792)) (node (lf 1080969475564863656) (lf 864783493069537320) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 64327135043605) (lf 8707493781512778776584) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985273) (lf 114360350015526) (lf 17248985273) (lf 17248985273))) (node (node (lf 2080595987) (lf 6715326490739862650896) (lf 2080595987) (lf 2080595987)) (node (lf 12953526441) (lf 113258154016814) (lf 12953526441) (lf 12953526441)) (node (lf 1843297) (lf 1153051256106614792) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 17181818990) (lf 3309867) (lf 3309867)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 9002839861568947552294) (lf 10000343173)) (node (lf 128105521160359) (lf 819738698689396760) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893181639) (lf 950363984375562252) (lf 13893181639) (lf 13893181639)) (node (lf 15638012073) (lf 1062952875548573708) (lf 15638012073) (lf 15638012073))) (node (node (lf 1155085) (lf 1008913529518686238) (lf 8707691961886615994416) (lf 1155085)) (node (lf 34637904994347) (lf 8264961087021922041886) (lf 34637904994347) (lf 34637904994347)) (node (lf 131405666967695) (lf 122608164405296) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192107185) (lf 8707628896098669903892) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 936845489248256136) (lf 1080969471201902627) (lf 1071964476071067716) (lf 936845489248256136)) (node (lf 7852154901) (lf 927836086473179180) (lf 7852154901) (lf 7852154901)) (node (lf 2023641) (lf 127552476479496) (lf 2023641) (lf 2023641)) (node (lf 208915397509228) (lf 104465416306736) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10551960982613777367054) (lf 6715389541134645952528) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 137451705696426) (lf 900819989488533558) (lf 137451705696426) (lf 137451705696426)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (node (lf 3473729) (lf 8781415881189735350308) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 819734300642795536) (lf 1153035864956862502) (lf 13355786375)) (node (lf 8560118009301034107016) (lf 7600923333064909127704) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485861384) (lf 1062965520469164052) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1941613) (lf 90169483231246) (lf 1941613) (lf 1941613))) (node (node (lf 43432789794827) (lf 1080956277062393896) (lf 8707800048277673082928) (lf 43432789794827)) (node (lf 26941189365777) (lf 927828393113272350) (lf 26941189365777) (lf 26941189365777)) (node (lf 53331750412305) (lf 1098994319904112696) (lf 53331750412305) (lf 53331750412305)) (node (lf 9445818464107210014928) (lf 8707691946493453205524) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 3691241495) (lf 1008919579315667022) (lf 8781713133058793504830) (lf 3691241495)) (node (lf 135802102669491) (lf 864785694911365164) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510288969) (lf 6494019600652427411464) (lf 6510288969) (lf 6510288969)) (node (lf 3514795) (lf 104465953177656) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 819734302656217104) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 927847084810944576) (lf 69823216672799) (lf 69823216672799)) (node (lf 7852597349) (lf 6789140486433576091660) (lf 7852597349) (lf 7852597349)) (node (lf 3359055) (lf 8707664933691781955620) (lf 3359055) (lf 3359055)))) (node (node (node (lf 79791760605869320014209028) (lf 1080971122617221136) (lf 846774597889441834) (lf 79791760605869320014209028)) (node (lf 59926403964965) (lf 8855446045267516456984) (lf 59926403964965) (lf 59926403964965)) (node (lf 8560226109437932765320) (lf 15570985064) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574767) (lf 882808890587643918) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 927828394254614662) (lf 107214597963822) (lf 1153022671622438962) (lf 927828394254614662)) (node (lf 62125695639569) (lf 819747494782418984) (lf 62125695639569) (lf 62125695639569)) (node (lf 123709085573265) (lf 1062965524495695952) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023543) (lf 93469494558756) (lf 2023543) (lf 2023543))) (node (node (lf 10330573028832560988180) (lf 123158389571680) (lf 8781713156148537688168) (lf 10330573028832560988180)) (node (lf 4362543159) (lf 900819985864507438) (lf 4362543159) (lf 4362543159)) (node (lf 1810643) (lf 855787292420718600) (lf 1810643) (lf 1810643)) (node (lf 3522841) (lf 134153170223166) (lf 3522841) (lf 3522841))) (node (node (lf 1035927981128999074) (lf 8265069165716397735952) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 141300197744829) (lf 1008919572671791182) (lf 141300197744829) (lf 141300197744829)) (node (lf 1892455) (lf 6494019602851450667020) (lf 1892455) (lf 1892455)) (node (lf 3408225) (lf 140750106165284) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 90119) (lf 3539297) (lf 1153029267752779812) (lf 90119)) (node (lf 26940786663461) (lf 8855446040869469945872) (lf 26940786663461) (lf 26940786663461)) (node (lf 141300197728441) (lf 1080977168723214414) (lf 141300197728441) (lf 141300197728441)) (node (lf 16577798375) (lf 7231889365801174908940) (lf 16577798375) (lf 16577798375))) (node (node (lf 110511187370119) (lf 711652308504789016) (lf 7231952432688632627242) (lf 110511187370119)) (node (lf 59926403915789) (lf 6715371534432717832222) (lf 59926403915789) (lf 59926403915789)) (node (lf 647243) (lf 16376389748) (lf 647243) (lf 647243)) (node (lf 69826438094895) (lf 8781587005880947834894) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 26939175854089) (lf 123151745138723) (lf 140750106279986) (lf 26939175854089)) (node (lf 106114751766697) (lf 1008898681950552104) (lf 106114751766697) (lf 106114751766697)) (node (lf 132506252353681) (lf 1071986467847127148) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023655) (lf 104464611000356) (lf 2023655) (lf 2023655))) (node (node (lf 101715094462613) (lf 6346364587667236257808) (lf 1153055660864077932) (lf 101715094462613)) (node (lf 31339772715033) (lf 100064014286894) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056403) (lf 1071960074534895624) (lf 2056403) (lf 2056403)) (node (lf 3490079) (lf 17181474884) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 8560081975002093977638) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 7084306412609045069848) (lf 31339370061833) (lf 31339370061833)) (node (lf 5704851525) (lf 140752454746120) (lf 5704851525) (lf 5704851525)) (node (lf 15638257865) (lf 8707664920497642422284) (lf 15638257865) (lf 15638257865))) (node (node (lf 7379454317793767399556) (lf 107212585287704) (lf 1153051258388316202) (lf 7379454317793767399556)) (node (lf 103915460010125) (lf 819741997224280094) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028197556239) (lf 1098994318561935396) (lf 61028197556239) (lf 61028197556239)) (node (lf 62129722695761) (lf 6493992585651732906004) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97316511015049) (lf 1080963977066709046) (lf 8707908139066776682552) (lf 97316511015049)) (node (lf 1466419) (lf 8265042157312772997160) (lf 1466419) (lf 1466419)) (node (lf 729159) (lf 8707529810309797806088) (lf 729159) (lf 729159)) (node (lf 15638143161) (lf 96768432144426) (lf 15638143161) (lf 15638143161))) (node (node (lf 14832607373) (lf 711647914417700880) (lf 14832607373) (lf 14832607373)) (node (lf 12819341483) (lf 123153758814254) (lf 12819341483) (lf 12819341483)) (node (lf 141302345474257) (lf 1152999579327774732) (lf 141302345474257) (lf 141302345474257)) (node (lf 3506485) (lf 7674593222366639472676) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221601413) (lf 89619861889040) (lf 1044938478783889446) (lf 13221601413)) (node (lf 101716168319113) (lf 1008889885857529880) (lf 101716168319113) (lf 101716168319113)) (node (lf 8486430125394151096454) (lf 1044951121422778380) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449960491) (lf 1153025967607234572) (lf 7449960491) (lf 7449960491))) (node (node (lf 95117487743115) (lf 774711505823563816) (lf 1044938479454978096) (lf 95117487743115)) (node (lf 61026184060943) (lf 864777995511398430) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125265038) (lf 1071972721602969648) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507191877809) (lf 846773496901402644) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 107215269642304) (lf 140751448539216) (lf 12013723795)) (node (lf 1387172460663029780) (lf 7084369473998944649260) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 1827015) (lf 6493992579054663139336) (lf 1827015) (lf 1827015)) (node (lf 14093884496544902529118) (lf 130853695766576) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 999903581552427150) (lf 8855211853688846254096) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1548461) (lf 8855446061760190873654) (lf 1548461) (lf 1548461)) (node (lf 1990887) (lf 101164465455116) (lf 1990887) (lf 1990887)) (node (lf 3195205) (lf 846773497975144484) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 864770297789153296) (lf 1153052357631524902) (lf 13356032135)) (node (lf 10994736874783114616866) (lf 7600959361861928157208) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 128106595147913) (lf 14161412144) (lf 128106595147913) (lf 128106595147913)) (node (lf 892973) (lf 114358739402766) (lf 892973) (lf 892973))) (node (node (lf 113809185431691) (lf 878307491996762156) (lf 8781695110963702595632) (lf 113809185431691)) (node (lf 35737416622097) (lf 1008893186406088734) (lf 35737416622097) (lf 35737416622097)) (node (lf 7584096337) (lf 134155385405556) (lf 7584096337) (lf 7584096337)) (node (lf 9445818463007429755056) (lf 8707718968091217477652) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10671546515) (lf 123156241842260) (lf 8707908145663846449220) (lf 10671546515)) (node (lf 135802102669479) (lf 927836086876094508) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272217) (lf 7231916385199915925512) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 17181376568) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 7600923328666862616592) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12819292319) (lf 1008911878103760960) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 8707601870102859120652) (lf 6778560549) (lf 6778560549)) (node (lf 3375445) (lf 7674674287159932289060) (lf 3375445) (lf 3375445))))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 8707908128071660404772) (lf 1204357)) (node (lf 31339370061863) (lf 6346391613663047041048) (lf 31339370061863) (lf 31339370061863)) (node (lf 9445602264933595545776) (lf 1080987064327864416) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040911047) (lf 8781415867995595816972) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001325701) (lf 83567380381720) (lf 882808892466692138) (lf 92919001325701)) (node (lf 130304007577771) (lf 8264898036627138740254) (lf 130304007577771) (lf 130304007577771)) (node (lf 7315480645) (lf 950357388916310052) (lf 7315480645) (lf 7315480645)) (node (lf 131957436268774) (lf 90169885884436) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 44531361882121) (lf 131954482479150) (lf 8707908135768241799218) (lf 44531361882121)) (node (lf 132504104607917) (lf 7379517376979811090472) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069898670224) (lf 76974940848136) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577896681) (lf 129753378816036) (lf 16577896681) (lf 16577896681))) (node (node (lf 119309428007061) (lf 684626313834856464) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953443865) (lf 1008911876090232878) (lf 35737953443865) (lf 35737953443865)) (node (lf 794719) (lf 7674728314962298044424) (lf 794719) (lf 794719)) (node (lf 3326245) (lf 129757942218856) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483101701) (lf 3416479) (lf 846774597621006374) (lf 2483101701)) (node (lf 97318121824421) (lf 756688308737998872) (lf 97318121824421) (lf 97318121824421)) (node (lf 125357748953282) (lf 950349690724188172) (lf 125357748953282) (lf 125357748953282)) (node (lf 132506789388489) (lf 7231952416195958210572) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9597722763) (lf 107212987285534) (lf 7674647272159237783600) (lf 9597722763)) (node (lf 6936768500368374268044) (lf 1008893184392413214) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100949364644900102929465358) (lf 1004399485067329574) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992464) (lf 8707601874500905631764) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 114908697043081) (lf 900825489529700416) (lf 1153055657374416952) (lf 114908697043081)) (node (lf 16308953267) (lf 1080956277062533160) (lf 16308953267) (lf 16308953267)) (node (lf 974919) (lf 93467615510536) (lf 974919) (lf 974919)) (node (lf 1108019664322756792) (lf 129753781469226) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 14765490316) (lf 7084306408210998558736) (lf 14765490316) (lf 14765490316)) (node (lf 16845873323) (lf 864791189650931766) (lf 16845873323) (lf 16845873323)) (node (lf 1153045214564942040) (lf 6493920523659648335884) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3473719) (lf 6567806592340562624548) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1105927) (lf 878285499884830736) (lf 7231979452087373643814) (lf 1105927)) (node (lf 128105521225897) (lf 7379517368183718068248) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120437257) (lf 140751649472524) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726059) (lf 8707908114877520871436) (lf 15906726059) (lf 15906726059))) (node (node (lf 11611021453) (lf 864783498371137576) (lf 7231979457584931782704) (lf 11611021453)) (node (lf 61026049810447) (lf 7600959365160463040542) (lf 61026049810447) (lf 61026049810447)) (node (lf 6510223439) (lf 122608164421682) (lf 6510223439) (lf 6510223439)) (node (lf 141303419347153) (lf 1153018271562596372) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 5704458261) (lf 109964249694280) (lf 1099008064067895404) (lf 5704458261)) (node (lf 93694038668630720082395158) (lf 8855256905078282829868) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1630359) (lf 8560027915313891016712) (lf 1630359) (lf 1630359)) (node (lf 115457101795695841518534718) (lf 12617924658) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 417827) (lf 79170474721296) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 900825484228100160) (lf 35738356211743) (lf 35738356211743)) (node (lf 1925315) (lf 127552744914956) (lf 1925315) (lf 1925315)) (node (lf 3424585) (lf 8707655926492527198244) (lf 3424585) (lf 3424585)))) (node (node (node (lf 22541666230281) (lf 927820693310562320) (lf 7010555475006696325162) (lf 22541666230281)) (node (lf 15772000427) (lf 900803496814116888) (lf 15772000427) (lf 15772000427)) (node (lf 119310502109321) (lf 14966784056) (lf 119310502109321) (lf 119310502109321)) (node (lf 1080994218402152620) (lf 1153011674090078222) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113810124955787) (lf 1008913530458210348) (lf 9003074054247129382960) (lf 113810124955787)) (node (lf 26941055115281) (lf 7084324435803647606824) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750363153) (lf 1062972120357503038) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 1153029266679037972) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 131948912214083) (lf 8707908152260916215888) (lf 12282159239)) (node (lf 7010591510958326464662) (lf 1008900880974118956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 680011) (lf 9002803816279254106120) (lf 680011) (lf 680011)) (node (lf 3440913) (lf 15570796648) (lf 3440913) (lf 3440913))) (node (node (lf 30239724216359) (lf 864770301748576272) (lf 30239724216359) (lf 30239724216359)) (node (lf 1441187619047669808) (lf 8855365006862502707272) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241445) (lf 6272640659568023879692) (lf 15638241445) (lf 15638241445)) (node (lf 3490133) (lf 1153022670682914852) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 1204359) (lf 3211631) (lf 1153051257985663012) (lf 1204359)) (node (lf 57728185999399) (lf 7600770210677578252312) (lf 57728185999399) (lf 57728185999399)) (node (lf 1597507) (lf 950349690455752712) (lf 1597507) (lf 1597507)) (node (lf 62129453998121) (lf 6789194529629104635916) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 110511187435657) (lf 864780748853870616) (lf 140750106214442) (lf 110511187435657)) (node (lf 103915460059277) (lf 6715389548831227346974) (lf 103915460059277) (lf 103915460059277)) (node (lf 7315431437) (lf 116011094540324) (lf 7315431437) (lf 7315431437)) (node (lf 131407344877774) (lf 101165002326036) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10035389073414974177288) (lf 878307492667850806) (lf 1062952878501363768) (lf 10035389073414974177288)) (node (lf 132503030800529) (lf 8855256902879259574312) (lf 132503030800529) (lf 132503030800529)) (node (lf 1728707) (lf 6789032397843495747592) (lf 1728707) (lf 1728707)) (node (lf 16577798329) (lf 96768163708966) (lf 16577798329) (lf 16577798329))) (node (node (lf 7969822186296669536392) (lf 6198817656675055681552) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639145) (lf 1008916274136809518) (lf 12416639145) (lf 12416639145)) (node (lf 1843423) (lf 1153035862943596552) (lf 1843423) (lf 1843423)) (node (lf 3326247) (lf 130857722298476) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 8560118003799113007142) (lf 4630683653)) (node (lf 97318121824393) (lf 8264916047727113371672) (lf 97318121824393) (lf 97318121824393)) (node (lf 125357547602052) (lf 950357387305697292) (lf 125357547602052) (lf 125357547602052)) (node (lf 16175145161) (lf 882808890453426188) (lf 16175145161) (lf 16175145161))) (node (node (lf 13624270987) (lf 878307491057238046) (lf 7010591507102250238000) (lf 13624270987)) (node (lf 8707709974640019669132) (lf 7379517371482252951582) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912858300559) (lf 122608164356138) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312604388730732592) (lf 6494019607249497178132) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 936828446616682632) (lf 107215269298240) (lf 936856487249707076) (lf 936828446616682632)) (node (lf 7852204083) (lf 1080956278002286632) (lf 7852204083) (lf 7852204083)) (node (lf 1777875) (lf 12617580552) (lf 1777875) (lf 1777875)) (node (lf 1040507) (lf 97868346441776) (lf 1040507) (lf 1040507))) (node (node (lf 10551960965571011592206) (lf 8855193839290336739344) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16845791403) (lf 900819986669961270) (lf 16845791403) (lf 16845791403)) (node (lf 843843) (lf 8707529812508821061644) (lf 843843) (lf 843843)) (node (lf 3375425) (lf 7674611236765148987428) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 774698305241579536) (lf 8560226090190170095654) (lf 9597689991)) (node (lf 8560081976655523119240) (lf 8855256894083166552088) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135164195684672269221896) (lf 140752454795278) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16846250155) (lf 1153051256375050252) (lf 16846250155) (lf 16846250155))) (node (node (lf 25840603766799) (lf 1008898686447255592) (lf 7674728336952530599984) (lf 25840603766799)) (node (lf 91277957943850287122137102) (lf 900806795349000222) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 62127843434569) (lf 1099000916571226162) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419314353) (lf 9002812830075578630164) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1237015) (lf 109962102554696) (lf 7674728344649111994430) (lf 1237015)) (node (lf 105015777091763) (lf 864785692092792876) (lf 105015777091763) (lf 105015777091763)) (node (lf 6510288981) (lf 846767998537875464) (lf 6510288981) (lf 6510288981)) (node (lf 141303352131776) (lf 134152364916786) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1466531) (lf 7084369458605781860368) (lf 1466531) (lf 1466531)) (node (lf 69823350956063) (lf 927847081992372288) (lf 69823350956063) (lf 69823350956063)) (node (lf 8929278100447367282850) (lf 6272631652368769122316) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457357) (lf 846774597486788644) (lf 3457357) (lf 3457357)))) (node (node (node (lf 79791760605864921497911300) (lf 1008913528579162128) (lf 9002803834970951778346) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 1008889885857841176) (lf 26941055131661) (lf 26941055131661)) (node (lf 128107132035209) (lf 14161576004) (lf 128107132035209) (lf 128107132035209)) (node (lf 131957302001836) (lf 846773496498749454) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 927820697673220230) (lf 94568939765804) (lf 7674674294856513683506) (lf 927820697673220230)) (node (lf 62125695672337) (lf 8264916056523206393896) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 1062965523690389572) (lf 132505178595529) (lf 132505178595529)) (node (lf 958565) (lf 1153051256911921172) (lf 958565) (lf 958565))) (node (node (lf 31337759285257) (lf 1080987066810892384) (lf 1153051260938453072) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 1008900882987483180) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 614427) (lf 8560117987306438590472) (lf 614427) (lf 614427)) (node (lf 3375385) (lf 2097340) (lf 3375385) (lf 3375385))) (node (node (lf 100616656707719) (lf 8855337954478412857360) (lf 100616656707719) (lf 100616656707719)) (node (lf 1441187619047669808) (lf 8855446071655795523656) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443547845) (lf 8560036924712169029644) (lf 16443547845) (lf 16443547845)) (node (lf 3490135) (lf 1062952877159186468) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335435) (lf 3457393) (lf 6789194543922755797030) (lf 1335435)) (node (lf 57727649128485) (lf 711652312464211992) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 1044951121154342920) (lf 1614019) (lf 1614019)) (node (lf 13282160193960348811304) (lf 8707655913298387664908) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 7379382255801213173892) (lf 1008895936929988632) (lf 1153029268155433002) (lf 7379382255801213173892)) (node (lf 130304007577765) (lf 774706002963824670) (lf 130304007577765) (lf 130304007577765)) (node (lf 1495254455284170764) (lf 1004417077119418404) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 62129856946225) (lf 129752305074196) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10035389090457605734408) (lf 100066497560630) (lf 8707718987882426777656) (lf 10035389090457605734408)) (node (lf 1080961228892078224) (lf 8265006128515753967656) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12544308436063486623812) (lf 1152998479547695112) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16443580601) (lf 127554489745446) (lf 16443580601) (lf 16443580601))) (node (node (lf 2080595979) (lf 7084261372214724771856) (lf 2080595979) (lf 2080595979)) (node (lf 12953526425) (lf 123151745450030) (lf 12953526425) (lf 12953526425)) (node (lf 1585320401457315920) (lf 1153052355618258952) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3326251) (lf 17181868148) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 1153022670817132582) (lf 11074084997)) (node (lf 128104447402121) (lf 864774695634190360) (lf 128104447402121) (lf 128104447402121)) (node (lf 15503794375) (lf 1004407179904008204) (lf 15503794375) (lf 15503794375)) (node (lf 8855486620552901755048) (lf 1071960074803331084) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1140957195) (lf 1080953531370700830) (lf 8781478938181588418608) (lf 1140957195)) (node (lf 61026184060971) (lf 8855256897381701435422) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405532684431) (lf 950363986791481392) (lf 131405532684431) (lf 131405532684431)) (node (lf 132507192074449) (lf 9002776801278559600660) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 936845489248239752) (lf 1080969474624847936) (lf 140750643232836) (lf 936845489248239752)) (node (lf 3825508373) (lf 94563637510188) (lf 3825508373) (lf 3825508373)) (node (lf 1777815) (lf 129751499767816) (lf 1777815) (lf 1777815)) (node (lf 25502367860) (lf 107763951239216) (lf 25502367860) (lf 25502367860))) (node (node (lf 86441664369572064459407374) (lf 7084324422609508073488) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 137451571396778) (lf 8855364996966898057270) (lf 137451571396778) (lf 137451571396778)) (node (lf 1990885) (lf 91268860657676) (lf 1990885) (lf 1990885)) (node (lf 3506497) (lf 9002776810074652622884) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134610055) (lf 819744752043212816) (lf 1153049059096592422) (lf 10134610055)) (node (lf 1400875) (lf 864774696976515096) (lf 1400875) (lf 1400875)) (node (lf 114912455614661) (lf 14161313828) (lf 114912455614661) (lf 114912455614661)) (node (lf 925805) (lf 91268994875406) (lf 925805) (lf 925805))) (node (node (lf 43432789794823) (lf 92369916510248) (lf 8781587024572645507120) (lf 43432789794823)) (node (lf 62125695688749) (lf 1008893184392724510) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843434513) (lf 1099000916973879352) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445818464107210014896) (lf 9002839851673342902292) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10268893331) (lf 1080977167783411747) (lf 9003074061943710777406) (lf 10268893331)) (node (lf 105015777091751) (lf 7600959372857044434988) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288921) (lf 6789167505832317108232) (lf 6510288921) (lf 6510288921)) (node (lf 3547567) (lf 114361557975096) (lf 3547567) (lf 3547567))) (node (node (lf 95119098552453) (lf 8264961079325340647440) (lf 95119098552453) (lf 95119098552453)) (node (lf 69823216607263) (lf 1008911876090396736) (lf 69823216607263) (lf 69823216607263)) (node (lf 7047258181) (lf 846766899294666764) (lf 7047258181) (lf 7047258181)) (node (lf 3408207) (lf 9002812838871671652388) (lf 3408207) (lf 3408207)))) (node (node (node (lf 84122371432583) (lf 79173293465616) (lf 8707664936990316838954) (lf 84122371432583)) (node (lf 59926403964941) (lf 1008889887871205400) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 15839420524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856700463) (lf 1044938477173276686) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1187857) (lf 105564055535662) (lf 936852088532107314) (lf 1187857)) (node (lf 62126769446929) (lf 864783491727212584) (lf 62126769446929) (lf 62126769446929)) (node (lf 132505178595473) (lf 1062977069569114216) (lf 132505178595473) (lf 132505178595473)) (node (lf 8523800691) (lf 96768029491236) (lf 8523800691) (lf 8523800691))) (node (node (lf 84628054252196339615170568) (lf 131952335110256) (lf 9003074085033454960744) (lf 84628054252196339615170568)) (node (lf 3825655849) (lf 927841584031383598) (lf 3825655849) (lf 3825655849)) (node (lf 1810635) (lf 882808890184990728) (lf 1810635) (lf 1810635)) (node (lf 3359007) (lf 17181425726) (lf 3359007) (lf 3359007))) (node (node (lf 1035920284480454790) (lf 8855364976076177129488) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 106115691389105) (lf 1080977167783460942) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449944167) (lf 6567806579146423091212) (lf 7449944167) (lf 7449944167)) (node (lf 3440993) (lf 8707718976887310499876) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3195235) (lf 8560226089090658467876) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1008885489824694288) (lf 31338833174565) (lf 31338833174565)) (node (lf 141300197728433) (lf 1080987063388209236) (lf 141300197728433) (lf 141300197728433)) (node (lf 15638257863) (lf 7674611223571009454092) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261111943) (lf 878288798956634136) (lf 8560118005998136262698) (lf 110512261111943)) (node (lf 11068532859376786243596) (lf 7084306415907579953182) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 15772278987) (lf 1004393987374891044) (lf 15772278987) (lf 15772278987)) (node (lf 110620845065368920025317422) (lf 1153049057485979662) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 44531361898505) (lf 123151745310766) (lf 8707718984583891894322) (lf 44531361898505)) (node (lf 97318390276241) (lf 1080956277062221864) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898670280) (lf 1099008065611399276) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2023607) (lf 107763145932836) (lf 2023607) (lf 2023607))) (node (node (lf 101715094462601) (lf 684626311284719632) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362543145) (lf 900825483422728238) (lf 4362543145) (lf 4362543145)) (node (lf 2056395) (lf 140750105935880) (lf 2056395) (lf 2056395)) (node (lf 3522847) (lf 127557308317776) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3219847) (lf 8707655927592038826022) (lf 1089541)) (node (lf 57728186064937) (lf 7600815246673852039192) (lf 57728186064937) (lf 57728186064937)) (node (lf 6778593349) (lf 950340894631034892) (lf 6778593349) (lf 6778593349)) (node (lf 15638257833) (lf 9002812825677532119052) (lf 15638257833) (lf 15638257833))) (node (node (lf 1006739467) (lf 878294296917508126) (lf 1153055656434892842) (lf 1006739467)) (node (lf 130304812884133) (lf 864777994169073694) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197523471) (lf 1099000915631702052) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129722695729) (lf 6567779561946705330196) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114908697059465) (lf 1080971125167358006) (lf 1153049060304551992) (lf 114908697059465)) (node (lf 3691405331) (lf 900812292907139112) (lf 3691405331) (lf 3691405331)) (node (lf 974937) (lf 1153002877594271752) (lf 974937) (lf 974937)) (node (lf 1153056760913527000) (lf 97867943788586) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 12617678988) (lf 6346436645261274316816) (lf 12617678988) (lf 12617678988)) (node (lf 16845889725) (lf 131949851967534) (lf 16845889725) (lf 16845889725)) (node (lf 141302345441489) (lf 81373255860236) (lf 141302345441489) (lf 141302345441489)) (node (lf 3359031) (lf 8560036937906308562980) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074183301) (lf 107213658325027) (lf 1071960076548161574) (lf 11074183301)) (node (lf 128105521160357) (lf 1080947480969199640) (lf 128105521160357) (lf 128105521160357)) (node (lf 1646665) (lf 1044957718492545036) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 8707745985290935238668) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 878296496611885096) (lf 1062952877964492848) (lf 11610988683)) (node (lf 34637770743847) (lf 8265006123018195828766) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092016033906830) (lf 1098994319367241776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419347177) (lf 7231916391796985692180) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 945853788350218387) (lf 927851485340483656) (lf 1062977068025610344) (lf 945853788350218387)) (node (lf 1499191) (lf 7600878308063751618604) (lf 1499191) (lf 1499191)) (node (lf 2023647) (lf 6789140484234552836104) (lf 2023647) (lf 2023647)) (node (lf 14093884496544902398014) (lf 134152230699056) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 303139) (lf 774698309201002512) (lf 303139) (lf 303139)) (node (lf 12953559213) (lf 1008906380545622070) (lf 12953559213) (lf 12953559213)) (node (lf 1892547) (lf 12617613324) (lf 1892547) (lf 1892547)) (node (lf 3342661) (lf 7010555471708161441828) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 878307490117713936) (lf 6567833617236861780010) (lf 7305658333200028598407)) (node (lf 90068884478223274941366282) (lf 900803493995544600) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119311039013061) (lf 14966718512) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507057873069) (lf 129751902421006) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 87420906365063) (lf 94568939421740) (lf 9003056039848619868208) (lf 87420906365063)) (node (lf 62126769446959) (lf 1080950780444147742) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510223377) (lf 17181597884) (lf 6510223377) (lf 6510223377)) (node (lf 1990771) (lf 1153025968144105492) (lf 1990771) (lf 1990771))) (node (node (lf 12282159251) (lf 123151745450051) (lf 8781713136357328388164) (lf 12282159251)) (node (lf 105015642841255) (lf 8265069181109560524844) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777865) (lf 7674638242969750470664) (lf 1777865) (lf 1777865)) (node (lf 3293455) (lf 12752224318) (lf 3293455) (lf 3293455))) (node (node (lf 1026913085091496068) (lf 864770298930003984) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 105565935550622) (lf 1080969472141819968) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906709733) (lf 8781388846397831544844) (lf 15906709733) (lf 15906709733)) (node (lf 3391829) (lf 8560118002699601379364) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1335429) (lf 3309929) (lf 1153049058962374692) (lf 1335429)) (node (lf 26940786663433) (lf 711652307095502872) (lf 26940786663433) (lf 26940786663433)) (node (lf 1153027620231151800) (lf 950336496316022792) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040911015) (lf 9002776796880513089548) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187370117) (lf 107212584632344) (lf 936852087995236394) (lf 110511187370117)) (node (lf 103915460059301) (lf 8855193846986918133790) (lf 103915460059301) (lf 103915460059301)) (node (lf 7315529797) (lf 1004400584444756004) (lf 7315529797) (lf 7315529797)) (node (lf 1080995317913796814) (lf 93468420816916) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 44533509398541) (lf 10939777070) (lf 9003074055346641010738) (lf 44533509398541)) (node (lf 132503030833297) (lf 7600878305864728363048) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898621072) (lf 6124949611188743929864) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16577896633) (lf 134151425392676) (lf 16577896633) (lf 16577896633))) (node (node (lf 828746454143238280) (lf 8264825971336519286800) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115288719513) (lf 1080969471201902638) (lf 106115288719513) (lf 106115288719513)) (node (lf 778319) (lf 8707745983091911983112) (lf 778319) (lf 778319)) (node (lf 3162407) (lf 130857453863016) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630585349) (lf 3441021) (lf 8707664934791293583398) (lf 4630585349)) (node (lf 101716168335525) (lf 7084324427007554584600) (lf 101716168335525) (lf 101716168335525)) (node (lf 109964384813188) (lf 950350790235832332) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638241481) (lf 8560117989505461846028) (lf 15638241481) (lf 15638241481))) (node (node (lf 11476770955) (lf 819744752982736926) (lf 8707664940288851722288) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 1080950779504082974) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644900102929432590) (lf 1044957720237375526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577312605488510992432) (lf 9002749779680795328532) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 114910844559501) (lf 900827140743299136) (lf 1044939579771912254) (lf 114910844559501)) (node (lf 1089971177395601554) (lf 92367433138216) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 581655) (lf 96766150443016) (lf 581655) (lf 581655)) (node (lf 1153056760108089528) (lf 130853293113386) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 120958896734348) (lf 7379454313390888255504) (lf 120958896734348) (lf 120958896734348)) (node (lf 12819259563) (lf 8265006136212335362102) (lf 12819259563) (lf 12819259563)) (node (lf 1153045214564909264) (lf 6567707499954620760076) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3506487) (lf 6789167521225479897124) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006706695) (lf 711647910458277904) (lf 8781505954281794551846) (lf 1006706695)) (node (lf 128104984289417) (lf 7600878297068635340824) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 140752454778892) (lf 57729259970569) (lf 57729259970569)) (node (lf 16846282987) (lf 1153049057351761932) (lf 16846282987) (lf 16846282987))) (node (node (lf 11610988677) (lf 878307491728326696) (lf 8707718983484380266544) (lf 11610988677)) (node (lf 61027123585063) (lf 900806792530427934) (lf 61027123585063) (lf 61027123585063)) (node (lf 7583965263) (lf 1004417078058942514) (lf 7583965263) (lf 7583965263)) (node (lf 141303419347121) (lf 6789203541226405904404) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10268876947) (lf 1008916278633300040) (lf 140753327587436) (lf 10268876947)) (node (lf 93696104730989123407855654) (lf 819749698637578284) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023575) (lf 1153011673687425032) (lf 2023575) (lf 2023575)) (node (lf 17248952545) (lf 104465550524466) (lf 17248952545) (lf 17248952545))) (node (node (lf 1351843) (lf 1008885487811018768) (lf 1351843) (lf 1351843)) (node (lf 69823350956087) (lf 8265042170506912530496) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925283) (lf 129751768203276) (lf 1925283) (lf 1925283)) (node (lf 3457353) (lf 9002803831672416895012) (lf 3457353) (lf 3457353)))) (node (node (node (lf 40133852274697) (lf 89619862028304) (lf 7231916403891613597738) (lf 40133852274697)) (node (lf 1053936882281627786) (lf 8265069170114444247064) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128106595131529) (lf 1728700) (lf 128106595131529) (lf 128106595131529)) (node (lf 1080994218402152620) (lf 846767998940528654) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113810124955783) (lf 1080958476085461027) (lf 1153051258790969392) (lf 113810124955783)) (node (lf 62125695672361) (lf 7379472340983537303592) (lf 62125695672361) (lf 62125695672361)) (node (lf 62127843385361) (lf 140751649882174) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846315699) (lf 1153035863748902932) (lf 16846315699) (lf 16846315699))) (node (node (lf 6715326495144419672198) (lf 131954482479188) (lf 8781695128555888640080) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 1080958476085788716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1007699) (lf 1153018270757289992) (lf 1007699) (lf 1007699)) (node (lf 3457297) (lf 15839232108) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120685952419553314) (lf 7600959357463881646096) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1441187619047669808) (lf 927851482857455688) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 6494001588452941152268) (lf 16443613413) (lf 16443613413)) (node (lf 3539285) (lf 882808892064038948) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1335431) (lf 3342703) (lf 1153055656032239652) (lf 1335431)) (node (lf 57727112241161) (lf 711652309645639704) (lf 57727112241161) (lf 57727112241161)) (node (lf 565315) (lf 1004392885984198664) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 846773496364531724) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 110512261177481) (lf 878307490654584856) (lf 8707718980185845383210) (lf 110512261177481)) (node (lf 130303739125901) (lf 7084324430306089467934) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495254455284219972) (lf 122608164306980) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 1974385) (lf 12617678868) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429028706310520840) (lf 900819991971561526) (lf 1071960077756121144) (lf 82209907429028706310520840)) (node (lf 132504104607889) (lf 819747499614322728) (lf 132504104607889) (lf 132504104607889)) (node (lf 1990867) (lf 846753704886501384) (lf 1990867) (lf 1990867)) (node (lf 17248985321) (lf 101166210285606) (lf 17248985321) (lf 17248985321))) (node (node (lf 972878684850667656) (lf 6346391609265000529936) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12416639129) (lf 109959619084334) (lf 12416639129) (lf 12416639129)) (node (lf 1827023) (lf 1153049057083326472) (lf 1827023) (lf 1827023)) (node (lf 3162411) (lf 134156257230956) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 8707691956389057855526) (lf 4630814725)) (node (lf 128104984289447) (lf 8855211858086892765208) (lf 128104984289447) (lf 128104984289447)) (node (lf 1630279) (lf 950360685840629772) (lf 1630279) (lf 1630279)) (node (lf 16175145129) (lf 936852085981970444) (lf 16175145129) (lf 16175145129))) (node (node (lf 13624500363) (lf 900827138461597726) (lf 7674674293757002055728) (lf 13624500363)) (node (lf 8707709976289488437388) (lf 7600878300367170224158) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 131405666967751) (lf 950360688256548912) (lf 131405666967751) (lf 131405666967751)) (node (lf 141303419363565) (lf 6567806583544469602324) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7674638247921714299016) (lf 1008911880586788928) (lf 1044942878306795588) (lf 7674638247921714299016)) (node (lf 3422855189) (lf 864785690750468140) (lf 3422855189) (lf 3422855189)) (node (lf 1827033) (lf 107761266884616) (lf 1827033) (lf 1827033)) (node (lf 2056435) (lf 101166881374256) (lf 2056435) (lf 2056435))) (node (node (lf 10551960982613777399830) (lf 756683910691487760) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 104466222563498) (lf 8265042165009354391606) (lf 104466222563498) (lf 104466222563498)) (node (lf 106994141370981130044981282) (lf 9002677717688710758412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408193) (lf 8560054952304818077732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 79169333870608) (lf 8707800042780114944038) (lf 10134560903)) (node (lf 8560118005452542083208) (lf 819738703521300504) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527523827993837576) (lf 14966489108) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15772246187) (lf 1153052355886694412) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 1008913530189774888) (lf 8707746005082144538672) (lf 43432789811215)) (node (lf 1450033) (lf 8265069173412979130398) (lf 1450033) (lf 1450033)) (node (lf 44535523123217) (lf 1004417078461595704) (lf 44535523123217) (lf 44535523123217)) (node (lf 132506789224625) (lf 1153019371074240532) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080579607) (lf 109964250038344) (lf 8707746012778725933118) (lf 2080579607)) (node (lf 101717107957927) (lf 8265006130714777223212) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385289) (lf 8560036922513145774088) (lf 5973385289) (lf 5973385289)) (node (lf 3195139) (lf 17181327410) (lf 3195139) (lf 3195139))) (node (node (lf 1351717) (lf 7379517363785671557136) (lf 1351717) (lf 1351717)) (node (lf 34638307647519) (lf 8265069192104676802624) (lf 34638307647519) (lf 34638307647519)) (node (lf 1876069) (lf 6493992581253686394892) (lf 1876069) (lf 1876069)) (node (lf 3490125) (lf 7231925407792333471780) (lf 3490125) (lf 3490125)))) (node (node (node (lf 79791760605869319544422404) (lf 1080943082922598416) (lf 1153018273038991402) (lf 79791760605869319544422404)) (node (lf 59926672416811) (lf 1080947480969510936) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769540) (lf 14161674320) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1957999) (lf 7010555459613533536270) (lf 1957999) (lf 1957999))) (node (node (lf 927828394321764490) (lf 107213927465004) (lf 8707691962986127622194) (lf 927828394321764490)) (node (lf 35737416572945) (lf 8855211866882985787432) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858284177) (lf 140751649931332) (lf 114912858284177) (lf 114912858284177)) (node (lf 958549) (lf 1153055654958497812) (lf 958549) (lf 958549))) (node (node (lf 10330428896601853558792) (lf 1080987068958376032) (lf 1153052360450097232) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 1080958477025542188) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1007643) (lf 8707691939896383438856) (lf 1007643) (lf 1007643)) (node (lf 3408153) (lf 107764890763326) (lf 3408153) (lf 3408153))) (node (node (lf 127005875314855) (lf 900799098767605776) (lf 127005875314855) (lf 127005875314855)) (node (lf 175926222979120) (lf 1008916276150272072) (lf 175926222979120) (lf 175926222979120)) (node (lf 16443547813) (lf 8707610877302113878028) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 1071960076413943844) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597579) (lf 3482023) (lf 846773498109362214) (lf 1597579)) (node (lf 31338833158153) (lf 6346436649659320827928) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 1044957718224109576) (lf 1630403) (lf 1630403)) (node (lf 13282160193960214593576) (lf 9002803818478277361676) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 7379454313395251101828) (lf 1008913529116033048) (lf 8707800044979138199594) (lf 7379454313395251101828)) (node (lf 103915728511117) (lf 8264916051025648255006) (lf 103915728511117) (lf 103915728511117)) (node (lf 1695823) (lf 1044951123033391140) (lf 1695823) (lf 1695823)) (node (lf 62129856913489) (lf 134150351650836) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 79724190736521) (lf 107214598209590) (lf 8781505964177399201848) (lf 79724190736521)) (node (lf 1080969475564863632) (lf 8855301938875533361192) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 12544182333624451366932) (lf 78074452492296) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17248887001) (lf 129753513033766) (lf 17248887001) (lf 17248887001))) (node (node (lf 12684796045) (lf 711647911599128592) (lf 12684796045) (lf 12684796045)) (node (lf 12416524441) (lf 131948912214062) (lf 12416524441) (lf 12416524441)) (node (lf 1585320401457315920) (lf 1153055654153191432) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3391789) (lf 6494001601647080685604) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 855787294433984550) (lf 13221568645)) (node (lf 101716705222821) (lf 900803493190025240) (lf 101716705222821) (lf 101716705222821)) (node (lf 13490512007) (lf 950367282910494732) (lf 13490512007) (lf 13490512007)) (node (lf 1925227) (lf 1098981672567603212) (lf 1925227) (lf 1925227))) (node (node (lf 3020038157) (lf 1080971123556745246) (lf 9002839867066505691184) (lf 3020038157)) (node (lf 34637904994343) (lf 819742002056183838) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 1044951123838697520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192074417) (lf 1153014973027663892) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3422724115) (lf 1080969471201927232) (lf 1044949475376562256) (lf 3422724115)) (node (lf 7852204069) (lf 1008900880973807660) (lf 7852204069) (lf 7852204069)) (node (lf 1728711) (lf 134149546344456) (lf 1728711) (lf 1728711)) (node (lf 25502367852) (lf 114361021104176) (lf 25502367852) (lf 25502367852))) (node (node (lf 122056462221454) (lf 7379472327789397770256) (lf 122056462221454) (lf 122056462221454)) (node (lf 137451705614506) (lf 1008906378532257846) (lf 137451705614506) (lf 137451705614506)) (node (lf 1876163) (lf 93467883945996) (lf 1876163) (lf 1876163)) (node (lf 3522881) (lf 1153014974101405732) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208351879) (lf 819734301515366416) (lf 8781713119864653971494) (lf 11208351879)) (node (lf 25841543503883) (lf 8265006119719660945432) (lf 25841543503883) (lf 25841543503883)) (node (lf 110514274869385) (lf 14966620196) (lf 110514274869385) (lf 110514274869385)) (node (lf 7584194605) (lf 93468018163726) (lf 7584194605) (lf 7584194605))) (node (node (lf 43433863667727) (lf 107213659029544) (lf 9002947953457562779696) (lf 43433863667727)) (node (lf 35737416622121) (lf 1080950779504394270) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510223433) (lf 116011228954686) (lf 6510223433) (lf 6510223433)) (node (lf 8892402629997261095088) (lf 1153022669609173012) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671562903) (lf 1080977167783411779) (lf 1153051259730493502) (lf 10671562903)) (node (lf 105015777091735) (lf 8265042159511796252716) (lf 105015777091735) (lf 105015777091735)) (node (lf 5973286937) (lf 846770197561163784) (lf 5973286937) (lf 5973286937)) (node (lf 3178761) (lf 127555697705016) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 8855256889685120040976) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575607) (lf 1080969471202066496) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 7010501415318493364236) (lf 7047258149) (lf 7047258149)) (node (lf 3440975) (lf 1153019372147982372) (lf 3440975) (lf 3440975)))) (node (node (node (lf 92918464454791) (lf 107212048416784) (lf 9002812842170206535722) (lf 92918464454791)) (node (lf 26941055082509) (lf 1080947481909264408) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769480) (lf 15839518828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438324303) (lf 1062952875682791438) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 9346855575561) (lf 107215269134382) (lf 1062952878098710578) (lf 9346855575561)) (node (lf 91882494649641645491191848) (lf 900812289283047464) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 132506252353737) (lf 1071984268823871592) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523800679) (lf 97867541135396) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573028832560988168) (lf 131954482593904) (lf 1153051262549065832) (lf 10330573028832560988168)) (node (lf 3825655833) (lf 100061195714606) (lf 3825655833) (lf 3825655833)) (node (lf 2056413) (lf 936852085713534984) (lf 2056413) (lf 2056413)) (node (lf 3408159) (lf 114362363281476) (lf 3408159) (lf 3408159))) (node (node (lf 8486322021408760414342) (lf 1008885487811330064) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 141300197744825) (lf 113258154065998) (lf 141300197744825) (lf 141300197744825)) (node (lf 7047274535) (lf 6789167508031340363788) (lf 7047274535) (lf 7047274535)) (node (lf 3473761) (lf 1153025969217847332) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 1106053) (lf 3309923) (lf 8707800041680603316260) (lf 1106053)) (node (lf 22542605918217) (lf 1080943083862753296) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197695665) (lf 123153758814292) (lf 141300197695665) (lf 141300197695665)) (node (lf 15638257831) (lf 8560054939110678544396) (lf 15638257831) (lf 15638257831))) (node (node (lf 84122371432581) (lf 756694357796782104) (lf 8707691958588081111082) (lf 84122371432581)) (node (lf 97318390292645) (lf 7600815249972386922526) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893197963) (lf 950356289404665892) (lf 13893197963) (lf 13893197963)) (node (lf 132507192090831) (lf 1153051256509267982) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 44533509398543) (lf 123158389325870) (lf 1153025970157371442) (lf 44533509398543)) (node (lf 132503030833321) (lf 92367432826920) (lf 132503030833321) (lf 132503030833321)) (node (lf 1008921229322158224) (lf 140753327775852) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577880247) (lf 114360215797796) (lf 16577880247) (lf 16577880247))) (node (node (lf 101715094446217) (lf 6715299469142098378768) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362543129) (lf 927847081589604398) (lf 4362543129) (lf 4362543129)) (node (lf 1126021967398977738) (lf 7231979435594699227144) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 3178789) (lf 129756331606096) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3375485) (lf 9002803832771928522790) (lf 872488965)) (node (lf 57727649128457) (lf 756688305919426584) (lf 57727649128457) (lf 57727649128457)) (node (lf 97926681115941660810297348) (lf 14161117196) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608430249) (lf 846777894411108364) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 2885787659) (lf 878296495940796446) (lf 6789203556619568693296) (lf 2885787659)) (node (lf 130303739076749) (lf 900806791724908574) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 140751649669156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722499121) (lf 6789140490831622602772) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559503) (lf 100066497904694) (lf 9003074058645175894072) (lf 114910844559503)) (node (lf 7717969971) (lf 8265069178910537269288) (lf 7717969971) (lf 7717969971)) (node (lf 729111) (lf 90169080578056) (lf 729111) (lf 729111)) (node (lf 1153056760913526968) (lf 12617859114) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 14765162636) (lf 756683905322778640) (lf 14765162636) (lf 14765162636)) (node (lf 12685041835) (lf 7379562420672666271798) (lf 12685041835) (lf 12685041835)) (node (lf 9445746397716005191888) (lf 6051198665889813790732) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3408183) (lf 1153012775078117412) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221666949) (lf 13086605347) (lf 1098981674312433702) (lf 13221666949)) (node (lf 128104447385737) (lf 83571339804696) (lf 128104447385737) (lf 128104447385737)) (node (lf 44535120453641) (lf 1062965519932293132) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846266603) (lf 8707800028486463782924) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731940485) (lf 107213658374184) (lf 1098981674983522352) (lf 9731940485)) (node (lf 25841409253391) (lf 8855301933377975222302) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 950360688390766642) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 8707655917696434176020) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1220629) (lf 927851487487967304) (lf 1071984267280367720) (lf 1220629)) (node (lf 31339772796967) (lf 819749695819005996) (lf 31339772796967) (lf 31339772796967)) (node (lf 1826967) (lf 846766899026231304) (lf 1826967) (lf 1826967)) (node (lf 14093884496544365527102) (lf 17181311024) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 319523) (lf 819734300642885648) (lf 319523) (lf 319523)) (node (lf 1564735) (lf 1080963974583681078) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 107761535320076) (lf 1892515) (lf 1892515)) (node (lf 3375433) (lf 7674638258362913259556) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1122313) (lf 900799095143686160) (lf 6789194546121779052586) (lf 1122313)) (node (lf 10994736874783047434250) (lf 8265042148516679974936) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 128107132035269) (lf 14161428530) (lf 128107132035269) (lf 128107132035269)) (node (lf 132507057823917) (lf 130851414065166) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113809185431687) (lf 107213927120940) (lf 1153049059767681072) (lf 113809185431687)) (node (lf 62125695688721) (lf 774711497971826728) (lf 62125695688721) (lf 62125695688721)) (node (lf 7583965201) (lf 17181696188) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 8707745989688981749780) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671546503) (lf 123158389325908) (lf 9003074065242245660740) (lf 10671546503)) (node (lf 135801968418983) (lf 8855364991469339918380) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564270233) (lf 8560081958509419560968) (lf 14564270233) (lf 14564270233)) (node (lf 3375377) (lf 13154877508) (lf 3375377) (lf 3375377))) (node (node (lf 1026915284114751620) (lf 8265006115321614434320) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1581121) (lf 927851480038883400) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 9002749775282748817420) (lf 16443580645) (lf 16443580645)) (node (lf 3424597) (lf 8707691955289546227748) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1597573) (lf 3342697) (lf 8781713118765142343716) (lf 1597573)) (node (lf 57727649128487) (lf 6715326495137909162008) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231151792) (lf 1004379691844468744) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15503777959) (lf 1153014972490792972) (lf 15503777959) (lf 15503777959))) (node (node (lf 110512261111941) (lf 819744752580083736) (lf 1044938479052324906) (lf 110512261111941)) (node (lf 95119232770189) (lf 756691607272882206) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436383245) (lf 950360687451242532) (lf 5436383245) (lf 5436383245)) (node (lf 131957436268750) (lf 96766955749396) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 44533509398537) (lf 13087260718) (lf 1153055656971763762) (lf 44533509398537)) (node (lf 106114751733905) (lf 819747496795750440) (lf 106114751733905) (lf 106114751733905)) (node (lf 696403) (lf 6272523563778688778248) (lf 696403) (lf 696403)) (node (lf 17249001705) (lf 17181212708) (lf 17249001705) (lf 17249001705))) (node (node (lf 972861642219094152) (lf 8855121781696298680336) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953526455) (lf 105561572507694) (lf 12953526455) (lf 12953526455)) (node (lf 1040479) (lf 1153029265873731592) (lf 1040479) (lf 1040479)) (node (lf 3211559) (lf 134155988795496) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1409392645) (lf 3473789) (lf 846777896155938854) (lf 1409392645)) (node (lf 92919941079177) (lf 7600833261072361553944) (lf 92919941079177) (lf 92919941079177)) (node (lf 1026930679425286276) (lf 1004393985764278284) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241449) (lf 8707691942095406694412) (lf 15638241449) (lf 15638241449))) (node (node (lf 13624254603) (lf 878301993499017246) (lf 9002812845468741419056) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 86869874688030) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100949364644899552838074382) (lf 1062965521677123622) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 13577312605488510795824) (lf 1153011674492731412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 114910844559497) (lf 927848738507571264) (lf 1062953978281427006) (lf 114910844559497)) (node (lf 3825623077) (lf 8855446054063609479208) (lf 3825623077) (lf 3825623077)) (node (lf 974871) (lf 97865662087176) (lf 974871) (lf 974871)) (node (lf 1153055660596461752) (lf 134151828045866) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 1302559) (lf 756683907872915472) (lf 1302559) (lf 1302559)) (node (lf 16845889715) (lf 8855301946572114755638) (lf 16845889715) (lf 16845889715)) (node (lf 843877) (lf 6789068428839538032652) (lf 843877) (lf 843877)) (node (lf 3522871) (lf 846770199440212004) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2617319431) (lf 878288798419763216) (lf 7674728331454972461094) (lf 2617319431)) (node (lf 6789194545579406164104) (lf 819738700702728216) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874249) (lf 950356287928270862) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943819) (lf 8781713105571002810380) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 900827139132686376) (lf 8781505959779352690736) (lf 774698310208405636)) (node (lf 61026049777679) (lf 8265042151815214858270) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465169) (lf 1062965522482430002) (lf 5436465169) (lf 5436465169)) (node (lf 132507057660081) (lf 846774596413046804) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268876933) (lf 1008916280780783688) (lf 140753461805166) (lf 10268876933)) (node (lf 93696104730989123407855638) (lf 7379562415175108132908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002143725928598) (lf 6494001586253917896712) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17248952513) (lf 114361155321906) (lf 17248952513) (lf 17248952513))) (node (node (lf 1368227) (lf 1080943082922688528) (lf 1368227) (lf 1368227)) (node (lf 35738356146207) (lf 8855337980866691924032) (lf 35738356146207) (lf 35738356146207)) (node (lf 1990851) (lf 134149814779916) (lf 1990851) (lf 1990851)) (node (lf 3375437) (lf 1153018272636338212) (lf 3375437) (lf 3375437)))) (node (node (node (lf 40134926016521) (lf 107212048072720) (lf 8560081977201117233194) (lf 40134926016521)) (node (lf 1417261) (lf 8855364980474223640600) (lf 1417261) (lf 1417261)) (node (lf 128107668971721) (lf 1827004) (lf 128107668971721) (lf 128107668971721)) (node (lf 131957302050988) (lf 7010510423617259749390) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 711647915559436422) (lf 1080958476085649452) (lf 1153052358302613552) (lf 711647915559436422)) (node (lf 35737416605713) (lf 7600833269868454576168) (lf 35737416605713) (lf 35737416605713)) (node (lf 62128917192721) (lf 140752455188542) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007157) (lf 8707908119275567382548) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 10939777108) (lf 1153049061915164752) (lf 1253401)) (node (lf 9076653869361651925142) (lf 94566456393772) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 679963) (lf 8707664918298619166728) (lf 679963) (lf 679963)) (node (lf 3490065) (lf 15973449838) (lf 3490065) (lf 3490065))) (node (node (lf 88859811084653856798556166) (lf 900799095949033488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926223028280) (lf 1008916274136907848) (lf 175926223028280) (lf 175926223028280)) (node (lf 15906676933) (lf 6789149493632830849036) (lf 15906676933) (lf 15906676933)) (node (lf 3359063) (lf 936852087592583204) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597575) (lf 3375473) (lf 6494019617145101828134) (lf 1597575)) (node (lf 31339370061861) (lf 8264852997332330070040) (lf 31339370061861) (lf 31339370061861)) (node (lf 581699) (lf 950356287525617672) (lf 581699) (lf 581699)) (node (lf 108807456308923179341512744) (lf 7231916387398939181068) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 110512261243017) (lf 900827138058944536) (lf 1153025969620500522) (lf 110512261243017)) (node (lf 103915728511141) (lf 7379472335485979164702) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495239061718728716) (lf 1004407181514620964) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 62129856946281) (lf 114359142055956) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10035389090457605750796) (lf 900827140072210486) (lf 1098981675520393272) (lf 10035389090457605750796)) (node (lf 864788446778294416) (lf 7600923341861002149928) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1728659) (lf 8559919828922833928200) (lf 1728659) (lf 1728659)) (node (lf 17248985305) (lf 12617826342) (lf 17248985305) (lf 17248985305))) (node (node (lf 972878684850651272) (lf 711647909048991760) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 106115288604825) (lf 113255335444526) (lf 106115288604825) (lf 106115288604825)) (node (lf 1826975) (lf 9003074032256896827400) (lf 1826975) (lf 1826975)) (node (lf 3195179) (lf 17181802604) (lf 3195179) (lf 3195179)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 8781478932684030279718) (lf 9463472261)) (node (lf 101716168335497) (lf 774702707247513624) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302198343) (lf 1004403881369075724) (lf 5302198343) (lf 5302198343)) (node (lf 132506789159081) (lf 1044938477039058956) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 909820592747806859) (lf 927848736225869854) (lf 8560118009296671146032) (lf 909820592747806859)) (node (lf 26941189349415) (lf 819741999237611550) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858267791) (lf 116011094638640) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192107217) (lf 6789167512429386874900) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 936845489248256140) (lf 1008913531800387648) (lf 1062957276816310340) (lf 936845489248256140)) (node (lf 7852154917) (lf 900814488306303020) (lf 7852154917) (lf 7852154917)) (node (lf 1777863) (lf 114358336749576) (lf 1777863) (lf 1777863)) (node (lf 2056427) (lf 12617908272) (lf 2056427) (lf 2056427))) (node (node (lf 10551960982613777399822) (lf 774698303832293392) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 137451705696434) (lf 8855337975369133785142) (lf 137451705696434) (lf 137451705696434)) (node (lf 1892581) (lf 1153002877862707212) (lf 1892581) (lf 1892581)) (node (lf 3440961) (lf 8707628904894762926116) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 107212047761424) (lf 9002947947960004640806) (lf 11208302727)) (node (lf 8560118009301034123400) (lf 7379562404179991855128) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485877768) (lf 950356288330924052) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9224444023324234301610) (lf 8707529813608332689422) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 43433863553039) (lf 1080956277062172707) (lf 8560226095687728234544) (lf 43433863553039)) (node (lf 35737416622125) (lf 8855364983772758523934) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 1062965522885083192) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419117745) (lf 846777894947979284) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 3691192343) (lf 113262784577614) (lf 1153029269497610302) (lf 3691192343)) (node (lf 101717107957911) (lf 8855301941074556616748) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 1153012773199069192) (lf 5973385241) (lf 5973385241)) (node (lf 3293443) (lf 12617973816) (lf 3293443) (lf 3293443))) (node (node (lf 3020234789) (lf 7600878292670588829712) (lf 3020234789) (lf 3020234789)) (node (lf 69823216672815) (lf 8855365002464456196160) (lf 69823216672815) (lf 69823216672815)) (node (lf 7315726437) (lf 6567779557548658819084) (lf 7315726437) (lf 7315726437)) (node (lf 3539277) (lf 7674647265562168016932) (lf 3539277) (lf 3539277)))) (node (node (node (lf 79791760605869320014209030) (lf 1080943082922860560) (lf 6789203553321033809962) (lf 79791760605869320014209030)) (node (lf 24741897609229) (lf 83571340115992) (lf 24741897609229) (lf 24741897609229)) (node (lf 7969930299079227113608) (lf 14966980688) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826572574799) (lf 1153018271159943182) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 927828394321764486) (lf 100066497314862) (lf 9002839868166017318962) (lf 927828394321764486)) (node (lf 62126769446953) (lf 774711503340535848) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353743) (lf 140752455237700) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443654372) (lf 91270471270436) (lf 16443654372) (lf 16443654372))) (node (node (lf 10330573011789929414664) (lf 123156242088032) (lf 1153055658985029712) (lf 10330573011789929414664)) (node (lf 1515577) (lf 864791188308672558) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 1153022668803866632) (lf 1827037) (lf 1827037)) (node (lf 3424537) (lf 129755123646526) (lf 3424537) (lf 3424537))) (node (node (lf 819747502366670982) (lf 927820693713305616) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 106115691421873) (lf 1080973870188331080) (lf 106115691421873) (lf 106115691421873)) (node (lf 15369543845) (lf 1153012773467504652) (lf 15369543845) (lf 15369543845)) (node (lf 3375457) (lf 1098981674178215972) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1335443) (lf 3506545) (lf 7010555472807673069606) (lf 1335443)) (node (lf 57728185999397) (lf 756688303369289752) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 1062965519663857672) (lf 1663171) (lf 1663171)) (node (lf 16175145191) (lf 1153018271025725452) (lf 16175145191) (lf 16175145191))) (node (node (lf 7379454317793297612932) (lf 1080971123154092056) (lf 8781713122063677227050) (lf 7379454317793297612932)) (node (lf 130304812916909) (lf 8855211861385427648542) (lf 130304812916909) (lf 130304812916909)) (node (lf 61028331806735) (lf 1044957720103157796) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856913457) (lf 17181081620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 97316511015053) (lf 1008906383028650038) (lf 8707746009480191049784) (lf 97316511015053)) (node (lf 1080969475564830864) (lf 864783495888109608) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 12544308436063486623764) (lf 846754804398145544) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17248886969) (lf 130853024677926) (lf 17248886969) (lf 17248886969))) (node (node (lf 14832279693) (lf 8264852992934283558928) (lf 14832279693) (lf 14832279693)) (node (lf 864792845495894168) (lf 8456405038) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 193520556818520) (lf 78074720927756) (lf 193520556818520) (lf 193520556818520)) (node (lf 3457327) (lf 6789149506826970382372) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 882808892198256678) (lf 10000375941)) (node (lf 97318121808009) (lf 927825091356901400) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503843527) (lf 1004410478438940684) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 140750105968652) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887652990688889487364) (lf 89620801896478) (lf 882808892869345328) (lf 9887652990688889487364)) (node (lf 26941189316623) (lf 7379562407478526738462) (lf 26941189316623) (lf 26941189316623)) (node (lf 8191291231262545068174) (lf 1044957720908464176) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 141303419363537) (lf 6567833605142233874452) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10134659219) (lf 1080971125838446656) (lf 1062963873886077008) (lf 10134659219)) (node (lf 7852204053) (lf 1080958476085477420) (lf 7852204053) (lf 7852204053)) (node (lf 2023635) (lf 17180983304) (lf 2023635) (lf 2023635)) (node (lf 25502318700) (lf 127555160834096) (lf 25502318700) (lf 25502318700))) (node (node (lf 122058542669974) (lf 774698306382430224) (lf 122058542669974) (lf 122058542669974)) (node (lf 12953559213) (lf 1080963973643927606) (lf 12953559213) (lf 12953559213)) (node (lf 1876131) (lf 96766418878476) (lf 1876131) (lf 1876131)) (node (lf 3547567) (lf 6567833613938326896676) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355835527) (lf 878301992559493136) (lf 9003074048749571244070) (lf 13355835527)) (node (lf 58827026571307) (lf 8855301930079440338968) (lf 58827026571307) (lf 58827026571307)) (node (lf 128107132035271) (lf 14161362986) (lf 128107132035271) (lf 128107132035271)) (node (lf 7584194605) (lf 96766553096206) (lf 7584194605) (lf 7584194605))) (node (node (lf 81605370723237347941498886) (lf 878301994438541356) (lf 1153035865627951152) (lf 81605370723237347941498886)) (node (lf 26941189333009) (lf 86869874999326) (lf 26941189333009) (lf 26941189333009)) (node (lf 7583965257) (lf 129756533588076) (lf 7583965257) (lf 7583965257)) (node (lf 9445818464107209818288) (lf 1062952876085444628) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10268893319) (lf 113262784921678) (lf 8707800059272789360708) (lf 10268893319)) (node (lf 135802505339063) (lf 8855337969871575646252) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101272265) (lf 6789194527430081380360) (lf 15101272265) (lf 15101272265)) (node (lf 3293449) (lf 129754720993336) (lf 3293449) (lf 3293449))) (node (node (lf 774711505958748292) (lf 819734305474789392) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 12953575583) (lf 105561572671552) (lf 12953575583) (lf 12953575583)) (node (lf 7315693637) (lf 7674584201973245181964) (lf 7315693637) (lf 7315693637)) (node (lf 3457359) (lf 846777896021721124) (lf 3457359) (lf 3457359)))) (node (node (node (lf 110510650499207) (lf 711652306357305368) (lf 846777896424374314) (lf 110510650499207)) (node (lf 59926672416805) (lf 6346436652957855711262) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262142083443753096) (lf 15973638254) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 69826438324271) (lf 140750105985038) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 26939175854093) (lf 109964249595950) (lf 1071960077353467954) (lf 26939175854093)) (node (lf 91882494582086001678942224) (lf 927833887449923624) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 123709085524113) (lf 140753059340392) (lf 123709085524113) (lf 123709085524113)) (node (lf 8523800631) (lf 101166076067876) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573028832560971784) (lf 5829855753602429288464) (lf 1153052362060709992) (lf 10330573028832560971784)) (node (lf 35737953558569) (lf 1008906378532012078) (lf 35737953558569) (lf 35737953558569)) (node (lf 2056415) (lf 1044938476770623496) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 127556503011396) (lf 3440927) (lf 3440927))) (node (node (lf 1035927981061849222) (lf 1080943082922999824) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 141300197744817) (lf 8855446074954330406990) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449927719) (lf 846770197829599244) (lf 7449927719) (lf 7449927719)) (node (lf 3490145) (lf 7674728330355460833316) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p34142 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ade2cb92b7037d231646283e3073d231657588c3118a2b9c95c89a5062e0b8c7a352b98b2e05740de81bf238a0384932818f010e047401181a50a2e0e840a252b79ef605a41e68ae8a56b163c1e383e307e62ba457386ff02ae1d241608350a567138c26e8af50c662bb294ed29d0ef51a3625c868ca52b179431d47838f064a541f852b18dea491a957c7bb246206da956c5e50cd54aae40087fe814710f42a740a18142001c05152a987020fca953c5270b3d4a960a5851ea5470b941f94f599eb22bda950c56903214a7e33c8746a53b20dc3fb523d8b1e48f21f0c59707c2498a91ec77b106a48f291cc569247149ae2c7926aa38b059c8e2525d81c206f2917c58903513d669178aeb1eb229fc57886ef24da4974579523f8aae143c91f47af8f7e1eba94dd19725330fbc94bc7ff252b20043dd52558aca18cc396522f95e2494c57985531eb229fc28786ef245e0ddc1cd8a1d02aa4952929c5930ac2494a917caf10dde48bc3a7919715ea1fe4399882b10524a4e32d8738a45f3d6453f8af1245e10341ee8ae925231ccc8cb927f251f1fdc946c83710694a2e31986e2a513163c37f83cd0e894a160a381a8a503165c0df83b702c605a41964f598dde4a042cb9223143a06fc0b48ae91eb22bac37f873315e24a14943c3d715cd4a162c787451ef620d43a8883715e64a0e3fb91969eb30e041e68f7b0e323d62940c3e307be2ba49348aeaa4ff163c37f83d90e8949f61f19262a4f70e7c39652798ab6167a917d22f15e149de3a29275906a20dc3d983eea4e72bd457583d30b2249c63a3867915cd49be17d8f38a4db0f4c2c8926ba44a490c414852510561fe42cf52698dfe0f3492152678dfe490a932c14f029a008a92ec5930b1215842d485ab15ee49741e383cd07a62ba453f926382d206fa92ecaf7244a20c440087eb105220ac41c858f0a1e490c910852515de146c278842315d948be92e882b105248ba930c59324bf16242d5522f8dde48ba92ec3c115d6143c37787690ff2465c57985930b1215842d585a923761c6457a8af7244a20c440087eb24ba147c2928557248628741e383d3244629fa92ec4c7028e052c0d38a1d01720634033812b134a0bec08d525b887211f292cd1ab0e75495e4158828a4ab052c91f52478aae143c0a59246a4a716243a885aaa4a31fac40088310e75493e3f2882b0f91493639d91ab232d492e2b4839b24751f9e41087e6a493143c2a992478a3e491630e9196a487163c39992250e8a4906414882b107148fe28f81790eeb1f944158774a47b06d42978744a47705740c851aba35620a291cc161032148de1bb839515d20f2c91ac3ef0f7620043ff9233a32e2bc2918c8010f0548be9128af6a45b019c08c522b87de48a63bd9227906e1eca912c7330e75488e0ae81be83b300d40ec52218e9a2bd457b86770e661d1a3c6c0730f1a208c3ae51f98ca21a2a307c1cf0c1e47e2908c1cf24420d8c2a7860f242148860e781f923671c0c8d951f58c0e47d290fc5ed0ce148762e4866aa43703bc90cc05b0a9d485e0e9836503f1485638292138aca18e4395521180c607ea907c0b104d948363ca8786a417074c374832ca413074c376832ca40f47943c3520583a616ec196520387f60c7a900c43d004547fe20a8519084d47f60e98013065947ee34a8668a3f3018c0fe51b38c1e153a397c04723651c9e39385390e5d47de322866aa3eb01740ff4763904a1d8a8f9c5c90d151d563aa8004a3e317ec34f861486031e841805189839a46223bcc17d0eb71d6c3bc41e5839a17ac0f251ef8be247b60e681e48867106c21946018c0218ea8f5c1cd00820a8c0ef51e980ba07ea8f3c5f503c307340f051e590461e328f1c1cd009217dc0f251e18c8e19242c351df8342161a8eec2fd0f431e3441187a085ff1e8417f41e7839a17d437481e700160cb2130c0a704e609823cbc78f104a1e5a8eac22b039a47740f185b70b7247528eec007001207ec2e0826ca3b7192c13651d9839a079a218c41b009217dc21851d7839a17ac0f0479590461e528eac1fb002209b28e9c53b06e547460e681dea39f073402485f703c519ce328826c85530aa4337c66f0b7219ca07bc8370ef503d607a801101ed47368e684e109be13244fd51cda39a27cc26689eca39b139c2678beaa397013c2fe81eea39302d42c347cd903a1f328e3c5930abe13fc2d451c581ca06f28e1c6d7063d470617d82e3148946fe17382d916ad46f610782031a9546ee2c985610e9a16aa8dcc013000e05440d351a38b2a468a61ccc391876153a329c65304d946de3268688a36b0eec23fc7370e6a174a23cc47f0a6e11e28d9c41b0be610ca8d7c1cd0bee079a327c0d3235d1936327864d0b0d46c62b38192a35f283406b8a12a35b159c0ca461d8ff2186e41587e48b5f18742d7861aa35720ac3fc51a98906125a8d3c48709891f8633b883f094e1d663ac87e08a5314bc2948744a34b164c27891a38872130a348cd4f1abe084c6b3468f8d22170434751a1872a467e2b48194a33b1e0c400883e832f09b432986550b0d06360cb853b0319466e2fd86430d0946660ab814b02f5465e2c585530b3d46560ac81b4a327162c277918ea323162c272918f8ab6166a8c6c0af0b0d462e2e685b9231301140f3518782820cb28c2c1c503b1) (ReplayFast.packedGroup 6 0x51c0d3459f8eee167c51641c38b2e070a2cfcb5503be167c5a780710712156c2c58b591186156c0a9852f02aa0db454a83c7037f165c0df459fa25218cc5ac8b5316aa077c1c4850f0ab6162c2cf87f910561fdc41b85650f4a2d0c38293130fc944a60ef875307122d5c337865b22514c1e9838178a65b19bc32d8f5ea657052c0bc53298876153a993c42308a51dde3bb8b54a64b138c32d9172a64706cc2b984a8a63f4c845a8847b08424c7a990c43909ea11f298fc65b263b120c24a47ef8fee20dc3f7850f0a621bfc5ac531b8072027c98cc01302a14c360ab918f8ab6162c0be926f231d1dde5a98a2d06ee1ddc1cf47798ef2200a3bbc55b232e052c3fd88210eee05e40aa92a5a4c62a523d2c7a502ae1bfc98647e58fca4a9298bc0c10045230e0be88c30eed4c562ca84390a9d4c4e377872aa6230cfc1a08fdea61f10dc241867708ae4b9c253525d8b2e4972231c4630a9d4c3696c8b34a6170f8c0b4836ea613164c2b2874d09fa16b2983c15716854c1641887d590021f52981c7eb10614c060b08192a5ff493c22840e581c2039401152fd8cde196c7a052fb8b16167a97cc5010126063c97bc54b08f94bd62c8815503691d5e2688756a5e748f40be52f1a44e0fb2977c7b307e11f2e41087caa5db149493b52eb82ba024c0c74835906e163c41a8744a5d31c141ca872ca5cf1f643e3451d8a1e1472972d2d507e948d62c892348eaf10dc22b4005800a1fd43ab52798b2249e2339c1d10ce54b8e0aa8178a5c3080c79a52df80d605f28cac59107b2465296ec2291a994b6e2a5818e8fd720043f547bf82361dc63df87708ed748f43b547d9906e1f628edc2f705ea270a0bfc1d123b505d60bf852702e94b661eb92c2a5af4a3440b52d582f24b4e91e87b686a3149c2928350a5a3200c967c7bd07e9206e40e881aa59b14ec2a68728a5970b741e883f2a5931ecc1f94691a04608a434852c383d60d4295ec4f323454ace41e879f903a1e7a462c59111894abe2c882e301a64abc1f8529fa4ae1ed293bc58f24ed49f62cb8169038512ee230854e86db162c39984ba86d70dac2a6836ca4e715f41db52638b2e49f291ac1b5246748a41f94f59a44e0fc257bc57724c52bd604991ac95e7021c03d802295e3165c0de91c501c20494932818e95d7143c211851a95d300dc0674ae7906e1e9253fc8370fde14c24d2c57524fd230e41087fb0b3d1ef63df87bc8fc320f43efc81d0fbd1dee036817c89771d14947859e83bf1dec579925315d62bdc25d8a7f07a615840ef8f5911862ba4382872b25861d3457a85890b2616a43f089a506420bec79a8c63257a1c140b091a12472153c239814f00b2027225dc8c315d21c143bd8af324a64b0c3a685610b2605a425d81bc91872bdc3bd8af324a62bac9618733251220d441b87b3079a1d3457a85890ac2164c2d487e1134a0bec1f8477b95ee4b0c3bd874f15ea1ccc91987f7106e20d44618a7f15ce2bbe2c783db253d2bb619f8176943b0f741e0840891871dec91987f7106e20d457b873324e60f84574459b8ab213a42cd477b95d616649618af70b1e48d453f83d3259228740aa88c30a6a14dc57891970fee20dc3bd8835036a06e42ba80d10e8e19d43a98ae701a61a0c4d292bf15dd230e91a8a7f259228740aa855b25862bac57b83d311862ba4382859903be163c7ac872b0ea61ccc36886330da648cc57687f70ff620dc410877b106a1f2c0dc874501a214ac95989a5014213ac0368d36a567184409c80672566115a964d23514fe2bac57b83d311862ba40ef9239028e2bc4963c6f524914b1603d9265018206aa91ac59724fa48d225dcae715d62bdc57a83190cf20b946318f430a9e12ec347523595d648d457452c39eb23e6c37a8af0a5830574953525f8b26158492f52bf89f6130a95ec38714394aee399927ea57301b40bb52738b1e1bfc93952b788463df2953c597254d4ad62ac84eb0b394a9e1ef81be8fff1ecc3dd883710021dec3ff92a7036949e693c8155100606d43c2c7bf0f094a1e7ab8f71067a3c020efcaf70b1e077c1c78ae90dfe494c579873324661fdc41b883524e74a1c3a247a990421ea2938c17924df1fec91ec8210eed48ae38187010ba5230e57b88c3245649fa91bc837247948d657b8733251248ae9479232918b48ac0da4829905620a439e41df95d60ddc57b88c514fe0f4c0ef8721246a2bcc2c985890e9a16a457a87330fc2269417d83f30f6620dc41a9272a46b2bdc1e983770b1e48dc50e855b07de48863dd88010ffe167a461caf70b1e15d48ca929d2465077e57588c514fe2bdc1e98f7b24423d647cd88c306a63d5419c83371d3e3c3c02281dea4430e7c5758af706ee0e54574873324e92316575837715ee165c95a88c5246a2bcc3a6858915ea16a491081bf02d22ba41e687e1134a0c84937522195ee1ccc3a68af50b1e0f1c3f089a505f60fcc3d98837106a49c23f0c4c70e9a2bd457b858f09f2471c5778aed244210dc24187e0a56b165c1bb8af70b1e14ec2a885690ac206fc50e8af30b3e1fdc3ff883710021e9441a87bb256949d61e69274a44f489c41a52358b2e2bac91a92b7037e05a41cf52b786ee0f1c57b83e315d21ccc95c523595d6165c1bb815d037e0f1c91a48c595d62bdc46292b6a5732bdc93ad2752511)) (q (ReplayFast.packedGroup 6 0x4a96263859f137613bc2768b5526ee2d3a516ca2d254a155c5a953b3894e1f843a152a5a54a2d4a3bfd23d0efd4e9e07681bca65f02ac06752a5945a4cbc9d3814b0dea4a949a253b18b1206aa9d7c4f327094e9e2cf89bb145a01b45a79309274d4dde2c4855f0b514d169a2851ea65f4cbc5168b590e664ebc54a814b274a1f8c3f6928d0eb605dc9bb852f037e0f1c3a253afa65e28b40aa93ad82964d149d253a7a74e2d529d5c5710e714cbe9978b550b1228b42cf89bb00da2d3c337855f0b5213c45a88b570cb62d649d4c6770d1e3e4a9d3c59d0ff2186c9d247db8aca152c2a6847b0fb61caa9d2c14b27454cbe2ce87f90c364cbc9d1c6f50a3d4e8641d81570a614e7e3ef87808147016c051539d829648fa9cdc6790e8d4e663998742a72f152439653958eea05d29c9c5710e854e462ba8744a71f463406751958ee6269607b928d134a46529c6c0d307b606e48ce8744a71700e404d47dd816219ca3bfc77f0fba46f29c4c3d926de49fa9c3c037019e004404d5385887212fa9c1c15706fa05f29c0c6f927014dee21a843926f54e061b68b588fb71bbc3ed537f886e12a29bec6150fe2202a9bdd35716a14de601e842ca6ef054c0b4817d06fa2d0a9b9c5ed0cd51f6e210851a8b3f1f6c26393730b3e4dd62b0874d0b594dce2cf87db16ae137c5a793718b12471a910c16b24414dbe41f936ba46206e22d3c5610e9a169a9b4c61d0a35167e5aa859f0fb64dbc5ab863526d22d449b584dd169d4dbe27484d7169e2d449b6c0950aca18e4990536b812a1594990536989961f6a9b3c61b0ff24bea9b1c7e1094d4d2e211851d092a4cfe3e987e8a677471409080c1018e4d8a983c4ad0fc21d1a97fc51d257f186c3fc859ca56f108c97f851c8d57129c35587598eb2207a3edd2b7260e13e45a8850309fe167c516934b0fb6054c0ab815516862a541c992bf02e24cec09281bc8fb72d5c32d8b4f086e157424187db16b205dc33b933f0ee51f6e21b848316b219dc25387db0fb21f4440b8495089a1aaa9b2c12b0b12069a9b1c1bd26c3058c011535f8e661d12983cb5526964c1a996c65b0d5d4c1e51692b725fa1fec91e855b260e019c092932d02ed4d7629d81bca60f2d4c9838a2d0ab6167c2ce87f90c36147c28e86ef08424d042118b4ea683159431c934108f54c1e9838b52a6974cbc5a9533b96ae19bc32d8d3aa65b054c0aa81bd15294afe9968b56a56f4adc2b085ad0e9a4afc5ab52b796a62d5499d92b7145a156c2ce87fb247a05dc952c15702aa4a945a1533b96aa28b42ad859d0b3e019c95b87f90c364cec28e52b7a696167c51681731a6e022404a92b7169d4d2e9ad934aa56f10b495b535b8ac24d662c485a8a6af120c25453558ae612a29a9c5dd23094d462ce861d0a3d4d2e9a58b54a69f058c0a2534d8c1a07fa983ca2d0ab6052c2ce926f260d4d2e516859f1eb60e4c5a181570ab616743fd923d02f2052c5a95349800a16d29a3c5e9085d4d163ba8176a657055499551af809246ba9a1c483094d4d062a4872aa67f1f6425353078b3e28b41bb8393260d4cf633c83d70e914cee2108423266e2d3a99cc677094d4cde31c8478a66b1ccc5775333892a15c439e53318e0a1caa997c14b14594c8e21c8474a61b0e0c98652f980b2153a96cc7110a9d4afe337865b1f0d4ad62a48474a443059401151db899a196c8e5c495094e46fe3ec87cea37b163499151998b1648823ffc58b0ffd065e0e881969057159c97c48258dfe4b62411c5572331208617491da903b165495f48158b164ad20ecc5e303b1204610691bc901f0b8c8df4807842a472a130c1c904c120061ef8aae836f16440db41ef838e07ba0f6c1c703d909960e4826484c7072413142678392099a213c415084d12a62c684a88a3f143c28f451b8a1e146a290c50f0a4116862c585a08e8b163c3a241bb8b2206ea0d9c591036506e62c881b88e8f163c3a347438b1e1d0a3a5c58f0e9512be2c684ae895b163425644a78b1a129a255c58d09551fce40087f28edf20043b747f1904a1fc23aac8250ea91f0e41287c28f1320943c447d3903a1f4a3b6c81d0ed914c641085308fa320ac3e8479d90561e723d8c7b110291fd63d8880e8f8b1ec43e247658fea1d923afc7f50ebd201641188108b6b201c2da47f1900a16d2298c7f10a611fce3f98530a62717f40f8c1c703e1166e2c5859aa61f05640dac59103694bf62ad859d8b1616723a4c58f0e914ba62b492e8a5d7159c9755239872a48e2911c597244547d60e791f4a41f07449075215872648528f4c1cf23d147162cb91c48ca7074432951a78b2a469a215c41b0855051628b814483c707340f141fd839e07f20ffc1cf03fd16ae2c985aa8b53164c2d445a78b26169a0fdc1cf03f507e60e781f883ef073c0fb4489883e1222216c41b085910be20d842e897f165425f45ad8b2616b2221c41d088509b60e8826c8983165426044bd8b2a12f2261c595098513162ca84c4865b074c196518783a6461a8d0c161234106f62cb81bc8383165c0e051d587c649f2894c28723a9230e06380c1106f008c932815b031d1f962718b568b3f167c2c491bb03be2d5c51687e513760be419092fc8fcb15842c48b590b1e164c2d484c7238e13e45a78b510aba01c4309930e8f4b1594319872a8eef) (q (ReplayFast.packedGroup 6 0x481c0f7545f812a517aa3fcf4b1d2a0cd4780547d8dfe0db298bc0c7262d51ee280813aa8f3058c953547782c606faa3ac61728e701cca38c75f101951be25c850aa8db120c255536182ce4d8299cc4df090610dc99c546b97fa19ec5cf54698abe13fc2d654678cb61cf291fc14b247d1eb691887aca8cb0f040d453f788464fda928c0cb05691e8e928851e8687147c3d18342a8c7387413b9072a8c3198c39e545f8c6e140423c5459a8b25184a2f9068a8c309c413e8dfea8bf09dc70a54599f8651647d7545d84e209fc848545b84f24312a2cc2731bb5515e138827d1c1905b609f816ca8ab001c98c5453808a51462fa91d8a89f002400c8150a83350640bc544d808e10caa25c06d231d51263a4928f0b391816237845f0a9d180e30286030a9d511e2a985570aaa299aa22c7d1093145468a89103066e3fe2671cce31ee1510e2718835906a1672a20c5f128811ebe3d787eca8830a9c8ec543fa4e24642a1ec15702f150ee0a08150a8733d941fe8f72a86f108c28e5435a60648928aac66308464552375c6eb230d50ce3749186a8630edc32983b4a85f00241364ce39e960cdc7804ccb99c6325419b8ccaa85b0a540bf542b84d6174aa14c03f02a1509e3d788408f471fac3d154259b3e34740848e5ea84713bc2d054218796507e8cc83eea83b025c1c8816123594c7e1c78705263d20d641a87f6a83701ac0ba5419a47a1fec8cb54178aca18cc23a523f82ae1bd491f541586561bdaa09c00901354d2e2aa934aa823495c39d540f8cf21d22a06c0b10045502e1ee840aa8130b9c08c54078cb6126291fc37d247d50160a5940386fa05e2a00c0ad04d94ffe4d287f6a7fb107c2c353f980de04629e1c8030ee2046298fc74f24a92d461ed8b50a37f46743a44b5985ce2d5e069811896a70f545a8c0d303712d3e32a80b504d92d0e2f8863180824762313c6270c62174a59ac0d5278612aa54ac6390e5926ee06a811291c7078c00381fa91c301ac98647c58f8a1e2a407c6350e4d1f6e07581bc8b3f167c3ed856324c2167c5a18a9502ba2d4c3ed856311c2238c2c481bd0b5203442638af1237e051c37a880f0a42108c5a7930909e22d5c5a88b590cb64c7a407cb530b3e1f6c2b18b43152a162447088e30b522bc437a89bb098e1fa43f387d3103620b459a880f169e108c9d5874d16ad203e2cf87db0ac616242d484c7261213c45ab880f16a2196c33d86aea37f063c0d38037265d2d0e5a98b43028e167c3ed85630b1216a437a84c7237e2d4427884f7169e2d5c2aa865b0a3e4d2c3f38571105a1ce28dfc59f0fb6158c2c485a9098e1bd49fc85210a3e108c2918b4f237e471c27e849313762d5c5ac80d5263f1ccc98f88270e714fe6241859f0fb6158c2c485a9098e1f8c3ec93f90cb62d5c28184fd13762d3c9fdc0d526fd4fe63f3882d0e7d2d0e5a9859f0fb6158c2c481a70b5202e45a185230aaa2d3c27891bf16a12d0e2cf87db0ac616242d484c7034e02e45a986f516862d4427884f7169e2d5c211865b27ef146c99f849a96871f6c2c481a70172120c5a153f5a3524cfc28d51bf8906131c3ed91c709fa26ec5ab80d50cb612a48df84989687167c3ed85630b52131c8dd923916ae2d0c5ac865b257612649f9c7d5107d4f2e0ac92bb0dfe14c6298883a83674f2c0d953f1a5564bea9f7c16103294fb621c84bca7d715c424c53ab8cb64eac24a53e9812606329f3c5390a9a063a9f2c04308594f8e2a68190a7c317cc21753df886e4d0a9b3c5690c6a0e7439652ff8aa6137421192fe81cf039c0114b55a6ce147a3edc7db169e2d545a993d78aa61374211859d0ff2186c9eb53dda53a16729edc39d012206329ecc15d24ba471493253d78dea146a9e9c5370a96064a9dfc6ff26bd4e0631785d2a57f131c95f4f198bee10ca3f2c15d03791f6e2cf8b550fca1f6c04989bb16a6154c78c93bf0c361fe45aa855309ca167278ccb550fca167c3ed809313762d4c272808d0106025c03385670c663c64230859f24722d0c2a9859d10061dc49e98a950b2e057491181bd078e03449c081130a9e02e49eac579034d4f4e9488b589e33167c91c89bb09ca077c2b393d308ea473c21985b703fa3c629e9c59f247226ec27281df0c1e474478ccf851e32082478353d18a9a06529e7c7df0ff94f360ae8194a79714b4254537b89964d0a3edcb530aa61f6c9df861b0ff24dec263859ca6f7167c2b38b530aa618cc23e843916a21fbe265859c8fb7167c2b385530b16063c0ae8a950fde131c28089bb0fb616723f7c59f0ace063c2a5863308f91f6e3fc861b0fee1f642cf85670c661f6c2798b5101aa1bd49bd851b084211ea3edc7f90c36167c2b386330fb611f41ca8435168605643f747e596a62d545ab87e513764f2627785530b3a1fe492b865b0dea1cfa9e3c0b903494f160af8836a78715cc0d953c18872142a98fd28d0fb2460e39986770e8614ac25647db8fb646c2578c15d15e11f963f28b570b3e024c2b385530b3a1fe43e8861b277e063c0c6866f0a96196c98f871b0e3e1bd48c153bf828e4e8a9dec043271d4eee3ef883d0e914ee60ab837d02f54ede021842ea76b1bb48c352a5a6061ce23bbc0b90eed28b62c781570dfe1fcc41f87428b3f28b49528b570b3e2d549bbc5892375167e2cf84e51375) (ReplayFast.packedGroup 6 0xe5e1e0839726830c54928c74f08210e5e1e08397001e16f48f685cf0dee172c334925111e243f2928c30924a143f6889914b067a3fca1cbc3c10b9e16f437b92530042024418791a108220cb43a79589268243f41998397222543f61cb90fca6830e5c8a547a38dea1e8a1cbc8f1078a032c0d2814706120ad420d800f0b7a47b41cb80912682196c4ba896d25fe2542478c65b0cc623c29f9c6ff0cb613349f9558d883e172c20e85c509f2560aac5c0bd27ed56262e585bd0cd1561e37a92a4ab0b025cabd516da2d6435c34d916cab071a2c25e4ead9d4a3b6c1978eacab031a2c262557f847e078aabec0d100ce04c2ab5d56512fa1a0c48555658cf619dc4874d418a0255aa408cd412aca20447d282191aa955ee20d841d0ace11eaabcd483235955de29781b4aaeb0c44208557389c24fdaab8d56f210e09fc833556f84e209e485c556d899613744a354458996120ca229506aad7106c20e80930ace11daa6fc56729bd55a67098e2f04ea37f2ab3c501013155966a08d671f92081c811541788361074a0b55638482550aab0c5690a26107438281610a9d557e145866ca22b3a4419b8e8aa1ff43fc88a832f1fe955762118932aab725542118970a09f038c24384be9fff434c827820d0406362c6758ffea54b4a9428f555989ce4cb2991c4f326454e063129380a9f70bcc93cc65d0d5d32e62c494fa996715d493c4c95997232546595557800e00440675555aa7e3052aa9cb1f150a0f6458455518086553e2f78432aa9b4a4449948e38c0e08ac2f588e2a85b074c0e883ba983302b4a164807838e201a60acc15183155062bf85972a820edaaa5d4870c2955261f992270e9132561388c9499c3338465c827f1929532602094c8aa8f16e40f1554598ba31941388c60aa8717ac02081e2997f4b448cb4c97992e150c2a285470a6a32fc61c554186b60f92131c64304c554fe30381f8aa7b181c1ad81f8aa7723544698af2aa7318d43a94ceb8bd6091c01d81e2997f0a0c6754c9f8506317260ec5450b2614d43a986d30e55305660a8c1d0432327a60ac21b18293226241873329b130666448c19044232faa9bcac308462afaa9ac05703f930561138c14aa6701740fb5531970e03544e4552f87a60f645bb552d80720272656c05703f532ae02b81f6990b015c30381fa95ff2bfc6558c85043632b2655c20f0406327a57fcc89197e08246554a87950e2bfaa95c0fd017d54a6a948a8f07aa2c52a94c3db07ae2a0a543c5950b2e035c0698a86aa4f111428255258ab22f2aa91c04f2a19548630681faaa3f013c0f855118b2a165ca88551d81f603d2a8dc0b101f1546602980f8aa2f1a7ca8ac5fb0c2d544e02882cf2a19544608e80f4aa1f015c011550d8bfe07baa70c69529c1542e35f868eaa131fdca8349bb80ce26eaa83c5530b392bfe2ca85971502035457f55058c2e540e3fa8792aa031a5434754ff8c1a47a2a7ec0b100ba03e2a7dc5630b5553e62b4872c869b0cec7fb434b869a14bc1a554f7843608846af54f58aca15a404f54f380564612a78c5f1052219c2a77c64b0516483aa44c5fb0bba5224018468d8c8a183435b868c806300c48c254ed81960692a75c6830e8d53a621b84d10951539e33d84d709555396a72833b06623f62a72cfe7066a43d2a71c4cb09ba2faaa70c6450cd111b623685e9007a10ba4ddc4cf1375537e049882b031e18ac2a5843308ed4fde2aa93f6a9bb1564268859ca9b715642ce54d989ae19dc253d3bb0e861494295859d279e129a9ddc83d107e1f7c95584a70a46167299cc67726721bfc9dd54d7a78a063aa6ac55909d220d2a69ce151f860a0c86254d18c9617c4148866c9f1b3e4c7a186a51f1943de40d87fc9a9f0c542074d419a9e086c10782271a81353e87b82210412353aa67d4cf219143de87b8d42a99f3fe413e8e3ea99b00e404f54c3a99a530c6ff82791bb5530e13d94c2a99b38e47f982772121532e08f812d097d53262f881e2a6a3154c9a854c78ee2200aa62cfef1c6a09f486054c385063ebaa60c281212952fe138827504e63f4487a94411c4152f67dd901104ea3f32a5dcde720220a047e6515d866e3bd2868cfcf1bd20a048095097865e3c3a721d09721a209c413a82731ffa4574a208e42a1ef08547ce4fdb847e47427d5cfab1fb609e413b8e229fb73f6413d8dd69f5741ec7d582831bf53b4e7698fdb215a09c47ec4fdb84ea09e47df4ed3a0f6419413f8faa9d9b17c48c44ea59d9a3b4c7ed833f1d493b4e19e833b1da53b3687b8ecd06823f42a5cd4b91bae09c470854b984ee09cc7df54b79bf6419413e8faaa96b17c40f054b389ca138c4c754b189c61672a57c0ed01d6008aa56c1cf039a094a9ffd3ff25f55116a2287f8a95719e486754a98ae2129a9f9c4830cee12649f98742a94f1ccc9c654a58afa0ee2a51d1b303fd52862a58167097e527e2438022a93b19242444f1f857e3c7aa4dc3d726c71a0c21b848326c61d2a072d47701c94ed61dc93b50769039607281c080fb022403e8022a8830104a205499815603caa03c4e7280d525e1798f40a89713aca255495a35e094aa49c739017a4faaa48c55b25f5523e86f81091c9152361e0840ea917025409c54898c2e521e3fa878aa90b07fc12954838a76152c23d548184fe3ec2903c5dd230a)))) (q (q (ReplayFast.packedGroup 6 0x5bbe1069522addb0fa479b548b8626522ab75c1d303a20ed2b74c0452c095b9e27c9358adcb10dc2648452a58705641ea92c2adc7075c77f56e197a20f6c5c256df8cb255a413d828120cd486602f9218adbb1b34337523582b248d2aa3c041015a0a3caa3826cadb70b8c08c56d98b7a008ab6bc3cf07e15a86b5087f8ac73196cb1c48218f7a0fc2409c821102656fc4d956d58cc6196c5a556d385de0fc2b68c65d0e7d5b3e04a813aad9b017407747838f0606d29efc4c927bd47068e0898505ca263ab65c2e507e12d5e1718b56ad93557c5cd56c782b248cab62c3f50f7a1fb2b61c663017a4faca30482f903620ba371c5010dc55b0617d89c6a6af132c9ab56ad89065ab273bce1f1ada03f473b56bf8ae603fc0838498ad7b0f0c7b9539f81aa120c9cf56bb851e583aa76c3c3035946c61e194eca20f10e427a95a49ffb058404b839123613b968838ee5066a3ff251fc0d301aa28fab5cc48301aa5ab2b5bc2f124f15ad606381a4ad671ef43eb539f83724e7cb5656af87a65aba32ac655091146a626791a8ad630b8c08b56af879e291a916c0d124595ab626784a8a7f7138424193faad570f0c0d456a9879659fab53c5892ba15a962959342ad47157c21c84f108ed480620e9200ad43495c39f569f85de2d02b4ec2f107e95a6e3b38118ad33139c17395caad2f0f545c75695863a3d02b49c76d02315a4606292209d1319ec744568f88421252b46c14b0f455a2e1388ff8a39347240cb568982b259fab43c3d307962f123c6c807009e1e32b42d68505ca0bc459e568597420b5c5b85683ad062e8417b8b02ad070b741728b2ead032c0c16b81deacff198c1f788c52cfb1ed42ba8828acf30f4cb3c546da73e51b2b3dc0c1018e4882919c2e32465563e186958eacf30f3c5d1567787b62e2aae3c4cd01ba571ab3ac13b097204c2b39c3351c4159c67ef90f1066a3b5ab37d1b303f958f62db963cacdb107c2439264a3eb093c8fa8258ab03171420e85cb083e5602b35c4c50d7e12fab34c0ab2ccd591eb2395ffabfe2f12b33c05301dd51ee049947aaccb0e641818410acc70f6c7bb4f1980923c62b30c42d27ca011c0d2565f885a10ac218803d0bd20962b2ec06d1a7d596e16f8f46acb301148f65657815603bab2ac1552719594e0fb81f900c246cab28c1fb00c20dbab27c65f2c9b0bcc05e8e1aac970fec7bd5649839a0744155564787b60f645bf5645878a19ba9a3c467268d590e06982e7022d12ce2598586ac8317bc3248668ac7f192c334563d8b8219a2b1dc04502a158e63318b74ac6f14e429d836eac6b120cb19c0d5095158c60298098ac5f29dc2118a6aac5b3d7c74d81731a75576e12895db04b158aea529464ac530a24b0756278be658960218432a9cb539476c8eab065e3b42b11c2e716fd58864c682e71485587e150866eac3b16ec2e48668ac3719d4aac561985ce3cd2b0bc48309961a0c9ddd3bb0e91585634180d728d9584e1eb8a0cac2317c48ec560f815a033ab06c4c70275039e07180e6ac1709a41dc5609a3c611e2b03c5b723d958162fa91ecac071b2c09b560181ee2d4aaffc3d5174557f618a8408abf7269441355f9878a53b2afbc6650ba557d629c91d2abe7034c16c8116abe3019c8c755ef8cc602f424c52eba7b24baaa1fc157287d5656aca81beabdb03a40de5595838202acaca55eb9246249401153c188f64f0423c55e98e6620d2af3c5ef2899579621c904eabc700dc2048373025208cc02b809c8f7f200c27287beabc3198c89f536989ba108c9b4859cabbf130426284390a195776331873eabb7015c0ff5493a4ae1f4433194929187567446149f389ba27caaecccb30e89575e97195d5a4de5242ae9c575036d574606583c30355573e40d87b8ab9b0fb494f873eab9719ecae387590d5d5726273867b2b8e1d64aac55c78cf651b2ae2d29f07e1570e003800901dd57062af84f124b548ce06983cf246606e2409c82105de077a3f8c7f1102556fe17b82f103bd56f617783f4ab770f4c462857524ed56e640b8819251a1f449f58744ab6f196c39f5429835250a40d54d03998233ec34f8d02ab6b03140d554bd883a144c2a740c98186032401153c58a764f1284cd4bd213209fc13890a0a13343ac13c9072a0db41b41408273213141b686a827b20d956ce0ad8144ab6314cc2a08190a7c714e49f155af82be0192ad6c57d034d56ae24380b6ab53074c0e78370a98309cca6055a7a17e431c28c8ec2a5b714dc96d55a588fa11dcad1c5e9086527e60298037013901e627384e3099a27e203bc077000201e2ad0c7490fc251b2acfc16101220e440ca48ad915a22bc011559d82be020c0c753658ac616249b285a8a70b13d49c2559b8abe13c42d455998cb6198c54f55978cee1334357548b8a02522a9aec4f926ba16a2acac167027e008aaafc6f527394eb62ab93aca71305649c452b78aaa4ada926c6f524994abe1e792aeaa5f192caaf54f787b654baa71c4e329c553c610f94f6a67b1bfc99e54a98c9653c21a6c33f0699516e138945a96a705645a9482386fa208a9d2c73325113f6e01d8fda83b3155c9d241c5838a0762a4fc67729521d1a261c4c309821104a4f55938b3613a4ac8c7fd10361aca8e5c4832395476e24191daa81301b4a0454e9890653a2ac7c0cb0561) (ReplayFast.packedGroup 6 0x7e2880c33506723c327fbc36124213c7e14b81e09cb706f41f242c385863d0c78f8e668587396c16182cf1e25396e72f82c11cb51e66008800901391d963b28ea91fee0ce47e947658eca3b3c19b8ee08ecb0d0419a9100820304046df40df81be1d943cc479b8f261e6c001c1ef000609927bdcf731ef60fdc7a3543d870250f2bf5c0dd02b206e23bdc55d0ef54ce61ec9338afd3196c17295caa933014ca4c57c98fa2186cbe457e78846598469a539582964e540ec535d89f24d72964c3d32ba60b8c96457e5afca0cec19a90f8afcb3b741978ed4a053081c10c9028afc73a7c19a8f54afc33614226913aafbf007400780ceafbb006c00680ceafb7121426257d9afb20bd417c8b8cafb3273c17b89c8afaf004c00c80f2afab1a7c3529180afa70024058976eaaab5554b2957d1a3c647b42f5847aaf9f5e9cbd5d4c7022d5ea6bd497aaad035a0416e82e916795f368f782b123a15f2e41892ab2a0d5b660e696d923d95f2621194370eee125abe3c5d70bfa113c3518616af8b3c041388f26aed7002407956c1ad822e02a69d4d32ed55f0e293852d08ad05c62ae852d02e2115abe0c11d01560264ad98022af7f44047fb832f222d31de0ca85410a8e161a63acc7518ee161abdec59727f95ad60a796b489571f6494684aaaf770e1caaf57b983d60b4ab52d28d0fb21a0cb5287428b5b15842d657b7897a130422080eeaf6b19cc00881faaf6715a439457b180760792bd7c21b0061014602882bf03dd5eb67e08fe5041e3e7abd5cefb1dfe08947844ea79d4e0ce47f454d3af56534c13e8e38af570a0c13f8e14aed73fccbb594d2af535ea410d82171eb95ea679f821f1e693c167868e8b0a323c12bd3c4e50b415e9695585a09deb3bd4895833b20295e8e98a97a18a2a1bdab8dc4eb2e354f761e492a2a72713949ee8b52895b51e41e09428895712b4255852b27254d76074935d0af612fcbcfc54b03791f863a487e1095d552634183d105c6552259ac4d9166a5d92826c1b9036e14b429785730aea12bc3f0874a8eab0f5c0f5904c817710543c787910eaa1d7c05d8072af3b0a44b08557580b6017c2a7818b28a94ea61cc9574967f0f3459ccf5927492cde1f3979b167e19bc32d93a91f0e137c2668b3716724db418c95bf1e815e6e2819374a7532cfc32d8b41136e13e49d48b38936f0f9c4db8b3f0cde0c7432d82fb1e815e6637a87a30a4a490abcbc3d32f2b0e1c1f757938c96483abc8c1950812015c11981faaca30dac2e187072ca114a61e98528af1f2444bc5c1610e0a5e2a9a8c6f526a15e361bc83eaaf170e54ad44529a51a03dc29457898372149c2ce4b358fb203dc59a53f985ea4fe2bc3c78127ba1f7c29184acaf0b154c28f57838aa6146aa1bc555286d27e608e89f8ab3b159cace553b812254ea9b1c4c926c5526e37f949aa943058ca5053cb8b1e4f2a9a2c55726894a06b759280a3a7474c396578180ce18e423d576d8dd21bdaae9c3db2ba54b7e1c492dea72f14dc9cb550987a619dcabb535589b24d54a8455d381ee574cbb6577f87960f4c5e055d381a6574a410c82110055df64d2976488db11b401e842f0be61caa91bc3d3246d4d5626c93548a5306dc0dc85750a515dee0a392c6aef30e141fa569789b216849aa87f6a9ef53dcb4b8bb0a37b136406a8559102a10dc3fb93dd0fb246f2a10c37928415dde46283ef2eeb15d4a08d4110f695dce31a872caaef03dc94687470e9215d4abb57718bea1bda93ac73306f249d2ac9c6132b255dbe15891ef05555db694680f707b614a45a8576b8502376abb4c7030e595d9e37a96d0aecb1fdc2d0529d96a64a742d057638042003c0a85761828258eabafd38104b15d762f59188aeb7188c3965759a4de05dababc3a106e55d562f686f6aea71ccc39e4aed95da05f2ba5c3db2e955d4628b851506595d3e1bf83f2ae9b18d41cf572f81ba5cbaba5c73329d64dac41f852727e14dae9b594eaae931bbc936536b907e03749b557478e661d1ab8ac0dd27110e0e1c18824ae1f5c54b878bceae2b13a4b8a573b80d65ceaba2c3db0cf232cc3a3883f2e874aaca4857418ab64ffab9fc65d0e795cf63198478abaf156caeb530d80e24c32b9dc38302f95ce61ed94eaae6f005c00e841d01de12fa9aac7d901ee03540dc81b70a5a4d52b9ac15503715cce17189dcad4b132cb525731a52e1672b58c0d90d024d22af2c0d32d6118ae27a95e48c4318ac31056bb80825aeab97c3cf03715cb616f81188c4318842e953ab8dde4eaab95c66309314ff628993fcae5313bc2ce5727a4662e52b92cfbd202609ec6f45723a5f646ac39e572185f60bbc5a5571f89b203540d9c7d901ee15d42b881b2a75710849d5571d8f86202a59ac0d5166a14b4256540981a65022b8dc06d02315c6626c859d0fee03dc3ec848301aa06cab8bc7f725f905161948144ae1f13a4b874d919b2240141039052ae2b135c5e457138d062e329e8c53927a15c4691e92e2ae1f13445eb570d84f23c9ab85cf0f04063c82b84c42314e55c1e1e78b80ae0b011c9f041f383e60192b81c2f107e15c061418f40adff1ec43c9537b886e536c3fb87d926f55bf602291d0adf734fc78782071e415be627a80f8adef0f3c1e98b82adeb1ef496556f383a6073c1ba56f1826204ec06884c70951)) (q (ReplayFast.packedGroup 6 0x1db408b84c7170315842d44b4b978e2eec4ee8af5175e2d2c1e88b8096971ccc5a5972107e24556a6a87b495772eec4ee8af5175e2aec8aa8bc32f4e200c3de96c12dae2e028aacabb15ea2ebc2c48bc707a61ccc5dd89dd307a1cec9218bbf106614943d187bd028e5b4cb558b4a97772bd45d7915514a646645e196a716962eec55d8155178e59161e983872cfd2eee8aa8a531776052c5df4bbba3322f0cb53935d17764dc45db96d5090613249a58bbea59717b43345199a2aa59145295155924a248c5df900116262bd45d793db028e4f640a78abb17020f3c9638bc30b12471cb538bb7085a2d2c33783e522a9400657a8baf2332294c5df90011786465c40187bd070a60ec1f75001b07e27748cc8a53177e08042c491c72d4e60645db842d169619bc8e884230cc6075c8005199b07e277457a8baf07165c1c55d8b81178e5bd45dd935d1786156c8cc92caadeb2bd45d78b8107161ccc1e894eb2dea2102b83caf5175e5c1c0aa8af5175e0e2cc1f89dd30825a9cb3f8b4ab0832f1c57a8baf07162f0c3ff92cb170160ee57a8baf078e60eac1fcaf5175e0bd457a8baf178e0e1439983f50f6a495c39d983d8dea2efac1dd2232e0e2aea3b7c76f0f7560ce29392faac8b156c97d87f90c3607645df4af5977e2bd4529925325622f0aaf9d45b0ff156762b2931495eb60cc5df959d176e108c57a85990a1a27742728f7d27ca59846e483c5017a2d2aaced59d25822aeaacecaf513ba13945df959d028e4d42acecbbf15ea2774272950710061dc42b3959d28ca59140d295f3018a0334af5815b07360642af9c1a501722bd44ee8b4b2be62e02b22caf513ba068c1e2964516965b5495fc0bd1b992bd6c19839b0ad22efc37a8bbf0aa64da45db809315ea4fa42a58147029e147c95f95a4b07315a406080c7306a01ec5799265306f056c9505835a78a0652c19d253178560c62b2847cb05f12e4347582d8bea5db41da582ba94a06aac14c1d3039e0daa001c5ff0c860b240014d91b0523e8c10a8d90b05307541108d90aa0707bca818614b04f0f4c0aa939ea2d3366c8bf844d22d156462f28668a8470beca1184ef2b2160968a7909305924122c11c705072a15a497487290bce5db2c10d751230e1bb42c3581f812e46b29d3c15f274d6076197910cb0370f0c18e5333abba02f4982972a8fa71554211851b0fd21f9c3e9882d266554b60b08373032a064402b952cae67051c3d156c1ae665b02c0cc14f018e069ac0bc2e916096056409859f3027604c58e82f31355604e17582ed13d1604679a83331e65603e6df80fd1a5960360af92f8b01707f40c291b2b013602477d4fa984f63ea2c04cf2304ee36fac03c6d70639601633c868316cd2cf64db8b3ca8bb15842d5545b8c3607624dbd377136d4c463a68cb8936f26dc59bd2530b3d26de59b89b69fe73fcca2e945b20d13fce7e18ff304ea3eba88bd1191ff208148244ed79dae4c4488b50f1a1e20ccc19e8fd2a1e33f7c19b90f0b00309048eb57ff87ba461ab05d60b0045582628086332c12204254ac569073a2a52b8ec0290bb2113428c84272e3a18629f8c18727e15fce1d591c89e3f08f478f5795852e3f6a9f8c0390492048cb184ff79fee594a500c5e1050600c24f2c2c10d09276633b84db0e66556440b89bf8fb24a349a1852b0e8526be331865b16d9267601f959486db156c1b6498b82c20dba437c38d143921b61ef840c8b4f169c4f293f113164b044ce839b0ad22804437886d078226bc0c89239031a06940ad805513b200dc01187332576031441c89bf29ab495ca3049af8b4e27949f8898b07820e6c2b489af07ba1c144ffc16106de0dcc195979113df16dc30389cb8dee1caa4d7c5a713ca4fc44c583c12582267450089d90dfe0f649df8733107220ec92b87a913de272c4fe89af27525994c0049fd86f64b0a4f7c9d90b4e279450083c127e2262c960899d07b24efc41c92572f2a27f439986ff073621bc436874f13fe5354b9f89ef137e5fdc93280c504d256d49da857d07fe0eec158961d230d4fc6bca89fd2fe6156c9f88a010e661cf42d389e50cb627fc3a78f72a7e35e544fe93f110615fce2d383c113c95e562d3925313c94e6e399939a8b4f28044e585a713fa5e544c597ff13b20e542d389fd1402272c1e8926b0dde5e544c597f313fe1c142b4872b0c6a18cc4d789ef05ba1564c01d19907e15e561e8932d8ab64bec40187bd2f294a8e2ad838725a24bea4fbc52b095d169e2c48a010e664a8c4ce83d30ac2272cc01883d1036169c4ff82e50cf216a4263932c8b4f16243a685a7197213dc4c589f702aa4daac01caef29d627fc4fb84f70b4d60064ff973f137d4a8e951926313b14a8e2b0980114020f349df88410f7a272c1bc92a2b00327fc3a69260afd7018c0fd522987920fac91497eaafff49d450057fd8ac64d62bf9d7ff2fe65ff2bffd27513b15ff638283e70d2a1d4c4fe97fd2ff60e54bd9974913395ff639989fd1316156c97d87f7251a5ff43a347ff8f6646643ff928d272314949c857fd8cf2272abfdc3e324455fe60b481beafef057c04191acafeb45347fc827921255cc61c3855b2e620fba977c3d32aee4bba91ac37924695fce1e889caafe3179439356ed9eca5bb47ab57ef8c0e47a2bf6ce951ee20cfc7ab521186aa) (q (ReplayFast.packedGroup 6 0x19dc3e280d5209926f64e189bd26ee2d7a4dec9c324a6167c2cc865b137a3d6454b935d16b6133459e867b05ca1abc40b87d9251a4d0c295939916c13d664de89c30cb6494c2cf8b6126b613e45ad9509104e5d4a4dec9c30cb61a5433792530b3e26f417d96949387270c92993710d2a19bc2cf85991eb20b9459e4f598cb61a54b4a4b679eb21d1a4e1d2532612157c2cc858926e2566c2d484c716ce270c2cf8b3d063a2dd4c0280d705c66142c3ac65b23014cae37f83d726c54ae61c3932a8eff157495c44d581aa135421b81550efe1deac39c1cf039a0942914c379245161c638097b284770dc411d8c84accf4fb40599666b0df13ec25e586d8e06187c396438382ae0e0a9e3c147278d61ae819821b20354e561c39394b0d3155428f58678c365e129a2c1472689619677b821b1e35618e10c8ef6b0c3145ca14585f80720542c2ec047085940060ae81bd2002063ab9dc55b02ae5cea3d6c15707061eb45a8585ba5861eb45a958598316060c2a75857aa660702470c4e511c150f626484cb16b949be937943c84cf0134226807328e216ba06fc6450d7219b2054c0a90596127c06f8266acdf153c1b1966eb0ab17ec30b880923ca0b244035853867e3c32c25c26f3095541610a9504b0a3397c7a1982f1e7954162fe844d0bbe201c32f9504b09f0104c26c26f23a147fe01991fea35f09bc8d741f1809e17f410a81f0b09717ac318584984de611e01d91d0b07f09bc7ed570d80aa061404c557f825a0c726d2cda51b89540eb868f6c9a5717f4a81407598c209bc03a984704ee60fa03ac07518c209bcabf8fdb1a7609ec695557f80ea318413785f12afe5b7469f557f807655fac23cc611df209bc13d9846b0831724baa407598c209bc03a984104f609dcc23cf0b2dba3c3ac22c5490e49610603a8c6104de3be4c1fc2831e565b747984f298e4a1c14380832c9b8f3c9c13b8f0080eb09bc03a8da51d9a4f1c03acf291e323184137983f00ea17c478f8dc72dba6004393407584f63c64013806704de3e04c2085f51e3e60048f3962d1f163c94100822b0bb63c742fe804f0c3251c403a584184f63a6c78c8f81308a3e52c1fc26f307d3ca678c8c6104de3ca4c1fd1890baa17c4c204f299e323ca41378e8d307e371cc228f2eb07f3c64c1f58458a3202f42d3584184de6004013804523a20804115983f04f63e2c7928f1d0bfa013c30c880d0ebe02f4039583f9e56124c794583d847a1c9a792cf8b089a3e026d2cf6d04f63c9a630c26f18c23c94c1e8dbd0be261048c48049007636941398e8d1e5234ac0848dc71e5e14642d34dc78be2371a6d2cf25307a36f463085f104de36946e78dc7af8219c26d2cf25307a36f4c20803b1a1601246e3826f18c217c48c48da50a3252d42d382ef05e6043c6e4983f17ba0e6419f8dc29b7b61146de82711b71611613e82731df1610e1398f26b08309bcb088c60b07f1b2c6e8583d9e4a31847918dbf04de09dc77d85f123123a3c33897c11e8a17248ec94b500160ce419f8f331e6a0e4c19657c18b921bdab90c5c90ce13c96630826f1e4a5514b90983b2f8a068cbe091e10ce15f16be28f36b077318c1388c5aaf830674be08e8f04e23a2abe0c5ed2f823d141a08efab033111404d57c184de19bc0ce85ef0bda09c478285a72f82349c01b9818af83043cbe0581984de06742f785ed04e23c142d3866f019e02ac72c81072f833c1c3658f0eae433c94aa2826f18c2317c77c8f27033a068c74691e10ce217b41a08f2e9e4b5104630c26f2e0e5bd4b908c6118fa31ec79582711eda3c2c0ce81a300823a6c9c794511f2a0ea419c8f5098c309bc13f82751df231847938c5f008206740d1938f28a20ea47928e8d06723cbab90c26f2e0e5bd47918f4118ca318c13c8efb1e6e01040d1938f033a3a3c02083a928a23ccc19c8f44ae0f5c1c140827b1e455c1e79582731e815bd66df8dcd04ea36f2b6bc0912425507e2ad941eadab0b8c69656c1a38a4c5ab55c5572d19460e1e995768f8b1e1442087810fbe03548c145e38bc6109c3e281c4abdf10dc983538ba716026c01b81a697872f0ca1b5595a6c2153aa63d5d30ece2d62909c56924255176187809102614fe69208746a60f1a0c98353e5890657ba4fbc57113ed484e1ce8194a333531c9fc50d385c60fc2800c9f9034d0d469af84e5107620d43d483509efb06f400b801d01e5396e1d297bc99fb340c65b869b0d4a33f25e3c053006e5f025e1c7e30fb24f7a5dfd3050e792eee1848408976f1a0c3a54baf8ea251725a5c52f26bd2c4e222842309c237249f28f7c836f0f6c0db4abb89d620d21f5c2dd07d5294e301863a93bb108c86949239776277457a8baf12462f0cbd388030f7a294c1bb96c107e9294e5dd89dd15ea2ebc4918bc32f4e200c3de8abb14a606fc1e396c107e1294e5a58bbb13ba248c5e197a70ff2186c55d9001162615340ae8a53178e01b45db86392426520c37784212f062efa5e3caf5175e0e1c6984b4b9776277457a8baf12462f0cbd387fb247a2aec0338b4b02a60574529855b070e05f25a5cbbb13ba2bd45d7892317865e9c4018771157606f406896c109ca0462492c5550f45248e2c48abb1776277457a8baf124624945a583c32d5656d40d580b9007e56549b083c71cb65b0406883f10f72) (ReplayFast.packedGroup 6 0x7fc265895912aa156448785cb003a4dec2ce87f70fb253a406882cb059e0b0c788830d04d90dfe20988990b9617144be86892aca243c2e28597002e498c49481ff0946228c2b4815d311252f446e837f03d640dc38890628947156c9ee92972961104e44c8483082625f44a192c107be0704451890f01a2156ca7393cf2961104e4a183df062a1d3ca4640db836201a444c84cb0906128c25286ff27761bfc25180db0996163433b84ab0ab6055c2ce88350fee15b453f8437082512ae06d84ab0ab2132c2ce87f70fb253a406887e5111912ae446890b1a8223fa252c0db24c623e2251c3c701b6132c0e09223111a03442ad859d0fee1f6425594e90cee104ec5688fe81b7132c34180db2c2e0f1c0e080d102fb12acbb240db89961494295859d279e4d0a034c0691132132c06d817d12fa5e1c485417d9132132c06d817d0b421fdc3ec95c7121d05f6644889881b755ac44c4069836222644ac956d1d0601a4c5a88c081b31ccca304069913206c44ac956d1d0616348de806901b224b44a18913086e15640ac83d90dfe1fbc3fb80f714fe15bc98740d983622564ab6889901b22554494855902b205f42ce40d983622564ab680d92efa245a06cc89912b255b4bc394db0fee269447c406992b21a54209930d0ab6055498f80d904022114bc386810cfa0f4c659859d2e8657543fb87f90ff620fc29492370fa21f2caec80db094a128c0cc86fb11fe211c4ab8ead00d2114421296b0908b1fbc0bec7f701ee5cbc48740d982aa03644aa88dd00e20e2c8c740d982aa156c20997870d0219f41e98cb30b3a5d0caea87f70ff21fec41f8529246e1f443e595d901b6036425284a303321bec0be88cf108a3ab44ab806926921094228417d871605f403888fe9a87089410f8d42a61b4c3498fc9432f0e23f2986d30d11465e1c446530d92b24c344aa94db0fee1f64c5394e8a61b15a4bc3959f2ac20e54463838518d546f64ac91bd0ab21d3c18a87ef0fee1f64a7480dd261a0f04208839b11194c363a783c11a9e4ea41ee88c7261a23e2741ce8326f625648dec9552f0e23fa741c95926f622d23bdd4db23061fda0d8c89931761dec74193fb1182243cc52969707aa24a498f89550ab246f40d89718b14b250c1e79696a7f7629426c8733317e5a5c2d093892f0e0f4c3fb87d927f623f447c931f11fd62fe39984d9094e62d634188aa894f120c25358a990061dc40894e838b32142c00b801d01e22264c5d85cb0b8a1a2474180d52ad722f464488c09d071364ab58e829d5b4df42ed85d709292d562ed937c8ef71dec2cc850b113262ec26c98b50ea63e223bdd8b5113262ec26c85a10fee1dec4a187331d591dee44c98bb09b21684c5487fb247a106c20e8f7d16aa156cc5f892902ae0e04470877b02fa23744aa80670c6a63062b2847ab17f13642d087f7251a1cccb5293a511f162f617192a987924aa2c5ac01d002e62d2bc3c0dd0d060f6cbc3904cb17721f4c5ccedb0b4d62c634198b0b14b0354c5258b7924625f493a893eb16b0f7cc59c0f3038162c633b890ab15f0f1c91147438cee1bfc3a158ad92b2242a0dbc0dd036d2d565aa889111461fdc94693a4b1571a0c1eb8e80b153007400b80f323a9629e06e890e9cbb39741648e66b14b035c4555549aa92241abd8d0131ca609dc851572d84e63742abdd093219209d48a6476f8ede0fcaa6ec55b27054da606b972c9d5b5a9447e4af587c22bd2753c55326d13a967568ea506660cdc75354198fee1fba7bec15d1ef94ff604b86392af54a4619d8f48a42b19dc8ed4fe98e9a25f2774c6f524d12d56a6e85a1112e131c26b9417113d257e27e941692b31404a0b4957886e13443ab817d08a6176c1c5937c925f25e44948169116d226644c895e9233164c2c493fc916f1c145aa489992ae1ccc45b96ab113122de4ac891912be22dc93a892e92b33ba44ac85932ac13ba64af89571db71ccc9264ead9d4a3ab419883351fd12d562c98561297923462e28017314922de45b891912ae173c2de86f70dea2344bb18c832ac1234645b891911a248e444c4947848e5ec2468c8b7123216f42e786f712ae1bd41c7841b02963b6c774838911a248542118946916f22dc9298958916f257c4ab85532832226437a929116aa22dc0a3924aa833255c2a9814b02ae0df4a0c5503aa063c02c52c30f03f5628e1eb947cb1431c142cb81692979627e0a392388eaf15643ab57ab9bb237f413c8e2eabef5eac2ce467b97b219ec5c752f7852e479a8ffc6672bed17662ec844d23fd46b68d6856725ed627632d8483099a052c9a551db886e108c8ed589b8bea5db2c4cc2432c09500e0ab9402b12f03fc685576b800e5daa973ce131bb209c46fe44a9886e108c24196e525ce12a2c4ac6f52f09624e97d852526bd62461e3947cb11f351c1068fa0b11b50c413685c90659622e3d4883b277d62260ae96d6a7bb0e049ee58878cee26fac42c2e516cd620e1eb9616b10320f43ef93dea5a70fcc969877ab0ff0554919587d840a42dac3dc64d0d255dce38283932ee561e625a868eb0ef60bc7cc585180ce4f02800d001073a48eabbcc2f52ef14fbe1c693eea507460c94157738ac21d34bb947c589b61f12a84c09724251f161e987c49eb3092c18c4a97899a196c39997530cee270e4df88268f8b))))) (q (q (q (ReplayFast.packedGroup 6 0x48f42b2863927fa628423d888d11f2019ca6e491790ae245c485801d002e3e747d180ee9f3b241c42b890b2f4e1ff440d8f9c9f47159448384ef083610741ef83e10382488c47c80d1111a464c3fd8803247a1dc4b9d81192f02231a7cec069083e1074b0d84c4922f242c483885711fa3e7447f859b10061dc47c684ef003a005c48b8f9f80d2107c20e850d097d3e76483885711fa3e3448585651202465c40187fd0ee2206c48384ef00d2106c20f841d0cb65564a1186750c221314916847a922f03440778119122e5c6c03388c7111a05749094f8d9f1a24fc47e82e710c93e367be890b05c621e27bec2e505f6215a213c44d084d3ab6364961e8fff0f4c3ff4e8381565f4a4fdc2e713f5178e1ef948c806b00d42f1486d878221b2740c74f275139d613e97ae9ce30a7cb6e4e6f823a59a211cc2392a7926fe20f89be9b6b56040344dadab1a01a26c5c03b3131357e14c95629aab0a9ca644655816a19526a8c2e305b2167a6a7d1e90b82483a6a0c50129bd32262ad943e93f7035cae449d981ae5a624dfd73700d1257e2db85c30ded255e3a7928a925f1394be749198ece1db407b87fd2f11245e8cc881491bf050402381508bc317848c248b784fe0a046dc48a7866a0ce480a46918d22229c7e3820f2009229e104820321ad1a46829902104363e8a108c211114e1a4411282231aa9229e1088d512036089c81942118422229c106820f1ae5229e1088d5f042a42da108c20b042608446b34899914e2264bd6820b04263f22453c8a730d6085c10f9022914f3e7c7ce82251f492266101820930f9211e2cb85870a8206fa422c5b92f811f168ae8eae8f43132c4fd4755a96626342738a788e9302c40e046819b5e36d41998dac8cfb1784a7945a3a15a3f2c19a8ec68b1b133c9f2456f9f1a15bc34d869f1f1515be7a086971e7d15b62b3808d031d0bf619a929083db0bf43d081ec8a53111422144d59e2e3cdc1608f6e894b0f7c07481c089470f449cd44138ad24f320d8c3db26d503c68b791730d2e45d206dc68307a21d22034c06924a6036c07880690ac222649bb88bd118219dc48c873103624d64b5384c7114e26fc4139460836303c406d806911324ddc46088bd1166128c42740f1836203c4209894281e301a42c481b100d2036c44c85cb003a171400b8413094a1d3449f86890cee1354078886501aa399a26ac59309aa55848e38913267224b226ac933112a4dc4c4e892c894b497c0344413a4a601a20d8c41300d206c406d88990b9600742de8017094a1a5426a80f110fa0354334865b1cc913569ad84ff0d2a106caad95892d4e23c47c044a58b26558420d800f002e228c4be895f2ee6255446e809f09920e2c03884d510fa140caad8d8a8827104c03481b11132129439983d3116e054c2c99561001e005c9b5888d12161d344af97730a0623fc04f88c7099201c46c944a587a601a40d888b702a6226425280d503721e14420935f0a564e7a252c73307a622dc0a984a488270f4c03481b1116e054c44c87c508261ccc252d36b10ad104e44c83d30cee1ccc3a3883924ae104a0d8c0691132003c010801d002e06c425295eb12520f4c33b87330e8e20e492b87c510be5a9ca3088de894b24a44af89170e9a5e6c42f8437304e32e4448441380d21584b5393590a0623c439e41b18362243c77489008363226406e83cb07ce005c2e281ff003a036c07c80691132172c34983e531563a04737956505820b240f5891912fa39d473888dd060e194a034c06912f206c42e585c50a521a24209806901b622e444c801d002e241c07c80dd094906c60348733036224dc06d88b911320f744839715124114a62098069036224dc39980db1172226429483c707ba241c49080dd02b21bfc9b7874a8a5301a40d889370e9e104c1e080db117222642e5801d0b8a005c6a780f110e603544838693094b0f6c740441380d222643418906836301a406d88b911320f4c0d8896686ff05541c397972b761edc292971083631ccc37a9225104e4a34a75890681b701a406d837f03623df444e41b1836201a406d837f10e622644bc87330826248437f83812a91104ec5085512d1a259a1bfc1b101b601a41bf8413094a24bc7be88a307021624bde873105f60fd43da84aba4ae519a252c4130ac23fa4930441386fe1584c5088990826128e17d89d888270f9c2c491bb316d0dfe44c887d152e4ddc43c41b18362494c9bb88990b9617142de893f12861a2433b86690cb63e4a0d8c069126e0f7c06d801d002e62ca06dc0691132172c2e2801701b606c449b92c107be0f8444e89791242241c34981ff0d060f5c3aa88d507320df488e41b18362250c2de85cb2f3619a444c841b0b8a1d44344897d28d2556cab2865b22c906c644c85613142494c48c937126b2244c398892d098e526c47e40db9132036c0d885612f36628448c96a726e24d6439888f1098e62c44df881706fe248c485949b12a10dfeacb96b705ca26da0d8c89900d2036c2e585c524c6248448386930dfe0f3434183e70b9616f43999363129e25644ba86690ea661d206dc0691132172c2e285bd002e25e4497979b068a25f434481ff099a19a448795650cb60b941e4918122e2572c82e91590b460b1cbde83b1213d01a644c85cb0b8a06c403480db06fe1a4c93185c5002e) (ReplayFast.packedGroup 6 0x9d4a4054dd8bea18c2a47d48f1b25532613c8ec6a0cf55bc83354bd9d723acc13f8ea0a94f09cc13a8db728823bcaa4dc4832695523616a90d104fe09f472954699f163e042248f868d131a242b753c38b5a10228c9c4ef2786464aa25c2892949269e27786b28b5b269c2d683dd07ee0c0ca0bd20928965fb4c4d9416a8974824bff94330b765964943543fa8664a1aa11c67927c948267ab8f4b065e0ccc1988f711e025ba474a51a781d6469a8f9c5bf0ba21bda7f2c5c323e53d96ae98679102e1aba7a7c65b13652efe1da92090771269e4d384050b5a3d94a3b9263177e0a1c1da920b1e9d2efe7b29263134e1014a3b85ad250e505c90593b524e62efa7b2c9a7080a16b41818fe51eca505c0a387511a3a4b1c5968b0107b62a22a0bcf571e020cec74a4fe5880a3d3c143982c9e9f4a1c14c8287305534765818a8b07b62cc25dfc28903552ebe7838f5b065e3d3a4d3c5ad078a10322d6c30906160c0c200840707f63f944d3838f175e2a040df8167038251dc2be85610b5a529493992811a3a482c79485bb0b8613c431d49a78736269c7f28303071e2a024d3c3fb08020ddc184830b06060b54a0b8a1f134e2c145818bbf23261fec401923d0ee2156c95381c102a603440bc93c7022d505e7f283fb080e0c2418583030382498cc2b941707ae2ccc59889b509de3c847c482cd30ed505e49189a916222c54277867930ee3e229fdc679267a4f9696b95589fcb101cb254a81aa522a0457c4fc99fca08741118fc89fcb42dc10c8fe4a7bb035c983457389ce196c2b953cf81d204da9ddc15d031d4ea63fb97a6a73f146439c539b85e2605a7e5cde31f9641c413b8e1aa7130fc43d987bb26f74a349559892a02b0cbc19990149f635c1cb7a4ddda6f64e247d8827b1bb94e2614182791c014dee7208ffb04ee42529bad7ab04f60a0c7d650b5a16a4dd4857832f1f994dd619e83331f7d437670883331c3942d685e8fc1066e429a855d0ab216a0ccc86e43eb870a0faa800c5692001347605880f2820b041469b8e6302063cf2082c105020e043c68e41059a5a041472f5255873e49529b7d36f07a20f4c553536f972a0f3c569536b897214229b1c5dd044246123c6c0270f194d0ebd08724a673198c6e68f2b04ee3c2a84ec7332711401e84e8e4704ee401a5dfcb0509de269a152c5f1054a46222b9c5730aea2efc24c531faf16247a987cfeb06623f7267cccf91aa54c368d587388bcf14ec96685e70e5933e667c9042a5cf2bcc0c752978e56251c1a65291808a0792945c5f10bda0d3267cc2211f4133c697893be95d72bac6788cf895032c1c1ec8a80993b0f241e68ba498373164682851919e5304e609821b0432306a609cc13044e327291bc20f00a12bae2478aeaa45b08bc65651c78af206aa8dec5410a6606528ccc24503c901462fe8050a31f00f4aa7515d8bba08242fe8616a23b111405050f185825bba862c51720bb061cc2f505386b632aa81bc6d7097940ce2a0853302520652811c6cb0a1940862ff9513200b5bfc3424fe984de09d48c48da89f8f431470a827b20d13edeb6f956904e6421a7d2d6df2171378e6f1827d050209cc7db4de39ba6378c1388e089ba709d413f8dd29f4709f41408ca09f3b0cf4c0e4f7d8aae4a92770c6c10ea533c62498cf09daf17b4bd04dbd82aa529a6b1c5b70b721a2a575c49119e5243e00b801d01dd241e2aa8aea9203139c27189f091ff02c407748fd87e6489c3a3434d9dae0d34754833d1dc123e687897be918f2f3c27089e88f2f1c141f242658c860b2405395230f2e09921d8c3b10b0d22ae97388ab1f8209cc7d648ab84fa09dc833488d9b7a602214fc29f0639215e17195d301a65a6a1f4c90f1efa241c03488c71f3a13cc47f855909f6131c20f85cf083a00742de80170b3a1fdc1f488fd0e9e215c45580ef134a131447c86bb071e1bdc3934857918e1d3c0348f9d09f6215c27988ff001e005c960888d013659721f4cf7d120e231c0348f9d09e623fc2ac84c70b3a1fec3e587f7251a1ccc27d88570b2a106c0078017274a23e4ab0888d013601b4480842308a6363c296852b0dae512c41a83e91ac53e767d188c7121e3df44838f9d11fa01a42ca8733282e23fca6d87f7251a4e9447c9561111a5aac4804f9d918e243c3998f7d120e3e8c034841f083a12fc7ce80e911560c5425e8675282e1d3c47f94db0fee4a3495d874711f20f1c1c783c108153e8e4638f7d120e505c26e88fe9f3b231c7ce941711fd3e7642b8f7d120e231c275874f1f113df6463890b80d213de27b9374918f231c485925311f9242e4878069118e107420f85cb0b8a1a2c25e84f111fe36b442b8017003a36d4077800f12161d9c9468f7d111a026c03685892f7a34fc39885a52512628447c4f7d92161d9c94688c71b5a243c00b801d1b6a03bc034859502ba158ca5e86f90b12488cbde83c70e621d12485c8c71b5a242c7be8069083a107c2e585c50d1612f427888ff098e215c00b801d1b6a03bc0688117023202e40368589111a06ac72d9222918f231c2e285cb00d2107c20e8f9d09ea560a7cec90b120e23fc2cd87f924ae243c48bc65b2ea5231e034841f0b9610742e288c70a1a560a463c01d002e231c0778db4918f215c48397a71216215c48b82f9118e241c20d841d0ff6)) (q (ReplayFast.packedGroup 6 0x57492e92e6a943107420f94a0ad6f0f24b5b93a4a66f0becb6f4f79812a4cda344c5b70b721a227a6cf791e060cdc7a657ab87a22ab2799cf331e8a0cdc77d56cb87a25b2abcfd61715515e26272977caf0f01a427d954e918b05541c388c4a6ff13249bf569bad360f341e48aaeaf0318ccb975773a4ea248a9bac3cd26e9585e1e89616a5334a64bd3576585c62e6a744c68f01ae3a22827c29d0639027e827809eae9f1ccc96ad27707de14bc29292d4a9d71a0cc4094eaae6f12fc03455eb8cb657aa254c555099212a2b98c3cf05ae600ab97c0930a0260c21b7c3a3074e0dbab8dc7030e0247fa8d9d1b306e55c661e883d315555c561e883cd138d5c461418dc4ad3f0f44869547185ae27322d7c5af05c65a7a2d7c9c505ae274203bc5af28e201dab85cbc5166207ac5d157078c664c8ab80c53b0a9a1c924fbc6330aca4c8a407c393101d036e1e8868301b627dca75561785c64e224c5c7051315489e99e92272c2d5bd60af807b032942ee1c290baaddf4d840de46f387021bca8d9c54f23665faab6fc2e513a15b769469398ad6f489c1f5424f839e073412756b1a86a147ab4dcabd07a22a8ab4cc67907a21cccc425693a5360f24523568dad261ee2b45c2e92e9d4ade21b84c9256d59a6c1d8c5eac973a547b385191ee1586e1568f9d056149661bc8a50a04f496497d4d6b9ad608548135235879648d20b8c77f09da05c2b0bc2e52bf70f241f846b185ca138c35855eb89c61aba356c65b0d5957663ed80ed00454bce3db852f25e512162428656ab97159c0499106ab93196c92a55b982be0652a35d5b92ab13d961738f6497f710ec3494b9dab721aba5cbd46b173a2fec33c8b96a8d751ac6044b9d8d0619dc5ce55bb80760aaaa0dc3892835565e37f9882ab1b138c2d055838e4e1c0437b5581abf64892417c82f29f54a76277929caae30e5438297b292e325c44b78022aadf042479a556da51e16829cdc2d727354ece1e693b2aad717ac2fa872a8c1719443058692a99f533ca5dcc192ac552862628068a6830e6c9a0548bb1462e229d9c3d116f91bce1e6941e8de30f6c33c957683370e1c1fa41998fee4bea014c15507a61cccbcb86f10de60e1c3d987b50f6e49dc46280f72306495c91e85250dfa06640cd97352ea62bb4971863f009a00a49a45375a5120e04978438b85ea0e2c03583f124ee1edc297852525e54c1e2c6930528c149ee8a28ff1050638da92ac73324fe43e64148838945b0f6c06e93068ad74ecc2b58a2ca17b19542c34ffb8ac64eea7f3c32d0ec9084644c8211007647ba7cec04103c935d626e94da903b36147fc82212291027e07481bd02ba03a425284fb1be6027c7ce8fe7037a05a42a6853b103a1b0435e8d7524f53f9e09c8037026d35d66f9831300fa04e2510c27b1ae925264a4838706f228824a4cb0906fa288a48acec1217a0ce4853409f894a03a427d881d013e04e418986bd0d8206f429d854d02d2057493d409f903a003400a84a501d213ec48a813706261b040de854d02d2057492a809e923f4dd484397ab04ee3f9a48ac81d094a03a49ae95ed0a9605a40ae8ffb0af612040e08915123e25dc49a891b9dd2258a48ac129039a073c48a948b073e18cc44c88db119649d44644915878e19d448d83c71229246e4a0895321f2228248ac91b12922454774892a9237156426e859d28921fe437f97c9123543e626e9730903b03a4bcf881c9f3b03a4a5081bc9baf43e46eb827f1f3943e619783332975405680a90f91fba0cf488754b9868242ba6ebcdd71f7e0a047ec512b9f360d0474f5015a02a3fac19b912aa96f52e4a5b5569aa6632ac09855299ca20ce47114301a0d654a2028c2bf06020142a3ac04f0bfa51d27e3cfc72191099e01682669be7107c6f9556584e6423a7e3cfc72125558e849968b2191553e20e841f097a01a2aa4d0b11c4e0a048894b5b883a107c03484fb16b550f6328869296b72d6c25e45378a6e61125adc7dd169e12fa321d43d16ca13745ad40a98c8602a26f9c41d1ff601a268bc3db14f53436686820f041a345a686cd0d044e37ca848cd111bda085470c4ec3a1623b0c19890a89f8f09cc71f4dff9f8e37fc84882731c7142468488dff850209d46ff54e9a9d23a8a844d70b1e8d3f2e7de8fcb1f9d3fee27d84be9f5b3eb47fd4fd1a14e3f4413f90f4a0cf198c7af4ffba0ce3f027e2cffb1f893cae26f8423093536fe3318de31b7e3d026f1c6631e5536fe1388f0a916f36fc45b8f0b04fa37326dfcefb2e0236fa6eacde31ba941f601d8ceb28a21c9a83bc2731d7e3b241998ec09d7700ec11791d09d6f0a048324eb59d6a3adc844833920ed3ad675a8ebb066241f275ac33f06663ad2a9ec33320e554a675c8eb3050236a2839d0731c1a0a04850506ba0d609cc13d8ec6a0d736ac13a8db29f6f58447d2cfb71f493f2e138827520253ea6138827d1c1d387e70f8fce9bab3f2c6ea82831f5137566ea82791bf13f168358fc49f5b55c47d654f39bce09cc7dd4fad9f5a09d47f354e9a97a09d4755530fafca4c3c75754e7812e18e412c4e1fa0ea09dc70f54dfa1da0a0c70f506ba19a09e48354c8b8666322aa40cde91f9e09cc7de5095850232d277ac2811fcd3b7677a8edd067a0cfc7574edd9dba0d047f54ffba9023fec1389094a903) (q (ReplayFast.packedGroup 6 0xfc45b387b50cee495cb9f8b4491fb275c4c38999137219dc1c383d305e223f2c88c7eb302d643e2d389d50dea196c3e94a13952e284ac86c65b0f6a642e92b9752a9d729a453794eb148926960e68dd48eef26943d9411b8eee046ac84c06d1a755716a3082d72b89641e0689734b20b1cccbcc59019a5a3cec2268f3ea743163c37f93a1274963e6a30929f2da5344e2419332944328846894d5b833a4ce2510ca211ab5403eae987b32d3d3ee63318d3a9bcb379413c82771c9d382e84f8e0b05063ee26f2d00f04f637924d6c4e513593f9e005803f1fcd63aec7598f886c716dcc80436186c20d8ac81c7a1140564062e08670b017015c2b4980ab1af635c26e84cb1791109e0168426b1ff032c33758fd899e13945ea5499823a5262a71d4e317e613245ff58fba88204eac7cd13d1afa1134899589789c6625ac7bc2731c695cde0b181bca827107420f9736a6330044a0941ef80724c640f74ae9815a2ba2153c2a7265d38f631a863301390ade15b88069b6336c471985191c7926ce4d98d611c2a042c86058d7979a13245ea57f18bda5fc26e3cdc71b89634601c98d6b11f6344c47901cb1eb0a0c71f57b58c1a5ed2ae1c1bf2b856326137826ca0f341e483f57afb1923cda91bc67d290e5eba8eec4450a19015602a92f8857f0afc8ee9236b1e700ecb024d2b809e34aac68d88f31a23f0ac6ac04f31a950be6998dc502163da292dc1e123a216e4a174bfb8aca60c492d8bfab1e35ba439358efa4e606aac76d041211a0b248a0521bab2a486a480c4ed120117de18c80cb063d01262fb804923da0c1c8ec5079868e41e2c5fc007317d2bf61658afcb1d763ac89a844f1af563ae224844b1afd3f4e27084e516453b3e0c394f89d533b3c7e983311d513b3e197833b1d9d63a609f818302a1552e2b4839e806317f42ee8615290e00c267cd54b19f139f626285069cd339f46d082831cd1552ec748209042a351a9b1c5dd0442552c9b158e99fe235fc1039042b1bf44fc7f782831c6963461038d60afb3407410a8d60960b1bd42d349b3b1be634216ec9b305ba5f6416f89e8936726cc5828b1c92bf257c39358e7975a48fc5ed58e582aa5eeaacac5972b29638e9b081c2b1c3182434958df821e042471a58dd84a21834aed58c9b1923982c6dd22106e16366382839ea9eb5154a7a58d7a8aa0262c6ac02700e5634e91f85a6b1a33454c67c10d1a6d2bb60aa806d15d9633604e80a10ad26032c65c63f20411e560878f6880071e5400158c9820634ca8a2c27f228911c602b8037025611c2c47d88f0432080c6a958c7893a63162228508aa1b0b04a8645ff8bf617fc821552381f603ba802c5ff200a548ac61c651230959be22797aca30b0a24a0041ef830e5332028c6a900a100062ee85fd22ba202440591e50f1207bc00091848d6f1adc8fb436386c6153a238d70d013a1184238966e93e713944f958bf8b6e07eab7fc2b70bfa185c3fa879aa1e343c4b7f89e4b177032c13655158d2e5452500c20922ba521c500561184de58424f9c4e313e562de2bd81aab16b061c0d253b784de19ba3b0c5ef276d09861308760aa570804bf740a5814a54aa1a4c34926250b761f382dcae332cf41e79718adc35b8455f58b3a9ee2ac455283d7159162c65d68b8b03d62c6ac56c4450a0d62ae3998b66a4b30e1c92c549582aa59fa95cc557257109863ca8260a8bf0254a2f86372929629e0149225253e5e5ab41d68316362f841708b8a85ff479417f58a58bb65eb2c4ec26f019d626601b9630afc35f848a45897899a137c5f45531b12e54c406980dd13c5625e4cd8ac101ae2a92b84d70914cd624e0a585570a3d34ae2eb8d2ab113198c32d8b70a43b16ec90e54e99e5e3d141398dcea993198c7c954bda9d252f413894c8b10b198c74d58838cc63db2c40c27d1e015c467b697111e0161f6137831cb0ef1cccb555875841a3e9a77ac27d1de961aec2391d1008a0632c30d56b23115c862dd9720a48349049df42eb83ae0bac77d585587ae4efa8dfc3db036e1a0c8df58459b72373c99c8337074e3702c1dc2e705be2cbaa1cd4391ead509e37f933d284e27f2c16c3bf07ba102211dc39b02c21c149f7982304764ba2c13c827251a607699a89c8b02f1bd44835713ae2619e433b8b86ae275c4c5eb57c988fe5f22c07c83b0f522092c04c4071ee5502e1df940a8ad7134c2ae86ff0cee10dc2b547078e0e0cac98557b985c25ee2ad0c683099e035cad0440b86161d3c20552e781ae4b9abf9c30b24a15fae1fe83ff21615fa637a8bdcae332a441e88aa0acf359e4b8c8ae2afcf01a40748df31b692d0e137827104e63c045a18dc4a78310849e047ab8f3e1eaa582c2e316095f9617782f1140d5f4e99b8a0705c62e92bbad77507e10b7616e97d8973b19e45ce57c9a8560ee2be3c4cd2fd1129e26584a693cb17fc4f244ada58212b2261d54f0985374e1408dd2884f176c21357bf8af26182bd7c2152f8d4d8e01593628bcf15342f34e758bba39d205dc027017527be2e189eeac130804b04575f888a5f9a127c24f2ebd5eb610a9854a84b0f0cbf944b38b2a12caa04c4ed281136460338d90a4bb5094c078103312d408624f82cf2041348607f8d208d0f4d3c92e44858d0e09ac24256df896e153a9bfc3a326714b9e241937ea4bb) (ReplayFast.packedGroup 6 0x33a419084f9267231ec5094ce9adfa167c2c485931baa50945feccc11f46311a542c74d0cde1d649298b7b0b122e042cf865d11fa1c442b08a8517fa62cc6748d5b933627ac92a89d299d316242c984f907ca33a25fec589034e164c0229189237205442db816d0a2e153c5fe88d991b227aa5fed37109f2110a542c75924a616242cf865d11fa1c7c0d3839d2dfa2ff45424d3b8cee2b0492a8ba899d337746748a1296f70f0c5bd4c9d9a5a3cfc1108efa97fb3c2c69d82211f152e96c17856e972f61dc5614b7b8eb2494c3a6866f16f52a165428b0924aa2c7a5bdc59f05e603ec5b3c31d13712d7eab5863091b31ccc46c4b459a6255bc6e14b4194b22a36c3b8bd291fb494c3ac874d0786167c337906691b3169cb5589888f07197417897032cfa1e0a46bc3952601214e0ce8fb08eb3235c42988d911fa196c3a685891702131c9ae806926e20f0c3378a8d0eb21bd4adb88310fd6241c4c1895327b11d665f88b6f17fa2e5c17892790eb24f7a546c1a7025a4cec0e981cd121a0b942d148fd91b2235c429874d0ac223f48d0815d1ff64f3491187e524260ddc38f83c724064cdca9983ed07861ed4b7e92571022077cbb38b2c91fb0f0c47e499582d256a4aec81bc91fb1d3446b88530b1219bc47e84452b3626f44ca976710621f543f581d913221634538499594ee169c5fe83870b1a5accb4e48fd8cb623f437a8983260656da4c1c6f503b2241c53548fd94ee169cc848bf091b3235c42988d92ffa26549b884f90786260c5508adf15a623f4bb34983a3422a344c189b716672da406e97c693071bd4bb388310fd6260c1bc890717712a365e0977f16de2ff41bc82f107da1ecc3ec95c7173d265646c874d11ae214c1e197fd098e162433789951542268c56f865d017a1bd499993f709062b4cacd8ad8932b468432d899506ee0de40c689df169a067495f4995932a26dc4e296c7169926564ca86f5130526565e0977f2d11236646c937111ae214c2c48b81098e13e44ca865b151a29ac05c8a7715271bd49fb4a8d91ae214c53884830cb629ac2c48b81098e069c0a3934b14ed284e1d590bc932b235c42983870e9a16245c084f9098e4dc41e1866f132a2a845698ad90cba120cb4e8f5f1a761ed438f87d12d1e3c924cac74d078619bc1c3858917020554aaf8995025a2dbc17889b98cba3d024cac38702aa4dc42c481a7028e26544de855d25ca0b945a04995870e0554aaf82f125ca15745f84983ad3a4a7cb68495d83b2169a46cc8d710a61d341e1866f0ae628dc4e289bd0cb664222b9c3c30cde0f9c178865d12ba286c4c880bd0ae6373491a819d14aa3a6c46c833b067e3c2ca6e8f9492bb0f0c1f383871e823d7c190823d0e323c2c7ca833706823d4474d83a71ab523667a088d91ebd235e429874d11ae158cbfe91a112fa25ec60486f512ba2b940ae93cd24461f9457892130e321c7c5038b3324060bd487295331ad5257637a91a112460de4bfe84c711da281c9b884f917ee300c21b8555120e108c24193f50fc65b1405c87d905aa5bc2476c15907960de4919967f078626da46bc8d710a61d341e18b7491af214c3a688d724c6248c1bc8663174a327416b95cd0dea302246bc74d11da235c9b8826f10a61d34337866314fa2fdc1c38f5f1a760e4c0388b3291af214c3a6826f07ce19bc33188d7140d23b6491885306f229f457281572d5123661c9832091af0bbcb4a48538e9a0f0c2b0885326b213e446b91a111da236247ed911106123663998923274a3ba441c94d516d9235e2b0885326b213e41e188d711b223b647689b7244e2a5c5a248ed8e660bc459f8a9728c22dec413928d0945236646b874d2ee5235e1e1856110a64d6446b92630b325a6459e84f905e22a645498a1291af214c931874d078619bc46b88ed153d235e931856126b213e49b8873312ba0e1c47e82e90cc63d7c38c83931f2a2a3446c88d70051257650c83d329d523f6399895c90a70f0c3a6885310eb21d4931859924ea5a6459e89c710ea197417d83e70cde5a5243ad2632ee5214e47e91a110ea21461e18733137221444bf899505e22572428ca991306214c42898a695330f4c39997030f6a495cb9f4a0b952e2a624dcc3c332260f4c17d96990e6626e45058a93870e64341fa49b985f628344aec387152521d61e1874d0e66257443a89b907a6286454f838715db0bbc549d15507e926e639988ef31f22a7a477c9b905de23b64778a3511da629a4dcc73325de0fc433a87b30f6a1edc07b928d24ae48f49af852f0a4a06e439d80d1234a51845af8aed146925764ae83d32f552576399887512ba2b5c9838a9e92bb256c3d997972da628d24adc0f7251a4d7c29781b901aa25744ad98a714dd21d64c7887710ea629c4d048fd87861d34bb988fd105e489c59f82f1136d20bebfe84c7105e13c4c8782fb15260f4c4dc4a9395262adc559865d156b1bd4ac549b98e665a641f887b524ae51844db482f93720bec41783d316cd20be55a8a93156e19dc417976693731ccc4dc89d71332169c33b83d327f25d9a47ec74d07865dcc2c4927511fa573cacd866f32260f4c5078ab32b326422c89c2fb321a0fc2ae7d275130e217442c98a7133123f6399927511fa0becc8983d3156a283c549867709b60e1cb4e95cf29f5644e93a8b678e66)))) (q (q (ReplayFast.packedGroup 6 0x42f422283c3137a19bcbf2866307861d44b4a41918dea344a0bac74d02ea1cd4bfe84f9055204ac0978091032216241e181a70cde611c0c384872b7e1e641e9882f136e077cc02868f217520be6ea83a313711e6645b8a0a890f0aa439a81752ffa04ac2c481a7030e051c1e19371025e02443a681910f320f4cc828b6d16560e14243479995a22b7439989248e6b05d43a681910b120aa403383c3170213e4417879912b61cd2417c2a902ea16243a68b810256069c01c84f9025e0f0c337859302a2145c5098fb09027284c6ea4799945e2a5c51a473594162a7a243c3c3034e00e445583a3216638a4140827d22360a947f0419182ea0aa40c88589170204ac0d381251f6e06f20c8d7fd024a1f920bac75110a2121c1f2817510a21d343a883c31026121c15481910302051c337831d105e5ff42b185890b261e644db87350cf20b948678cbb30f219342a787030d151e664dc8a98890f0aa40ba88510e9a1d4440983c3032206740c08187028e19bc2c4959b2ffa164c382978b2ac20c7424383c707420e8c1d2837100ae3aec932966d1baa56ac2c389b726d61cd433c82e519851cd6c828b6c890f0aa42c4959b2f161c140ce8181030e0f0c2b185930b32262ca968373074e0ea40408ebb1baa59b4b8c8c710b0d06462b185892b36164c0d380372fba5f7c06784870f3202ac1ce95b103224f8c9c7854b0e6e1cd426293810e56358c37b481382ea5ff4154874d0a12025c222875110a216242c983c30cde26f41908813308e30c40c3819d1baa0e8c1d38a13131620bc65d4c318e9a05d415497fd0a12025c1e188130ea20c8422289bd0cde023442885890b2648e40d38a99105e19744dc8cc1074a4e3a59fcc3104ee321a54cc9231dd22cfc17785a693730bc432e90cc905f0f344178922872305841c8819091df0bec43ad68d07e121460ba97fd24461d441e192630746601c93a874d12465a6463089b682eb0aa403383c310ea1d34399817513720f0c4288a9e82eb1d341e182a900ce05d4477895b1532263a4adc3d30e66256a0bac74d10ea05d43a6858910ea0aa40338b81098e046c42889a093730f4c4ad88511469256e1c389b891df0f4c39996d30f664a343a2852f0f0623bc4ad417590a2286208dc38705de56f43db87b9247a1db408d817490eb0f0c2c482a9217a4c2443a4fb782c6617a455cfb7115542f685e8017271542f69c59319000e005402996eea13f4e9416b92f0a09f1cc41de49b9a5da26e2705c74d14bd2a1694693be93730fbc97992768fa70c74b264759807250ea154d2530eb21d343e982a906ee2f945ee8a8530ee2b1c4dc8a5e8fa71f4c9b8875924a616245c084c709f20aa41bb8e0b1f4637927fdc3c30b3d3e8e4e1865b02963e8a4e1cbdf0e66270a7d1c73d30ee2f42705c5891702131c9b891a1137206340a383c30b3e198c6b5873d1b862afa6b5cd6b17bd1cf6a1b934b0fce15c4416873c9b87370c5e849c397be270c5e94de594c2295c52d921514b106ce5468ac917b22f7c06a84db2ece5aac0d98826951b2d0426d8a8c8fa70f0c15483771bca26e492987590fa626241be926313a51f4e3ac92530b3e0aa41bb8de513721d343e98a5f017a167c1bb86630cde58b40ce8dcc9bcb0f0c3ac92530b3e16243a686630cde37944f48ac717ca1cccba9882710624a343ea927f0b1a248c5eb91a12b36297cc848bce80eb01d46e64de5a4a61d643e9899b13d6609c48b47d3a4a61d343ac866f0b3e198c3e94dc3a4aa2e9a6b5cbab24aa2b0a4e1c6771386245a69dcd0314c12d0632e8b4129f6642c40c4d0386fa2ec25bdd8770b4d28b621b8a2d148926e62b193cc8fa70c74a4b42a98eb2494c3a682a916f61f4c9ae8bd726e22f3c5f2926312462e34399932a8fa72dec3ac92530e9a0aa45f287d3033a3fec4dc4b7b8e9a0aa43ac9253158e2f94542cbdd2fd261dc9128a5f104e468494692bb124523f65168b8c8fa7494c3a6981b24a61d34154875907861f4c5f28589034e23f44dcc2ed14bd23f638c859f073a5fa458e98152dfa075c7e647d385521d643a69253168a27a2176d87717b90aa692985890eb21d3447e82ed0e3e2e041548dad137204b499d81cf039a52b43e949b985da0aa49ae874d24a616245c088fd0e3e1d642c989b9024e39c40de87e50a8205a41cf823d060a167c33d868f284a2dea4dcd35d0b12164c33d868f0786167c337865d1a0643a47278a1304e6427a154c74d24a60bb43ac8a85209e06747fd82a911b20f0c2cf82f313712e969b081be950b1d3492983c3063a2a125bdcde51c152a1647e82ed24a61d641e1874d0e3e19bc5424b418cee2d02542c3c30b3e16240d38a85074637548c48d630add2a162c48b81174a07023e9c81111951a268808f5306823bf2176c3c311fa494c3a68a850b122e0415484c716f61d642cf865d0d120e541c988d926e204b43e98f4105da288cc3b8b188d131d6492988fd0e9a1c7c542858917020aa45bd859f0cba356c27c84c726e21f4c0968d3b0d1218c23e9cbdf17a21bd43e94d3ba4a61d342c48b81150a1d645bd865d1ab604b41548f4105b613e469d8d6b074636fa6b5c4f92a162a94a7b9158950b0f0c542467bae2619ea674c78510825d1a542c74d24a623f43ac8a85072619bc2c481a72dfa2e042cf865d0b26) (ReplayFast.packedGroup 6 0x1fbe0b6839906ee1fbc18480cb2bf2051c2ad95d711c21ccc4ab83d7219e4efc544945b1071255e55486f525fe4a9455386590cb62ab4371c74f0dc523862ad8adf03b21fb430d875b0ff24ee42ce80672c191fbe0b6839906ee156c1df87ef15024beca3e87f7160e26d4b008a8e8fdf1fbc88d90cf11c11fbeba0877900d627441ea943882db0e6c0b68a39141e29543998a4d0fde0c24afc8147149e154c37a92ff254a292c32c865b09ea255c49147ef930e0d46ae993a882db0e6c1cc837706a257e40a3945502da42e43f792c7144d42e650d90b9142a2b9e9df8a098dea619c41c47ef8736051c1df97bf07320ddc87285530fde4aec41c861b27451fbe2a98a4725fe1bd4535851f0aca1f8c30d8ae70ff227f43f786f9262a29c21a8c35114122604bc48a2a86a3436c5068a1b12fe42e40f587330dfe0d4286dd1550a4a436cc2d9789148d436e86d8990a2ab4ffc5239393132123864708996a23723844d15101877e0694a259464a1cb285453b8a272176290286dc985217625fa868c9c707b626625cbc2df172d433e1c183d7311542ee0ac980f257542e6b098a0ea16f32acaaa50b3841e34a284bcc9d0436086469c4dbd8dfe36f2848c90f1b690cae1959650a0030cb447c4ffba53a29f27f4d6eb2c151de62ad81550ef252427f0c2ab056a09ac3344fbd8ab60554bac94909f6f034495e4fa99dfa0cc477f4fa385024302744c3bf08152b6607d80f51d122b62762c747277e19e45514ebb812e46b272dd6e931e6063254fca9f2231387e19e8e8a998327bc0fd4485a3fe12146604dd385f2374a705c679273137962e285cb0d16553a4c5c98b267932d606b8cb49baf1bbc0a392970325374e1738afa9b870b6c57d44638e1e118a6b5c61d2f09356e84b8f549a431a5c86d4d1baa6606f2689c7032651341e1eb8a3a99eb34fc7a381091ba133060ee85d299775bac0b1936104d22efa65ac4d90d0605f24dcc4e313711b8e31986e2813f13ecaf6854b02c6027a5dbc6ff07ae2eda638c9ef03f130c6c468bbe98075f9c432481389ca204a526ca39149a1a0c2534bfd851640d25cbd8091e6d2dee26698868cf71a5433d4031841200c25b3c69d2cdd0afe10782be88e308dc2384001841200025a0c31328bd28be1408a2e96570e74a7342a989920aa2592d89729c5240607d8900854f048415340a5804e029255ac5d72a2907ce0b581f2890b1cdc2424a9f87f25faa54cc11d31312a5e046922e952704ac08e9413018e0304b774a8d85aa375a51ac21528e928be7f48dd293df1c0c4f74a13811a3cda505cd0d2121084610082108f1b08543c649c3a8ae53ca4dcc4cb14dd26de17389a6934b1844be1498ba5665ee24adc4fb279d23be1eb924091db5234a6f90d091b321d4ba948ab9c3e3ea4a404875904e4dec41848519c1e0a0c7de482f8aa65492409c0bd2bed1f4ebd391ab2f4e13943fc87d12d851e66112820b1e351d363318f968e7b09cc85145a384921cb22b9c14b1d890aa621182a88a074c1424c448799ea341c2498c4a8643348468d42ed8412355a046c08d24bd0aa621b91ca8367108c2aa86f5286a146a0c8c55d00da05d627093268237055c9ce408d8b260aa43a88589023605d404681912ffa0244281812f025613e41e1859f0cde611c3318bfd102506469b885891c162e0427c8de4811b0644bfe84c7023616243a883c30b3e1d34331808d09e20bb40d985a713c2356cc4f873c83670f0c2cf8663098e0bb419081b30cde02f42438dc3152635aa243c3c3247206743e9432193362afc55a8ac285db0f0c337922320024e9c72d83a3033a0c744d284868367198c4f48bcf17ba5fa4ac5408d82361d441e1859f0e9a198c33781912ffa162415485930a12025c04698130642611c6608a131baa06749c783a90b45064608d81750ea22984705898907861d440ba811b14b6245c41887eb0dea241c52b84e70b12167cacd8b4082eb05d43a885890e9a2e0427c84c726e2046c7d182ec82eb05d40d7874d02de046c2c4875105522364176865b0786167c3378573036505d608d875102ea2dec4f541758e9a05bc08d85890ea20aa40ba90bd1702566c26382ed13863fec0b78a8d03222f62176c2ed17c915ce05e959b270e37320bacb971591046e2c482a90b2605d43a6811b26e22e04263812f09f215cc048879926ca051c0c3865b105e1cf459682f7070a184c65a90b9216e4784ac8482f964a0bdc1c28f348f334dc40338bf71812300c9b284230aaa051c28e924f2dc915ce3a6811b02ea4dc42b985891702131c53e865b09f229c4241962f14ee125499f89828e6b56a4a8798da8ae71d342c9811b055216240ba93710ae62e04263812f025613e40b783c30cde069c0a3803902a2145c5098fb116de2d8432d873c8ae71d340ba82a900ce4e54604448782ba142480087db24c9046e3a683c30cde121c3a8811b02ea0aa42b98735138a5f945b347358cde5ff4263806705f62d9c4db8aa1079e034c47745738e9a0f0c3378487023605d45038b7515ca198c05e88ed1b9a248c0ce9238890f1d443a683c302365ff426381750552019c91187e5078e0e8cbe9980701a221d463089c482370aa4033858902ea1d3424383c31702131c08d8573146e4e545b7411b94fa281c08d8b74890f16240ba874d0552)) (q (ReplayFast.packedGroup 6 0x280a205c25b14f6096c605865b140a139c5d182e70ad205b460386f508162cc42d689b517ea1434b2f89dc88172e8c100837b03d631c44ea425b878a05b42a8855b0eaa096cc48840a84b71d542a8825b078a1bfc1b683c70ab64bec3fd923d2e76293212dc7550aa2121439986ff0ab605bc1e2816d12be0f7ca3c8409149a2efc880825b050e0a2414581ab0cb649cca1990fc8eab15442428755154648fc56f4755890a15443aa855b078a4bec3fd923d2e7605b42d68a4d07be2004572837d2c311d561e2816d1346281c4e883df254e51e41be8409149a059c5df865b060607ac0fb8bfc8aa312141e2816d0aa25fcc39989cf078a05b456c92c107be07043aa8409149a0344880814726a229044c58a7495b31bfc2728ad915522b741eb8679281e0b9c9f24ad98e661bfc2a99507106a1fe41eb9257155a2abe37a9292939f169c2a986ff12be4b044c2875507ae20d24afc7a7288626822a8c55110db0f140b697f28aa312142a883c502da257c4368a1b15ca2abc2b48ad92cca2edc2ca837b03d60ff481d495f8aa20f140b6895f07fe44049da8287051206aca1f927292bf10241ef8ae527922b7a2a8c9a325822642242c551090a156cba092fb0fee03dc5a987aba47e2e7a2a8d8d3090b257c3d583c5139e05b48aa8551193a0c2c3a7840b30da0f1cb4b8cbb0c6a61cc39695db0e025e24451848514e132ee50f8351145532763aa977d1ff6291a4e7c159078a05b4bf985ad149a0f1ca0b89b509ca14342d08f3d0fee03dc5a981b901fe5df45ca8b13173d26d631c95091656025c78c948292bf0f140b6837b1ead1eae4da87ab078a05b4bf98a4d0b4e27cc1e395070fee1bd494693bf1d4e27d23d5c20102da1eac64e81f92a7e257a3d5c1af19761d3c100816d0ad231c43d549b5878a273c4da8bb6949b05b49e149b5939e1d3c4da89912b92263a4dac74f02da16b44da86391656025c78c9578936b26d47a79254939f05b410089cf149a07e464ec1af193a32ee1bd90da993b08041e2816d12ba445a4e7c74f139e26444c2942704b5273e100816d2fee07dc3d5c16d0f562744ae489ce8f571eac503837b21751eae0f582e106f6406c1ff87aa976f05b42d68410864339dc19081030212368a4e5c65b261a52c2312c5c30c4a1c0c4e54b9d8c4a5da25cbd5830e592bfe20e841b08e9265e04095b88f4f1e9c4cb83d721a12a9e4ef89a307aa2742487c41d083e01a4487966a8eff588c49147758eea1dfa551c16d07be3a22542c16d2815294e2b28d12949b1c0c2b2975a94734034892821d1b29289e96b939893af275c1eb83d91555275eaff8ae293170f5c33c898a93ab40d481c961d2ea925762b48e5b0e4e1ca44abc94727a11ebe2318a528f5b054c5a847ab83d60f5481847a787b24342371c65b0dfe2e722f1c2131e25164664e90971a4e089c784440f897e130421f91f88707345c50b434f87060d3c814987482db494c0b643fd83f254fcb2985b70e064d0a1dfcd9d1b1e14646924383869e35341018d56869f35b48148fce84b7248c4c789cf219e281a0bdd5bb2edd05b62f1838f04b657442bd95f901960c240b6839907360d3c1e3817b14522a2c5818b1116522cc40aa85910a1e155c0ec87330dfe1f8c9468a7f266a2edc3a58435165e2c9c33a986e82f705ec1c18a1682f75154a278377077e05ec5d18b7f0f562a143f1417b82aa55a40a3837707fa2ef45e2855703b21f8c3f6928d0eb64cd40bd892300ce01c4b048bb487fb0ddc85d8c0703b21fb43ad882300ce01c409d81312df22fd21dfca5114f642ec521434f87360efc939840f0282461c3a781510b7601147f0425b82da0e641bb825b07ba0e6c4ea87af07060554371876b2d92055441287ad0f4e0b46a2d85a684b70ff40b68399077e0ddc93994a50646096c1c7839b05a20d3c3d7cb11247e2ca21a7c34f07072aac5718ab915b60e0c3d781d8869f0554371876b0dfe0f641a787a70c361eac3d6895c8f5707645cd476baabe301a371d55f17790b465288a29131a290c50b8a7b0dfe07ac1ea92c305be034c3d582d087fb05b41cc83bf06ee1b8c1ee83fd07f651940d580b9073627544ab837713aa1dac55589d715c51dae1bb89d5028e1dac51389cd16fe4654a0d4a2786ee27544ebd0cf2cb6276a3b5cba3140a01ac16f80d302221daca0d49d59452290c50b8a7b21762942371c38f0dc5255e5458b03162226c46de8b308fdf07e40fb85c323f91b8e371816f02da0e641df946503560334bdf93b505120a3c207874f0e221c8438f87ef160626c468e983b1e711fbe85b881115fe5c3497c80988dc70e3c0b68399077e51940d593b505120a3c207839b145226345218a1714a25efc16f83d503d61c8485b901e82db05b42f1c3df07320f84c2b81c128f20efc5df86e30bc616b4143910127e25bea371d47907be4b041df84070e9e1b8c940857d28511b8e95383e107be0e641df85bb0b9e32ec06686e3034905b61c7816c8ef343dcaf546e3acb23f820b6c37702da1fbc3bc83092bf2051c2ad95d7157a2adc39986f525fe4a9455986590cb61b8c491477987320efc1bb877913322a8c5cb8a828ef3156c97d87f70ef2255c4d48af92ba62c524abc55b25f61fdc07b806b00e2271c4ef89d507b61bc4ba595772e6a248c4eb86751f6d) (q (ReplayFast.packedGroup 6 0x169c17d85610b5626f42228a31217a01b4c038d2c91c30e3c59b8b6a871f2dbc1c78a9b24c62d1c47092750b3d23861c78a9b07be0f041f09479177e1d24618481faf4a1eea1c7cb6f071e2d1cba08a31103e167cbbe9255078213944d793410b4d207e5b7838f24ea2d1a1c7c8e1146205542ad8b6f25f61fdc07b89010b3e0e3c40f85a716a22cea480c8e11462156c97d88030f7a5e5c5b748e196de1664414859f0ffe0f4c43a859f072a15a4382922507de1bbc1c295710e5654e40ef4829872a08ce0b085690e0a4fbc1ee886f06e608cc436481f87c22a6c1ee83c12bfa103459d8b6d2e8a1d445b546a9873660e2315d7f727d218ac932446b85aa1aa4350445d88ba11ac2a7406380c60d82400c1d128551eb618b972f06311a9e6ca820720b51a8e6548d010442308a149c29328011a7634e90d721c21a64871469d8d4e1a8c34e90e88d4f348486c46a1a2da1a8435391788d531a7c35491708f3f364469b476b9c3e3a4a3aad72d1e61187619b8efe894f3c3c7bd82711e610f1639984a6872f02c40cb43098d9663ea12dc27b20e906ee7878f97050637420bdc5252db905b60a38fbc81c7096c18483c501c605b492840e3878a096c0b680e307be2eea071c25b01c60c240b68a1d02f610241e39253072e06ec3aa88390c3607645de8adb2b9230120ddc25b061205b450e80cb24a6302c5718bc5180e196c0aa81d90b5a1f8c3f6857501ee1d6c0dd957d10450e5e50b8a7b14f25724528417b84b60c240b68409078e57e40a380cb143a038c0bd83970ab618743b58add15ce248a3b5c7330ed652c230ec8e115790e5e50d8a0f141a286450a86ff0cf2138c2a9944882f7096cafc814701960c240bd855b2baa52440aa81770fee019c07b9907026105ee0bd861d12460e5c53a461d8cb6187492a8a4e8c3b1ccc2a99586872f282495d417b94ee29f42a998950c3a52c2071c25b2ba215ec0b6830901965924afc92532d6a15a41cb814d2dea05ec932879f1d06038c4da85048f4f002c010814131b505eeb248de50276008c048826902f51e7e6da8023019220023b5d28f1d891d5639993bf0e8e248c33c8b7e8aa301a427a954e895704c409d84b701f10c2e18589f313e2137c50143838f4e2a9a185c4e50615096e929825a85a7158c4cb926484b705b41e297f305a6096c1f08383133e0f84570865b15c61ccc2738aab05ce19e4357882910310e0e1c1825b05a612ac1f0855b25f61fe430d81d915b912ae12d855b25f61fe492b89170ab64bec3fc861b07c2076456f438385a6096c1f083830eaa285a1c1c2d30706096c1f084ab1432286c5068679090a205c40f928d25564e6429294b089571d5412d438384b60f843aa897e861724042708bf286070334b4842d384b60b4c185874f15090b4e16984ab0aa20c0c399838317422e6c32d85ac870705545a895d30f0a1f8c420933503b23012181c4ab05a605542a88ba301a60e0c1818b3107121daa1c1c3c504b6302c32d8ba305ce05b41f08c0707061bd40a58ec91d863b1c9459414870705bca2a944f01de39ca169c95f04b61c14255855107c205b41ee8e890eaa29e4b108a43266a19e40698383107a20fc3cf923105a607a43d6837292bf154412d875514f512ae2a8825b02da0f747448a03140a1ccc4e69335095620e2400c269016d1d561ee816d10de0c0c43645518aa21d5412d83dd078a05b4c169101149a051c0358fbc8eab154412d8705078a05b41ee8e890eaa20042b489fe90031ccca5985a10fee1fe4ae9925728ce29123aac25b07ba05b474485510e0a200416a830310da28aca598a7d0eaa291c2d0865b0ff2200c3fe95930fa2495c3b8881b14d62d644db85650872019c308872b275611ea400c25b07ba05b4744855110de52cc53e8a470b42196c3fc88030ffa186c3b8881b16b226dc033861114ee1bd44c197830aca4f022a8c25b0aa20f741e2816d305a440452681470712575a2a8c25b07ba05b4744880106061544436c7050ad205848d0837313de32b2400c86f0aa326444c794b30aa2261212dd25304b51dfe32d84e707ae0b9c33c86ff28d51d5653e8a4713f629c2205c3d72b410a2e79593c7286d096e12d828b0815121617386792bd50a2e1e2816d2fe60a2c491440b84b6102c24245ad8dea052c7be448596fe2f1439989db15720f140b697f312461dfca118aee8817096c242840a88af01b422b8b5508a5121643687331246121427787330b5a2df437a95070cb64c322d6c4ef05ce19e42d68ab70ef2541a2d6c4ef0aa31cccab68aee890b26644e38aef107e4aac2d384e32a0d102e12d89df157a2e0c06983c502da5fcc49184ef05ce1684be787f90172186c0d28147312a2f0212dc3c502da1214bf9840b04b615441e283df149a433c5d0828b8cb60f140b683df28f212b45df840924e60a2c143920b21f912161e2816d2fe6096c2a884850816275c3aa87330dfe59542d645518816055c12d837d0ed5102e1e2816d08165fcc12d8551258229e44c68a432c424fea2a8c40b04b64b0453d440b878a05b4bf9840b04b6275c24285510eab1ccc5558ae10eaa3b122a8c5510b5b57245d0455193ae4efc41c883b0c361ea42a885ad100229e459789b5180a605c5f94801a77e1d5641e881b05ce19e4aac45518dfe27f2242c99f2b92) (ReplayFast.packedGroup 6 0x11540f18671105111561e080e30b96007422a826d07be60aa461c0e3001e172c00e88c3019e233e13688cd81c606c400785bd23b23752461c0e30b9616f433844558622424204ec5bd08aa038c007809d23b20e6c2b485cb002e233c4618b971c7a2332461c0e30b9616f43a7866b1185233e2de85cf0dee038c00791d9073615a42e5819527a24b34395874f119b4ab4461c3c11051144e37a88c288ab16f42e786f708aa01a42ca9561001e008400e80170a26250c460892912e20f2c37a88cd011a3dc2289c45500d21654ab0851309ee4242289c8d50a2622ccaa689128a273b6c93a891c88ab02742b480690b2a5584289841d02ba06fc2a783e9078e115437c88a5119a233c46ac92112ce3ba449b48cfac2e24cc2a984e52bd123360078021003a005c4a1892912e225e41bc929a914b02349d848298b96007413681de8d7737fc15881b08b5f3efc7e683391d4511562d3887d10be3ba4432431d9e963d5c1998f7085b3248437f8978822b0a3c15183b481df0fa47c680e303620b6416d8878813b0274077890f212103be04e800f003a033c07185cf00d21654ab08021065a0fa405c85690a26107400b87e502ba488c068854f078e1be438787110e120f0c9e8923b11f2019c0a3819f05325b64bde95850e6203bc2d491bb098e3e3418e81150b4e21f442f8ee918050c760078021003a005c3b38769251a186c3a28955286e25c2077c31d01de24dc4a184e5105e57a218ec5a710e64bfc43440ef85c642c48548333218d027600e800f019e15a403485952ac2106c2898021083a005c18e97070b5e5b6404e80ef08aa26fa2d7c569003a003c067831d0b7a0e7431a8b9681df01a42b4841b003a003c067831d2e0e32e407185c5002e1654ab081ff0a26008420e96d9013a03bc22ac15d08aa153c38693d081df005c007809d098e01a420f841d003a03bc26286750d861aec40888cd11aa229446e877b119d11562e78021065a05740c7819d19c50c7665c85cf00d21654ab08021065a003c00e85bd002e379428693fd2db20f0c37b91508567198c7b68f2716863cda0efc2b3298606c618e88e10b5e20a45a6845503be06c4c4f92c68b5f077c2d785530361230e1e597768b5f077ca10837908aa4bec40187bd07de0f1c1e492231521115622a8829146d167e2b3809311850c760d886f5063a20a44e28455146e077c8cb92490ff2051c3e8861b24ae069405c80c7120e23cc6a08b60863b115441481df01f60c744c5859f146e1f9406881b10dea49240a381a5017216bc497498b863a115441492c1146d0c76414831d16c206c421196611ecd0c764148aa113161fe492b87d103be06c418e81a501724b1c479882908aa28dc4c587f9036206a42be857b0c36077c2a986f50a3610840d280fb135e4cbcb0793af07722da41e39354935f159c2b680370a96520c23b86d11ee5262ebd381de93071404b9e48f582ae501222ac1df0ab64bec22a87f891e7077c4148b752c72138c24d93eb273d20a641481b091d71ffc1e983ee91d35f8c78748e78c6660c2472c7ff07dd23861e0859e90533b6c0ef46f18aa64bec3fd923d25711aa62a989ca8c870f049a0431daef6077e0ef8b37063a077c4de81b10aaa1ccc2c4808d2e6606a218ec3e703be190c51b93110d520c745ba8b3d05ca284a354c1df0c8628dc9888b75167a5ff42b088f311ea2bc427c8b331541190e0ef856111e623d42c4808d11c22a8493189bd035606a42d48b4d133a4cec0ab8381078e27142d792d2898758e47b641df96e6077c37844558c3607640d841df9052270447488eb03be4bac9ec87e502ba2d7406880e903622d9425480670ad2063a0efc1df036211545a483c1130511560ef8829138223a44758161234248e4382839500ce024c043807b028e05340ce81b116ba49942aa8423286e1fa43e696e516ca039c1b795aa83bf1aa447281b1029a053c0a38829138223a4475856911ce05848d087052b3e019c04992c503be2d742bb85790aaa153c21a8423286e1fa43e6845508a6184430984c70c864ba45b880e709861b0409b48e7953a2d240d888e71307167c7748b7291cf20a44e09341311249545b946a991ca053441489c111d223ac0608af30d5246841f28c3091cb20a44e088e911d6069406080c70ad2535c47488eb105227040d286a90b3e4f6c06381b1012604a45ae842d08465a0485f482991ca28cc473882916922cf45b986ff25822a741e092bb24aa20ec3d489fd03be3a04c44482991ca28cc41488e692bf05841c6870506e5245e0b0838d0e0a468443680972bc52406bba92ae91cf167c4738a9d12022cf46a892af07e215d43da92570e761bd40d8490191ce2a742cf83cf1679239e4728a33167a35445b99223078e5fec5a48b390b3d23965b9816f0de123860aa97bb03611bc60d8987714650e3eb9c919d209906c60d8838f152e2daa0d8c8e114622cec1c78b6b0b12240454d91bb17022db44de815516de1ccc0d886f116c61d9c27c94090b4d23864808a9b071e2dac470858916de023447388e523762db459d9227201e2d1c2d392c5234124061c78b6b0b122dbc399808d11ce23944de81a9035600fc4ce83c71702131c48087e502ba053406895d9167657bc5b14901871e2dac470858923762db404681ab11ce23941f38b812676)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11567878f55066e3e6a223c7052de5107ebc5892682370de408d440b881602340e681d323e6338a20ec589011a4d6409681aa881725dc39982b1126a246c20542d985b20fdc0e881cd1119106e45387c484db07440e681d304d9102e98f889b2d56258a1f4c5cd0b7e032c33643d58dee405216cc1d1039a5924a2c81b0855b0ab47f981b085630f04b7580e3036217340e881cd0b7e0b647f9866b0e9e0ac216cc3ff0563038c0d881d1039a074c7fc91032126558c197827107f62a7a0f5d5b50361066e06581b081df1bfc205409d8f6e48f43d9928d01ee4bd49c892e281371ecc3dd80f7255660cc0dc4069801e0744a064021913263cc395401da96a474402086ba802f46c40d8400f803a005c007809d12da252c2ac8020803b005c0778966802f03bc04e841b0b9616f40078017129e25d421186690cb63e0200bc553001e027401093d712a1003e00b809b00d2003c20f801c8043008433a801705aa048e3bc94b08043005c04d954f024e528200ec565270a048c883401783d6026c07780690b2a106c00785cf0042007400b819b126e0ac444a9561065a572c499892d2aba4bfc753814706820ce49ed96d91fa90ac6077809d03d6066c49f89370ab652c43fc861b109d066e158809d07d20b641ea889f013a03bc4ba855b25f6200c3de819b05ae0fde1e181b087ab0b641f483d505ca0fdc2cd88030f7a066c1fb859b10061ef4b6588a287ef138c2d082e510061ff43de881b07ee066c44b43f7813601a42b284f50aa22bfc33a86110d610f561f482e501de0b6404d8069113a0e1cbb1896707aa052c4a78ecb1d82159427a871f15fd0f5644e841b2ec6259c211857285b3026c034800f0836572c2ca956107d207ac04e85cb0b8a379434597e7098e0f9416c83d512fa556c1728f3a87ab0f441ea82e529550f5645e977d12450b66077809d12ea25e4913892085630ac404e95888563026c16c80cb0562173c2de83d51eda0fdcb7683ad0dee0c721fbc1eb013a196c49f43d581360b6406581a5056a003c01085bd2cb20e740a842d9b10606c2136d4bd1da60ce484c41eb813a026c2e585bd01c619b40d88069001e107c20e801d03d62344a65830f07d209b40f1882907ee10146ee88f121460b1483041eb813a026c0f58db5024237920f5c09d0b9616f4071866d003a233a077c09d1b5a026a04ec06909ee0f5416c81eb01de026c1f48df301a25f9c223893711660f6c04e44478136003c2e585bd01c606c418a8b5b0ce247641e08ff287ab07ac0778069013613ec2e585bd12f2250c07181b1078219c426e95e085b303bc04d82d9113a190c49b42d983d603bc034809b07d25f9c27d859508360b64ab0864307ca244caae84dd22a60f5445942d9813607ac077806909f6172c2de889509ba038c0d8874f0ce20b46331917283d703bc04d83e92f0e19d4bf38959125a253c45a895507b61ccc3a3883f0c865d0c44b40ef81365e1c33a97e712b203bc4a788b512aa4a0c4a540ef87ce01a404d83e92fce25642ca841b01de07ac45188c12ac20f3c1f2955b1ee907ae1f380ef00d2026c1f483d103d61564bc386752fce165426e877b2892221437f9561115d07ae2c7806901360fa4bc386752fce13ec2ca841b004200742e28017113a22e4ab0873312420b640ff83e512ce05643a5850f0846155441f904b22a61fcc0f584472a76361a077c09b07d237cc06897870cea5f9c2ae80ef07a20b4445c8ce92e690b4604d83e907a25e1c33a92fb0fee4a34ba340ef81360fa46f980d12fce25e446083cf013b5cd407b84dd2e2d026e42f86e30f720b4422a80ef1096253c04e800f002e026cb2e893700da138443286d72daa0fa2432d54f1b261b041f482e31ac9217e48580ee8dc70b44077806909ee21ca168c7b90ab61b8c16892fa909f076449946e381de212c22a86e3125a1ee4036809d001e005c04d841b2aba34d2371c6e308aa03bc42587b900d2107c20e895510fa250c03684eb29b6200c3b8884f2cd60344b6d83e8909f21f4077884b12aa1ee4036809d001e005c04d841b2ab6363a425c069083627da3dcc09d00d203bc27b889d1146027422a889510961b8eb0b83e881df4244077809d08aa227c42586e311462254425889d09de16843fb928d09460fa2371c5613142229444888a301721dfc1f440ef90d2213c2c48561011a115484898a10b5206ac26380b907d203bc6da80d110ca1ee443e885f2e2a1b8a3dcc1170ece1db494687b92552128c494486590ca250c3bf891290d321e420d8069109e21a4b51895100da0234baf896c90d3158404e8069001e005c04c809b09e218e457f484f88aa213c434897509ca3e34434897508aa24fc2d08803070e4b3a434d5890cb621a404e976302963a6a434c967109e156cb9487fd1036200c3b884ef10d2115420d865b12660bec4d386af0c2219d4a5080d10232614446a484f90d221cc2d3855b08aa21948cb87fb247a4ae447a884f3142217a434c56511ba21a443c88730b360b4616887f891bb159422a88dd126e24cc470892c91bb159446e895112da25d4470d5f3102923762b282fb11aa2374958894e91bb159417d88d500da4e5246ac94b12ce01b48c980d11f3d2336399937491870f7ca5243f781c623341fb882888ab038c46197df0782038c00785cb0b7a) (ReplayFast.packedGroup 6 0xeb44cb89b50b6e143418581ff21f60ccc1a39056921715a4382866f30c2534a16ec90b25820b74485c90b158e243c9298ae0921f242c5638ae50822268407181b109ca198cba988312556541c56e490b92160f9c16e8ae4921b006c440490b92162ab41e8890d24721ccc0a3979915b9243648589231dd22b72485c3e705bb006c48587e502ba165c3a98569011a2a5c452814f029a02ac46d802329324f349098711063e0b7465b95749217006c4488a970ea5242626795a10a564f7247bc0530fc923d662f8cb704e2324a479c2bd2a09000e8f2800291e3569c6d882811dbe44dc28c914a803b496c00e48e5833e161a470cf6d1e0209fc79b459f8e0a22741b9400f801e167a169c00f05a5237600796c08607003c1814801801e2002315c00f0c551a1e007868691b7003ca5748d5801e3fa239ac00f0e6923460078994919f003c90d48cb801e636a460c00f2b2922fe00796ee917b003cc7148bb801e5f2245cc00f2e3522d6007922a80fb003c03e48b3801e60d2073c00f01cd22c60079360915f003cc1c48ad801e2f1a310c00f0c4122a60079316914f003cb3d48a3801e267244fc00f2789032600780c8913b003c9104897801e4e02072c00f01c9189e0078626912b003c99d4891801e4f6241bc00f106d223e00792c4910b003c5794881801e499223fc00f08fd21b600791b48ba7003c2e94023801e008a428d7b12e4a09e4428428b8fa2186c1454535aa8a4782208c39b001e0f0420881a528ca15f4a16983888230f0407181b108220c3c18a986b0cde14d40d5857d0f420ffc1db886d287d14d600780e30036104418a866f061e61ac0a683c10182067c98b90332dea14d40cb850e8823003c1e0841100360534b5a80e303621d3c2b498390cde5bd4a6986bb30d601a4a2e487384ea21cc83c85bc90fb038c7ed421f947221f410f82211aed21f696e8fea90f33fc48a290c290e709d480c4869a30e3b72432c08d0ea5217e4a4837b070a0e24524450f81c6540c0d843c38786143a427d70f179a2f542698be08ed71dac427833b30a5213e7b083411dfd0bf642782fd1f51213e7488e93065e3a2a3b5c76b1d39212e2f6976c905320a46478cd9066e331a414c8291916328a414c32f067a33423e2c5690e550ac6a748eb505621f123ffd0a51d7a146484d47558eaa3d1a3f9c00f17490ac619f833905611f1683b86808f774dbcb7047b988060e7a3dbcea104e6369a253c3c701c6129c0d847a19ff263d48a647799f4a1b8c13a827b21b91d2e19c8f608d631ac43718331145e3aca371ceb71bf51ac6835827504f60cc4708466d889a1e32321c6431f4919ae7d285d10662171a2e2c5c50cd643d419c91268cd7171419f83312219190e2e8833321d6394413990a08ba342b4711827320f5173e15e878c8b970cc471145c7a0d63ae22e2cef11da20ccc76c45bd8cba248a2cdc3a72671154619f90988a1f4ce40d84447888e3a8220fc41f1f75111e755827b1b4d107e808827b1bcd102e64c8c9b0b0d0fd60ce88b687ab3a9485a819d151a3f4477a8e31066e3762178cfd720120ccc7f142b1a97e429a03cc0790562133c03c990285632ffc27287a084db610490f424fa02e0a046f54179a0da380a0b8c9c328c63f3200fc6631f0d006e158801b02e222c4205801f112605e40a5893082f3156c97d87f70ff64a3491e8179280624420bcc1cf03a61c140b4894106e25bcc1bb83c7169605e20b8c00f00360ac400f8893081617442e681cd039e09b40a394912bae3ef43fc87fb06ee0df41c4806724ae1f2c91e8911119660a41278255078e184431a8639196624ec495973f02e206c4182886084db09b40aa955f126109b62ad81cd03a60ddc1be8ea512221bbcc1483c71966409a00fc2b1003609b400f85692f1e102c17888b12b022502178d22324760f1c0a3894115ce24c200fc01b05620e744658377003e22c4bc788fb21762502136c6f51261007e158801b2f1e488c49883c70dea499c4a0401b80360bc41ea401b87aa102c00f800d0036005420f850f078e154493a826d07ea22b4911888e87eb5e2c4408169088d09b6399855b070e4bec81387f910061bbc92b87bd2ea60fd432c82d504da0fda2a8c8bf244622842ad92fb0ff2186c0ec896e8a1f102c0e681d30aa21494287855312dd143e399926b0a1e49da2a8c1cd039e074c97d980310060b543de83ef06ee0e14752930f0dde1c54935825111b5107e20581cd03a6166c2a8841e8b3707440e983c707a625bc827924c8aa31ffc93683ef0a1f1bbc1bb8ea4883f15441c38379083e2282178c3c303620bc42e885bf033a1bdc0e881cd26722234366850e8b1f3cc478782771ba10f56205858f2dd60f1c0e881cd07a9163ea168731249a25ba2b9c2711d5d0f5643a97532712196416a82ac85e30ac420585990ae60f543a982f1079e0f4c48642f185e25af40d842f18f060bc4293980287ab15cc48483cf08160ac42cc875312f60f5447245738562102c2cc85cd03a2073c2e38573117624244bd87530d160f541e898250786498c0d8909f124515ce158840b0ae622a4486927524c623da2b9c5990b9a07440e785c70b7e1d4c3459825078606c4335865d2146418416491808aa3007c006801b002a4a6c4b843d58ba207342df81d306ee0f52287c1cd03a6)) (q (ReplayFast.packedGroup 6 0xe541b783950e0a15a491c91a1033a22341f5c03b2ad6143a0d7c08d0ea60fdc0b08f4706325b5cc3e409d88da027404683f7178a5a1c399846d035e0234a0883f105ae2dfa0d7c08d0dea2ef204ec46d2dee11b41fb809d106a2f0204ec46d1db64e2416b8b7c805300a40d7932d079e0e1c475809d173d06be04e83f7005229dc1e9938905ae290204ec02907ee154cb988edb0de2291a014c9a1035e0234b3c802914e6290c80786f50e6626349129243104e20c44198525251a1fac3de97390a360fac5368a2926da5c22014c08d070e23141f785750f6a027492b814b12ca258401449a1811a29ecc728c0691b30f4c46c499da3c217bc261446d87ee0de40ac96a888bb17cc23697a108b918962db8624932b066c186813a931f1404b67498b8bae17f410a861692fb639c52e497ba19a4094162907092f346bc7bc984c8d4341cc875827b1c391a7683285d104f63842235c69d08d61a9435049778c6a1b724bac5db089a28d24b9d2452f0520d63318409a32e1bd4b5040cf819e29f204dc3cf01a6026c86940cf8812297cbb980cf0812297c41a8a191db625ca41ac40914be498c4918ee914e9129628b97d7096e2302204c40915ea286449183c1148a0f6c07193b70cc60f74897440992ea038c331840924aa2862204c409106a12944dc48358dfe1024399883492eb1024a5987330dfe20d652283d7106a154c53a497392e6032a067c0cf07b20b7453a4973a01e2912067ca75019e5fec56e423b87821032067c56912e6033c11d49738b322f743a997492ae125c6055888084df09bcaab401d84de00724b7c26f2afd25b613791f6836309bcb904115822a06c2136c26f04d90e5e13783968f5b09bc3d64303860606c2400c8010361235646a81b081c7038c0d8436384de0d8a4b3c26f265d258e1378c3092bf09bc5af495984de5ed24aac26f24b525461378ae8929f09bc90e494b84de2d0235bc26f0d6d22ee45d81b0917322e40d8417f84de05fa4a4d61b0361250e137975c928309bca6e493f84de41f249dc26f255924de1378d4e926709bcc0a493184de5bf2497c26f23ad24b61379792925309bc90f40df84de037a493c26f277924961379800924309bc8f3463184de18c248ec26f300d246e1378b4e922f09bca28491384de4dca487c26f2861242ea7681b091fb563c0d848e3ad4e06c2447c26f239121ce1378ecc90df09bcb0747ddaba206c2064c0c903611cee1378ffe8ce709bc471467184de550a337c26f0fb9199e13786728ccb09bca5a465384de514a315c26f2311148e137920e8a4309bc8e741e784de079a28fc26f0ca5144e137918a85370a6c0d841db83b606c2287c26f23b10a5e14b81b085470a8c0d8428f851e06c214cc29903610a7614e81b085430a840d84295852a06c2066c0cd03610a4614881b0851b0a340d84287850e06c2144c289036109ae13581b0818b03140d841e184de07820f1c26f03c50c5e1378316863309bc18c431b84de0c6a281c66503610c3618681b0860f0c1c0d844c384de19c215ac2b503610abe15781b083bb07740d843e98cce06c2155c2ab0361065e1378196860b0c140d840c3818606c2134c2690361032e20483d90ac2143c289937126b2131c27c80cb12762f945e78bd7091610dc39988fd158d032e287856126b213e42639371019629f45348a6f0e6628b41f440cb8a1e162404685030356032cc7f84c28a07143c28f83e98ac24d642c4808d0e6606ac27c84c70172032c09681b107d2225456b959928c2120c281451f8b1202341c383d30e664a1496a451385ba0f62287c2dd140e143c491927513d1143e4f4898f070e498c4d083d30a1e02740a585a68a1f27a4931979713410b7616e8cb887d302340e681d107d23fca245c8951149102692983d98812248c1ec80e315ea2b8460583dd174219bcc44966288130f640718ba13112302c477975287b31d4c7b983d907ed00a6014873a87b32e845f083d915c2122c2048bff01ba0f3c13796850a1e248c2898a79070e5252289d1a1180a019c04984a917e5143e9148be087b3498c1ec448b84de62243378be12d0a5a52204c26f12e6301437a95dd10621fac48381d917e629e42b380932b964c8427a80c702763d6431543d997c22e8449183c917c209bcb42892306f2248c6058cf117c10b76067801b05ba02342c497fd098e10245f28bdd0dea143c49183d9277e495441c883d0352186c3ef81470a42147cc348523179e4dc427889e917ae122cb19450f97ca1ccc5ee97fd0b1202348d09239028e223c4f486f5098e1e8c39d89250a46209c5e787d909e258d45eb44098b1202342c985690812248c38291a1247231b4c0688812b6a06c4337988288130de40ac92750a263022067c39b0822038c06793e3031a0f04a3281a50afa00dc337960f0776143c675989b0f890fe6905832d0b76170c380863b0f89033e0a7839b01c615a406783f9078206ac939840923b25db494344098b6e16ec8c381612f22257a1fcc01b073610440718569033a245c204831b132e220405693b4819f0e6c3a8841101c606c41fc83ff1216067c0a7886f0736104407181b10ad219bcaab80cf2c1e143c057801d16be51444da854d0a7e1514286830b2946608489f88732155242e0a785691216248c337954929a61aec00e94512312) (q (ReplayFast.packedGroup 6 0x1b5caef826f2cad29f63a78751080a142c03c8f6894f3371c0714a71910215a44cb4a31afee2202423c84701c628c49db484781c6104420297108a7314e42a4899711fe131228fc91b0e92147c4234a318822101407186cd2e211046202841106221b3451880e3309e29c2518c0e306222552315d11304f6389a208c3ff0c561044202962a8c5718ac115823f07fe101c0228a3106d657d40a093ef02a128c620883ff080a038c51883b494eb57d49984a719b4a038a315c40501c629a4c26441187fe10143158411061e551c53a462ba2520ffc203840501c60c6cb5d823f034a29c453c814d0c564814c774a79ad7629d60d2976131dd29c61b595f527de5d820f1ca6903c529be02a809894d3011402081a480cb150429e851700c9297e239870f319929363318f8a948b228c54b4a3f8be2130a51cc64b141d28de00c800b313921cea208873034928cec2681e100164812256c4ad2ac528c631585bb230d28be0bf80092f39230e36a86c70151132e265931c895b55eca208fc687bf51e41f080e3095a0f7c461874912c521be1108ca68fe3156c93794908cab02b4c64410d855a338408641978caa5274156410d983202b4c6481970b7204343188c868d0b06a40d5803f10dd198632d863f0cc21fc43424a2d90ea03621f5ca0707d5167ec14859e8f4f00643d34051841e014250ec0411fcd22ee1ca88ba931f5f341554975805a25d21a4c313131d084e109834889931324a4d426d84da0fda49fca07127d01de0e78076854f010415342af9baa0aba489c91307ed285649483f6941f632407142aba8b20aaa375c3590dd5248603d81a90356053445441d383a61ba42e9411d912205740df8687037a063c08e83a1034907be0c381ee91e7083cb7f48bb846e602a1c7d6eb11750ad606e8683071d02a6a6982b4803f198ca648de3003e02a473247918afa0eea39ec3e527691b9600d87e5289e22fa358d85513911a7607d976a809318dc11f804908f119ae35d887328b1193e3278a3f1419019603280228ba3324c086ccdf04fe32da080c05300d103fe07f81011b3e043472f4101820e04022e5c91b0cce5eda2e3c0cd03b60ad2133cd811ac209fc6a341739e6e62046e240778156017401140058ca6245c01d85c72ee201dc0b9800504da348a0b9c1b11d8d001632985c731365dc42e4800506ee245c004894102e6244c34e417380ee5dc42e4989b0b8e00141bb8921040246bc4a086530d2a18d40d885cb0cd63b9c77781090a46099c72b4077aee21724c4d85c7000a245c0048941066201dc48998c90ba101de3298921235e171cc4d9771000a0cc435886e502e608044a086950c6a06c42e5910b2212042403b46e5836242b2358c5c7122e00ecc4d826d1add1a76c64866a8b97172c6d945c78b8e177e48b8009141d0df61be83871a0661dc5d545c78cb200144a086530bea626c3584005922e00242fa97c131925dc43748a150e3200122dac8070f261fd43c8875f0bfa013c2ed844d0c2e593c039425ba04a438405e866c83970a0461d8c2f187e23cc622413d981a303c2c3400584da250439e85df0d3a096c13691af1282177c83684150396248450a8245045a080448b803b004a194c2e390711ad24094870813d014e113402785fd0bb61b9400280bb064e201c12f85b48e7b2874140873c943b383c13a8e52943337447cb82811e8d285648b8009128209b47d28a0f8bea5f04c644a09986a425466b4a039a1231342498cf682f309d412781791c02381c4798d0e8dcb24841008917007646bc4a085df1ad2435481290e1009e4c4c22680ba8bbf245c01d8d110ca636ac0128009124246bc70b84151c36177cbb885c90dca1ba470881cb066204f47098245045a38646f68a03009e17f4c648df90c8209749a44a0784866122501cd8b235e3444a828e1693ff1c143e249f3925a04da4eec9dd1df927be4f7833d065e334a4f7cca5066632324ebc9dd13ae3c344eec33d065e3d4a4ebc3331df9275666d8337192127461d591de939f482ca199836939b3174635832f18d10b1e16382cf1e59272e6ad8f6280ef113403b49c7873a1f124e2c7272a961c924e1c5a7084627824c9c201113220440c3839e81eb264c07a925c9357085c6b340bf821202fa4c9c9ab132527062bb854e8b5f16bc4e08ebf066e3b224e0c335297126fe38c8688937b0d543f746898d12445474e49ab805226aa4dcc5331dae1c92073c50501ce04c24d7c5692475213e7e4884f04423f0230ecf610c3a3d224d3c14f1102603445949a18072559ca664965999a0cbc66a44db86b60e7a20dc41b1fba136c887484f844e3f22277d12b1e1d13a68798fe3066e448226dc3411da903fe79e8dc901fe398a26bc08d151600a458d44d389a62f5426d89e689a713bc26b89e289a30234427802909a60f6456884d115ad134e04684e912ca134c56744e989d2135c5654965811a2b540148bd492c302344cf802913cd231631885b9052520d6014969a8de30b14a82429d8cc60a7228dc27904f637821f3d085224609ec71641af867e621204ec6c510c900a604e802907ce06ba236c19d0ed50f9e16a846c835f0fdc014809d02c20f9c3828395035e0dbc28d86f110690dc6bab8370906b48e48d0819d2f2a4ce2378c6cd0d924ba228dc09d005211b61fb870502c2) (ReplayFast.packedGroup 6 0x17f40e481f1100e0d1412f81e721ea0c96192832726910f7e8898121223e176c37783df12620784c268ed90b8a16dc00385d914661f041a291e503e207ec81a43df889a080411590350bfa18641eec44d101a1d7c05e98d487af3aa4b3841e3847a078a1ccc24d0b450e364a38d8b0e590c463ef84ae861f291445242338dea48920d6d5c12cce468a0abc99102ae2624c5c898d26ee033c8e089850cf20f44c55415782ae494c4c64157932226140ab897f07b606b41878233104e0f7494692bb130d0c3e0d68991130a055c4bf83db04660f744c3899102ae25fc95d883b0f521bfc071873301b62614b9f89fd019e3a044c0423381b644c20d6c9910e6626140ab897f01c61d3c067867905b62bbc41e881b296649e20ccce6f0355055e4c880db07bd04f6029802281b762e41fb808d0782279c4b0926313b60f349d288410f7a51c4bc640718b4e04f44318071035a154c1cd887b01b6144420b93cb0466217209ec1ad10f6036c0148071082a169c2a980a527fe2172052c705072a05842b48553232e1fe430d97831bae1472038c87b109221540ab886b01b606b42ad858b0a22105c1ed97452e8632cc41f87470cea01c409e819880e321dc0d6855b0b6610542d884170832034495e886709ba52443fc87fb0fa21f2c24b849508a2114c038861510161d8c33180a482af036c18881ad01b6156c2c58511082e10640ab87d9027a12ba0abc1ad0fee524209ec15501ee29fc3a0973481b706b42888417109a04f4435815710c621ec18788490ab652449d087f710ba1f6494691d501a2036c42a430f90f604f4435884d082e106491187e52ff60f1c068885d0dfe1f84341885482af21340d683e110ba04f4435858b0a22105c96092a710f621240a986ff0ab629fca0c413d909a210c09e886310aa21ec0ab884924961f940a7814d11b5055e0d683e110ba144420b855b02ae162c37f83d70a624efa09ec87b109a04f41e88854827b06b409e884910f60db429797bb0b4d04f6421813d02d24e9c91c87db110106b620a8871035a218c2c4830f10ee22945c080b910f6131c32d849b0f9e4a3425188548623037442a430fa6ee21c20d6d25310e104f642e813d10c621ec77485a6827b217496098d3109101962a08533027a06b40ca806507825efa151c5172c7506b643e8065827a019414c853f0a66257a032c8a500ca10c40d682970ea601942188486852f0a5c36b8486852f2bac61e8c47091a3102118c241063106b614d813d0a7e14cc76b89250e5504f609e8299047a15e48f58931035104f611e8065086208ec8e3829725ee5e54498892f035a0a8c2c185810a2a145c29e853f0a8215e42998c3d046204f462183a707420cb41aa8c5f18721bc461641ad80ca10c428a851719e606b460f8c1b19f60cb41aa844d195e085459042a3a38e08f414b984d00123c7c2dc827b3192317a11dc6650535019678c8064824346bc14b40c3818a008a032c06501860484188803b0476245cb088a0714120c3c1518c25067e3122188c5330a7a11ec11d8639125d0c3e5048c59067e3412151c6590502282462b833f198908ee2bc80650242242a118cc2518920ce461941ad98b2341419c8cce8243160c2c085170a7a15e4299804502a2048423d919918ed048628b804502a214fc4a38097030e63cc3e240c380ca15e406197950355030e06180450a7a14cc23d82412fa1030e032853d0a66030c23d89250536309c63d849318e5030e03285792f2a06b2032c53d0a66030c0328d5f053260fc23d40c38082145c29e85410a6605440618097303e091423d40c38a2e01040a8819d039a14f42bc8533309e5f440f5808311010196a208041039a160c2c085150a7a14cc11d847b08ee5f4431b85eb0c4e08c4318828f0cae0a8c09080c300c90a8e1518a9728dd0a8e0628064847714f4299894708ea04ac11d82a30af206a211dd6bb18c1078e120872c8363078c32580e306220f041c6823b0362130c2f6830e8477103c137823b071b078c071817f003200241e0840f07320fec0d298ef0362461c1c68150881f0f04071839902e60c460f1864b147e038a0f1c0e303c60e641e0866b07320f040d241e38782038c20785f103c60c449db440f873229e2206c5cd0985101e1a6814111f110166e78db9066e3702201c9d70c39100684698f721810ee6aa8847887330ee41cc840130110e661cc8c1906290e661cc819d288252ec071439998320e621ffc3552a690e66071839928825f140d18ed70a6a28521ccc3b90732510420184ee87330ee407183991aaa5f121dccc1907710c3e187834c87730c5460c944107820ee212bc07704ad0ee6253840c863708a46a1431584de0f0415980e2861f5ffc47c426f81c61014208831b04de0c5407193b708221014071971104de494c187831508220ffc203840501c604a4096811f230a16e42e083b90c761c7438a80ad018e243c0e895a5240205041a643b981c6246c20780c7086611e45928f688637371c202841104de0c5407198ff2a0509be1378a7d0ea2211c20883ff080e101407196eb294a0ed41dc94650dda161439b88a3063610fc36b95df0dae358c4b69502887f12fc260843f0d821a2a18dc0ab1cde5b3418d86c10dae5eda18dc31b112e0952137c40507be038c42380ad14fa246cc6187510b96)))) (q (q (ReplayFast.packedGroup 6 0x27604e83f68563023428684e90616277419782f0813b1c54158984b033a027438f8ea4856302741ea84bf124a00144a182bd0562146c14085c50d8a53421eac3d50d8a4eda1eac3c1011a158c38f809d0e2a0f5204ec3c1013909de20f84a304ee0a0c8504447867a111a29cc05f0c0a12dc2214447867e111a04ec08d0ac6027438a808d074e0fdc3a9871f0c5218d40f085388b03530472082751c01158e36987528a730abc0ce85388aa31bac9f345398a723eb205fc027017d14c62e282bd0502146e2988914894f00147d284a70a3514e62a894bc857b0af4340453593de275466444e9811a143418584e88a670e9c6df45318a620cfc19890ae8a633b241998ebe8a371a8419f906b1d6514467d2864321ba09d4a9e86e2857b0af471283311c610af619f83391c4100be26985c504020914116851b005e14446cb917b20be459c15e915a8a373bbc7738ee31a463ac422681090b9d144601783392212442c81691051ade0af615e85b489a743ac76383392159129e8d78005094a129c83582752a52391472883a100660cfc7208fa50572281c68c84af1bea08342da8e4b097f091449744af86aa08b451944a7800a12948d78e0920e636a419c833f1bf63e941d08a07094e24bc519835502f1129e122822d02f112961398de282e305c42d794b7066e0ce43db44a18ea62142090d00709420a0c09044a39c1a09e472844a19bbe391c13c8e04892f052c0ab441d8a1a107224ac13124ba036c01481c6883b0c2c7c443f998be2cfc138827318550bdec3b8bda85bb1bd4ab942d383421a22133c3e528660eda0ccc569073a2e7208ad02b066e411a086c1cd03a20ab2010c2670b1246ec65c97fd011a006c16e82f7083a2484169810d00260204041805723860084382870f0f2e12841fc8899003a04540d540218b1246ec00d82dd083a0b4c046892102fa04340408dd319725ff48e180570106016417b819904ce158c2c980550b02313ca9884c5092a358c30080210941043600d88a5021a220454b441d8036099c65c85630b26126c0c691bd134e043445242d38b12023400d892105ee099c65c97fd152e229408682d323865bb424a83e4821b006c17b80c5092a04320ccc589011a066217bc2670ac62a5c45293cd0fca23dc4b842678b1246ec65c97fd0ac602341ce83950e3e1c6400d82dd092e099c17b84a3083a1bd4252848b0fca470ca9997d9218512961f284a52efe5a6a252c08d0b2633748968d791fee085481e44a3873a0e5465c87190b1246ec16e826705ee107437a8b0f1602489c596441d8ac60234863841d063d0bde17b82e515f22c1c7748b0084cf16248dd82dd072a0e7413384a1963e2c645848733155e23bc57d4267892e16241ca826702fa04343ee44978b1202340c381a884cf32e4bfe839d01f6470c38f8589237602342c88a69003a47b40f58d630356006c0468a690ac620dc44f858923760b7465c87110e3e5ff42c98267288233f42a74267802611049008508821b16248dd82dd197202349db8497093612841ce871f06324ec400e887904ce0434113939b1b85128600d8563011a164c9e6818d237a269c45280ad0e79126e38893d0892f16248dd93b700365ff42b1808d124261f424b8a69140e007428783eb136a02046b1854d27c6142444087db0e7a59b429c44978b12023434282ac892b16248dd97fd0ac602348d08705114a39bc24a80c5015a4edc1f5896f055912562c4808d003646844909239029a0e54382816108a646ecbfe85630b26220416989a70e6a28c402c85810a1213146b186012eda4cc20bec5a702fa279c8cb87f90c361fdc4f587330dea5e0c21089c30d5227a44fb89e32d4a2722243c0b92e5505f60be84f713d2162406d865b0b4e12544e9959b090e27841458838892b05f427b89e9092e12520bec9e326ee05f224ac5892b3612544f0417d82fa128c24d899a82fb27ac4f48677093a1ccc4f384d30b4205f4a6c87f701a212843ec928d0e86527c4e983c7093649f44cd44a393d227ac39988a50172125c9f989d2893727ac39982b51391125e4f481690b2e1c144f58861152e15844528589139206f42d4803f0cf202acc1784a518fe008c02f88ce856b0f6c15a44959336196c4f580db0b4e0a2c41c981c890f1ac44f54453829e48e2228c08d178a2ef4c3b8a5088333f4c20c84dd136110fe0208966884f075c1624419935a2c8a20bc6d70d9a637a20ac4cf179110462b489313092063a207c40720010fee90583d687cf113cc5243e19fde1b5c7fc43df9be238ecc658e38864f3ed428d900a864b0a7478542c5a01a3e9c10a8d4c84bf1c94c6c872684bb139458d40758cc601d20f8d5291b65036e06d89ea83cf2b241198ac2838f036c4d141219f6609ec6ef40bb923e0f9c7d280bb02422884bca8e2704f641fa090c0bb02423e9448f81c7092637bc11581e1317e61320e3c0bb024200b420a85d7038e17f40279505029207c40f38dfd0c820b1412e8e271c520e841928e2083cf02ec2498120839309bc48e41219f4a247c0e4827b2106048483f41c99f4a247c7158dfd024218aa0a4c7930fea113432f898a81773e9448f90871c5e072405391132f2a0484510911f089a009c20a85db07be449c97b8653040208ac76c9035009e079c3c780bb0f86052421341e7809e) (ReplayFast.packedGroup 6 0x78400385b70baa07ec33191af03e2096c7278e451c1237d472583e71a31096e8d78de304b6123c6c6425b891e45948288b6722c507c669b905522d625d48af40658166219436686c10dae01243dc871900ca1c4418b81e7267261141d386890342071c1ba893702664314a128c9f18f9071e2a085472849019618b80fb003602e40ce811f114e0514454804b05e20e9c00f404990ca1b5c36681e701b202cc189804900ca092438c81f1038e067414e83251d360d047ca41c7a6720eac1d3891b1e9a0b4c63a81c7070507c605988650d9a01241c9806580ca4ce41d382fd0806211403ad44f319101960ce829d064a3d7c19d8e9a8093219418986d70d821b340f380b3013a46bc032983f045608f402481f1034206743298c1d284a01d20f8c6631f263ddca348f1d2c5a0b3451e41e78742079c0ce81f104b60a74a7287190669096ec278941047a0a742e241f183ce1b34c7f829e83cf39c4046875326fe60fc0f383a3074202cc04e807506264bdc49882bd09b601d407d86631bc6532420f82c91e39079e0468ee0805f00bc0f841c7880a042c6978d27066e34f2019cdbf060200cc19c41718c8223ca06cd263016605c406c81c7176248fc5ef41c7816605c406c808d05ee61dc5d5855b291503665308a4907ee023452e80d91a0e21d20b8c1710166071c0f38a5514ee0234b498a7a83cf079c0468bc5247e301a0f3d491265a1fe430d81d917820f245cf41c7838e1cccb5581e727664cb20f3d27508a1071e04681b324ea29420d9c733038e209c94692890365071e1199275149d05c604680b324c605c41c3837924b229540d9cedb149d05c60468d3b0e660df452e924d14b5036e0be838702ad02ce06d808d0ea600a40f380b302e206cc0a3808d0dea096c2a996b1038d096e37a808d159e1554b588ae2849f5a7c55541b38052023491c81b3038f2b8c9eb8ad2836700a477481b3156505c601481e7016602740b8824f1056071a127c3f70052023412787d315c5093e014808d1db63ba41198ab910663ff43de977909ad05c60a7802903ce02cc04e808d07ee096c0e38171049e1964b088b2b05d61024545425b87ee053c0ce81a101665e04280947b04b625e429e8370849f0fdc0ce809d02e226d449888b682e31b5c18b839d1d7502ce00d859724461f944328171034206740a6814f11b6093c1fb9611125a1b341fc83a50b0e02cca4e4171803615a408e87e502ba488c0b889ae849f488c04e824f033a0fdc1d083a3055e194c498839d0a21093e0ce81a1003615a408e87e502ba488c2cb809d07ee0e841d183a5062e0e749098a71017660fc0598fab0b0e0cbc62f8ca104f630aa0f3c08d0ea615a400d809d03ce093c2cb922302ba1f941fb83a107460e941bd89af279a06840ce8053110202cc2c3853f0a2a1cac1f5975508ba0a5c1fc437b8b4e0bbc1ce871908220c5c799437187ee00a4366969b07ca325ca128ddc849f079c01481c7011a2b7cbcf8ada83cf15a4014801b013a047456f873307ee096c55b83cd251249a442086ef0f7a126cb458a8881b721940f383f70036036c2b4811d013a096c1b886f5049e57721b8c01b023a2f7c5618bab0cc6495212dc56902c20e54382959f06e25bd4660424f90621fac413928d0dea5e14bc18147247220aca9b824f25763a9c5e8424f9d4e2e9a0f3c01b01b615a408e808d158a2f6c5f18233104e4a3495d824f1759036e06d808d17c6079c562824f175a4aec41c925704662f6a127c08d17c61ccc91c814717b61e8c1198525104e4a34b3b935e83cf036c0469223078e2f6c37a8be3244a209c94693bf24c62eb206dc09d06f6079c91183c701b6096c9319223078e093c7538bd124ce2e9a127c82f049d096e41786ef0dea0524127cbdf17562f2c39986ff1575079e1bd825b01b620bc0f3824f0dea2eac9ff8bde83cf2afc0f384eb2356536a1bdc569013a0234252837b133612bc3a9437b86f6036c27297fb17562ec4be5823286f712942b4809d011a05f43a984af02ba54242729223078e1f940ae801b09a60dec3fb87f9251a186c9df8bdf0dea5e1439f81470cb20fdc1d083a3031e15b4c268317115a0aba1bdd5070b3a2f7c58c8527277e0dec41d87a9104a2e22269c82710624a3495593bf2a0e2f7a257cac303ce1bd441892ab0fd6541cbc184d908424c8c56044a5894a05f4257978917bd12be37a824e894b096c252866307ed12962048baa84b702740a486ef049f036c27297a70ff2524c1fb4171831e0e7438c801b07ee0e841d18a07062e22b40b841799ae653c46a24149872a27fa019c345235e281c1a984af006605e412d827b20da093c8378d59042a052212dcded1416386470b8d110293013c0a4931282f30a040bc4033a35e096c2528d0d0b0238247258e451a3237d415c80330b690ce6180833909a61294a94433986020ce413d82750ac50ce683983390dc51446288864284b7386c86a8d6912f6096a2b1ce111c3a0ce46d542bd857a3ad413d85c4888f111c13b45118ef202ec288833305021a8228dc89f031d13a66348c550672320a251cf490e963a4a24dc0910936271a19ac4a309d2443419a8ef089d30d0419b8ed08947404475583391fb106be0d78f94883f198c99c8fb91f16373478e91af1e4a1e321eac8db117d0bc6344819d0809)) (q (ReplayFast.packedGroup 6 0x2d606380c10256146a043c0d9003e039c0438569003602d434380d901c61c6c1ca839b003e0fdc0c795b302be22a4ad6826d108a4b6c1f283bd319202c400481310f5a4f8409940878036038c03d8087016a56cc00f839501260364c7985690d0e0e6c1fb88a9085a211450a8133800a0f9409981d715023b92099c005200637a42499012816b036407188450342067400d8569023a061c00f96e90e360e541cd800507ee0f940b58319016a150c2bf9781077a5c1429181330d9e280a05ac0e307360e5406c83e507ee06840ce801f2dd21c6c2b4800507fa068ca1283bd0dce02d20d1c1872dd2001421383e5000a2a04676416b87ca0014ab4813113262a046778ced072e390a073c5f503c20fda071c0e7000a4f44a7c80e3003e24bc1fb40e781b2007cc7980e3800a272a06cc0d901c6007c002839b0e4e24bcbd987012ae221a407180050e4e24bc80a40d9800a55c400f83f701ce24c406c8a07097e4f9c4e240e787ee0014ab8856901ce06740a6816b230e0e9c7948199129e1b244554199800a21420b5c00508a9039e00284ee81b30014bd989570e4d023629c854e803f15a4002839d003e023439392cd0326091c76e408d803e0e74046818c816b5d54428408d800a0fdc49f801f073a15a41c889cf261d007e1ce8005033a05340a780e7016a4f449b38a95000a023400f841c816b039c00d839d14e205340d0819d000a15a40468091012e03649b38ecf0e520e3431797a12eda211437b89130dce0abc28680b50616161c4b2840a81b31c04382832d0e02025c048800503320e740b5977101b105ae0b586350e160ac20b5c7052bb5039e1ce81a1033a00142b4816b2f2a09341cc853f0a8a039cbf881a30b0e0eac1e141a382d6025c002839d049a067400d8a710ad20e6407397f10b725e540488997011a02d4b36850731c21b641e084a107ed05ae1ce814d000a15a48d0921327a2179c9669367152a078c90593cd132e068400d808d0dee1b9c63b83c12cda13442828bae81cf00145cb40d9873a0014bd98727048e4f4205dca3d25fe290204ece372aca430a019c09d062a02b413780e3000a28e447080410066283a059cdc530863cda04ec00501c609bc0d880759eda3cdc1408dc4806716e4287402983520504a1440058782001200fc01b011a039c09d4005803e00a403a803307ee001405983a70cc60274a2081af20cd02767d8809d00765842059c4a301663a741988f5281670ccc19f8e90813b02cc7d84033805200cc121801f013a0fdc51780b3a76e0c24630409d805200cc121822d00ea080400f809d07ee00148d798850cc629347dc8f1d1f2a3e042fe971c805f198c01740758052007c1528075074e071a03ac0750052194c1fb4075805202cc15182a50066007c05d822d02d601d40d180d90519072eb1b9330834700a400f82a5038d02ee01480b305460a94019801f013a068c12180bb038f214c1fb40bb854a0a3448d83a3235e06744e88c65017631f20d1c02901660a8c152801f02d601d41fb80d9833a3ec414081a1075630a444740bb8396304203acf511f2a0ccc7af40498b2a5b7a014c3f7003e01d405d89bf003e01d405d804918b631740e380d907420e9c2998f03111a3be40d182b904da26747828028809301d44df81c704e201d41d387190091071e03a801f1df63a3c19d83411e6a1c647a24075803e067444683f50c9602cc03a403380660fda0b5d8111e8900ce019801f02d6071c0f389550cca24c425341e7911a0e9c29a825a838f007c019816b000a071c1d3891b116e0bf44e68ed713a1071e002888c82d70674c2780bb8ed60bf413685328067007c059801b013a1c643dc87110e420fdc01980bb03d205ac6df9545111a02e40d182f106ae0ca41d4966923c2153c8c6858718c2122422088a882d70e9c1d1891b02d61a241ba854713a102ee04e801f01661c643dc83f7006602ec78981c71ded00cec2789550cca24c401941c784fe09f41388f1d1b76306478840bb87ee02cc38c84db137a05ac05d8c8309d231a4498833718b905ae2c18c8118ce0ef419b895518b500a65548029171104862bb85791fed02ee3908ff680cb3c2474c83411f1d012e7ad8f0706763a5a024cf2f06823a3200fc3f7016602740f388650d9a012403281f10242007c0d0819d00963bfc7af8277050630d2025c19d034202cc42f8709038e4ce200fc121013a02cc0f388650d9a012403281f10e2e1c2400f85770af2068c025885f236605ac660859b06d5012e77f8f5f01760a0c1d396731b5d007e090809d016603640f388650d9a012403287170e1221140f883170036007c77f96e31ebe09e4141804b052630d413b404b8176317c65890810182031c540889d2365007e09080b303ce219436686c10dae012403287170e120c5c07d885f0656071c37b85b7052e0dcc66091e90096007a14bc0b30092217c18b801b114e069a0e3c1c706dd09de77f8f5f01760a0c61b94248243027405981e710ca1b34024806503e21b5c60e825b08da048212dc3ab074e246c752882923bd048606c80b3013a048405d82771bba275c42f8447067a1c143d283270f76237c22784490eb235220f8d84f12aa4bdcc2681e10176001c2db885f03f629d2032c049062e03ec43286d70d821b3434a809d00ca613c4aa983f309a) (q (ReplayFast.packedGroup 6 0x161e002942e8b0b0014bd74583800a1e522c0c0050bfd15fe002964a871f00141c74573800a25222b6c00524f5158e00295488aab00149434547800a48222a2c005131d150e00286ba89ab001426a453f800a5efa29cc0052fd902a600280a88a6b0014b764533800a5baa298c0052859149e00296608a2b001447e4511800a50a2287c00521fd1436002954089d300149da44d9800a51fa155c0050555135e0028cca89a7001494044d1800a21b2260c0051be112fe0028fa08977001471b44af800a410a256c0051fe1129e0029046894b001471944a3800a39e2250c0052275127e0028d7a893700148454497800a42fa24ac0051ecd1226002913488db001481f4451800a44ca223c005227111060029140885f00146c14427800a451a20fc0051c751076002914e883700147b74411800a4112205c005192510260028ff8880b00147d743fd800a376a1fcc0051fd9077e00281de87ef001478043f5800a351a1f5c0051fbd0ab600282ac87cf001474a43d9800a3d2a1ebc005196d0f260028c6c8787001463741ab800a06aa0d4c00503510ede00283b68783001485443bd800a44f21ddc0051afd0ee600290c2876b001480e43ab800a3f0a1d4c00521810e9e0029040874b001468a43a3800a37121d0c0051fdd0e6e0028d7c873300147364397800a40ba1c8c0051aa50e0e0028f3686fb0014699437b800a44421bac0051ead0dc60028e1486df00146b0436b800a39ea1a6c0051b410cfe00283ba867b00141da433b800a423219cc0051e4d0cd6002908e86630014849432b800a41a2194c0051ab90c9e0028d1e864b00147304315800a42c2185c0051ae10c260028e3e860300148a142f7800a4522178c00520910bae002911885a700146c242cd800a440a165c0051cfd0af600290c885730014898427f84fe09b2019c033038d0ace8c880bd0f7d0ac60028fa31c690abe00283d7048e23e2152c0051ed10a8e0028ce2853f0014159429d8d821a3a0d2c00503490a6e00294ce80a3041c0284297800a06940d5857930b10a4e0029041092237c2146c0051fea45048a392371b050a0e0028f1685030014c47410d800a043436f86db0c42141a13ec8812b6509ee399972284ef1b0cc1742718042033a137c671051d09b60028f6c84b70014a624247800a091c32982ab0c9624a2123c0050ca617b460c8c9511ea130c323864911c9037e002819b01be04a408f812d018e63fc75684c30d9a0ee43258649085e13048498e7f229e63ac8a182cb093e2e42122c005033616e412291850626613ca8180050252047c09683130b72461435c86c90bde0ee48498e7f229e63ac40e8afc848b09142dc80c13175091600284ad033508c60028f6a83e30014020850f0b72195415941e9800a3dc20f3c0053105078e00297c483c3001467341c7800a3dca057c00511c200140d880af069a00fcb1481a2815f0014057874f062e0e4c0d88ce3000a540c7b88f01230a0d042e491871d2902be00281b1015e06bc36c98c32fe906c60029710833b067439340af800a131c05780a9082e1e82057c1a10dae06bc05780050e4a1c043828a1d2c525fd2057c1af03421b5c29b86c30ac215940d880ab015e39f20d8c0050aca15840d081af0dae5c0429b86c3313a141c01f8765036246141d695c32fb506c600297f4835f00140ce871f1ee5068e002950283430014470419d800a18d400d819d0ce20d3420381a10e1e1c743698ce1055a174400280ad033e269ca1441a1800a18d40ce8671069a00fc0d08005080e0d34207987102a10686002834d007e101cab88150833b18d4497800501521b4c3d04199800a36920bcc4970b4d036601c94f4817f213c0bc40a789ce13941ec401f814e02fa002c01f000a0fdc0cc80d9033a163a06cc00501b23a7a0ccc19901b20fdc00f8005235e068475e8eeb034636dca20829d1de5068e13d8ef3091e3bb436793b683430fdc00282a50e9906661fb81a10346067415281988347068406c83f7003e001475e94a71d95068606c83f7003e00140d0819d1d7a15cc76540d981b2211450a81a281b306bc1fb801f000a1d540d1814707ee0014277800501b219920d7c147000a068ca2084ee83470fdc002874c827b00dc055813c8343007c00288ab07ed007e00f83f681eb1c148e9402f81ea45fc8be869b21cd007e1e0802f0c96285400f402f805e177c0028845052606ea017c3c1003f007c002802f07ee0e9c20d819d0375007e3258005005e0fdc00f83a73192513c20d402f87ee0e9c0028a2f0342036401782451286612c298402f800a00bcb8083a3037d06864aa83f6805f0fdc51783a307ee001449f91af074e23144aa80d9092a02c4c648513005d06660028a1882d7054482e8047318103d6bea90ed0d2e1a9487740e784620a6a071d25300410366120983c810f16ec2e1863a803f021c002982301b2007c04380e30ad2039c1e083f7062e482c0059605074e001451b88aa81cf0f041fb920b001658140ad83a1074e50cc37480052eaa063c0cc81291f8a20d4aa981d71f95038e04383a12445021e06c801f01ce0fdc00f80e30736021c18b80d90e361c34002816b030e067407a81a1137223b207ac5970b2a305407a41a181c60e6c0b581a1033a007c0438317000a5094455416b800a23a2099c4bb3199) (ReplayFast.packedGroup 6 0x6bc19983ef002e09c428d401784e2005c569802106660e040d783cf070e103a199c33304e24ddc5fb4021806609c420a802114d510560d783ef002e09c45698a6b17e2154c9639421028e48e45dc4017866609c40d78017078e0f8c5fb8bb926ee0fbc1bc929b17e1103e0d7941f07dd054e06287f2802f488c1388a6b035e14cc18783ef0ab6103c00b81bf028e054c97d838724e1103e299830f070206bc1f7827113ea0b8c951438184e22e521bfc0d111790cce138833306fe27d2199c40f06660fba1bfc033035e09c420783ef004229ac20a837f17720e04c3f8b94882b00cc138837f177206bc20783ef004229ac1c0834f12a62b4c45280b9148a066c06280cd078e27d445f84e705f603443b78116881f00cc34a859908290dfe13881af06fe0b945ca437f806606bc138837f07de56343fe881b09c6196c34a87530d66184497492a314d50dfe01982710042498c535833313ea09c45698155035e0e1cb9343338d2a0ccc471434f8d2a0cce32e840e84e300cc24f85890ac216ac1998b81114a00840d7837f04e20d3c47191c10cb6122a1bfc49f0b1206a40a38733035e5aac1bf9275159a498c5d9434f8cba0d3c136449f80660ccc20ac753038d0cce0d79377093e13dc20a8333035d13de0d783ef0de64cb41e88b7889170e0c150826c882b49d4525427180664ddc13841af806606bc1f78bcb232e1fe430d841503b24b1c52b81470fca05742b492a1031e06941ce89f8890f02ac0de441580662afc5e881af07de10545d3882f27fd105601981af07de105452b92392ef62f2a20ac033035e0fbca4887f90c3607645e541af80662f442b084f70916120c2c481af13c24d64bcd84c7179e1ccc5bd88e303561f3c24341af80662f4427b848b0042295c0d78abf02aa10545c285bd81aa2d44341946c89ef00cc5e881af157e158427b8bcf0cb65b9c4f084e71eca2e120d7c033035e4ddc5e78bd113c2229405c85bd170906be019892b035d16f6019877f24c62e9a199c3ef1db60cccbfd85bc86670ccc2ded27517650cce0198acd07a60fbc24f87530b9249acc1183330599127e1f7849f072a5fec3828733249a17241c28acd24da1bbc3e286351641127e1f785bd24c6127a2e4c733249a23ac56645bd8e660fbc9268a648a375cc45ca43ef80662f345fa83ef176a3ba45f7451585c623321f7c033179a0fbc9318ace8a13051c0d443ef97ea14241f789f0818703340614509a01e2e4a1f7c50917ea066c1f78a6702aa59121f7c3d3129a22bc1bb839507de1ddc5da450997ea0f4c5f781a509bb051cc8244d7806661f224fc0330f764cb2245c48b17d225149bb849f159606bc284935a893f00cc5e4848b17d22fb49bb8beb0042298c0aa83d30f06238c4f691cd0cb63d945c8448b97da3b6c5f3440fa76e09b2133c6c50d8e099a205c49f09260e921cfc037007602a21a7c6cb276d0c66baa840e83a7074c26842e987ee0e0c05483a30d8a1ad4118841b0bba086c73a948723e107f61aa91fd03f9099e25082d308960c0212fc5d103c90786019825e83af00ccc7e4187806625f2007c033001e0e7c0c341af89164d6a0c3c033001e217c1ba418380660c62043c5db1329003e007801b0c31003e0078087126259642dd91870066066c1f285c4810f003c13381870c3a07840c1871f0e2611548c39751010e54fc0d740878b9216ec00d814f029a1874334808703ae066c3ee81df0aee09a4900985883af075c2de9012835f1c7c1a786c9035e0c320c1c1e1001e099c0c38569029a187417487110bfe060c30787ef09ae153c2bc81ab0336075c20542e99e5211520f0c00f04ce060c0c385690c3a1c64386871b0bfe183c0f085eb0a9d099e007801b115e0ba42aa81ab0afa00cc13342e98066003c00d85692dea22040a78021126247bc4ae875304d214520e6c1cd03a210340d140b588461252007c033034a03040cd80c7004218742b4801b115e613c05a800f06ee10b428d88850b9e04a428b8577117600cc26e8bad177a2ed41748423092d137601984dd17560ba41c144dd806613745d382e9197d137626e84230e761a4228dc01b0ad2146a310c03310bd18763108923162a187433c8af88c3b00cc30e8b111612189c4d4862112460bec58a88c92ab2205c94691832e8e2a0c1e3830e8c4f18745888b150ac21884491937126b22c2c27c8b0d0cee476c58746218c3a4ddc588461d962a3b6c58746198ad2047230ac033073d16c6a398ab485630ac4136451fa8ee147c57b87490b6118160bf81e6881b16fc206416b827e05aa14dc57d035509fe14d82bd04fe1022300ce531d0e03f46cc419d8e4e1b240ce45cb8b9606aa002c00531d502ce00280b280eb001403a4029800a00a208ac00502290276002809c881f001420745ff800a33e2203c005080d105e00284168bd700146724401800a10021efc00507bd029600280a487c300141f043fb800a0fea2efc005238d099e002826682e700140b945db800a230a2e3c0050b8d176600298b48bab00147344197800a065a2e8c00514d1173e00289208b9b001439e45cb800a1e422e2c00531dd170600288728b6b0014bf045b3800a23c20f5c00503d516c60028962803b001400e428b800a0a2a18ec005063916be00298b68b470014c76459b800a23522c5c0051365))))) (q (q (q (ReplayFast.packedGroup 6 0x824034805f035615dc14b85510dce171207ac6cb0c25016e10480f500b504c600e892d015103d61d6854680b7028c16c81a5041202c402d80a9026222040d7405b8412229402d864b0cd2184cbf8405b833e028c16c81a5041202c402d888101ea18842e896e903ca5d840e5405b800e017402d859f233e188207ac0a3041202c40cf82d9034a220431097f911fe02a4051813b09f6176c36594fd01e9067e05182d9034a2d14038813b026207340cf80e50ba2071c36580a8839b08240e6825f0152192cac842098a8a174415541cd914a2d1403882d9026204ec2638535014606940a380b111020734a6880bf0dc6186431886f51ad64bf20e6c1a505b204c405180b1110202a40d7d7610b89067e27d951b0a860aac36586c731e104c6051805b233e004c00381510349028e098925d00e1028602785fd0412481a01ac0c7039a3554038838307ee02842c2822306fa160c01586cb0e1a0a5419c8035046217749a987870f16479440287f5056e0a0c346841b0d3e0aeca8b98c7233500d606381cd070601c4050837d0b061b2c38680cd044616146aa83f7268e12540cf844508de117c01a83c307921c54387857f0036028c2a7813f0185067e365963d2529028606381cd07060f0c1e48071006e02840cf8325020e297c152419f8d8a00dc10d96308143067c063918f002e02840cb80e32045067e063918f092a35541fb82310bba07341c181af088a0ec401a81c50f161fd4a8b841b0c8a1ad40cf92cb0afd067e35a83c30792067cb1e86132b3646da1d8c1cd12a20f2a063c3b103360f2c0638c190341031e0cd80c730990f2ec2781e28617123424d42239aaa164438f830b04460dbc10e83aa8447088c10b83f486170c2c1f5821906290ec60cd85f70d9a079a133c6330c3e1c7438784431181086e2f289f90ace54443d7801b02b604f20e6c317054106be1fb821b0461065e1528495089208c20c9c3a90772112424b417f84ce06ba0bec42f088e11342134157872211b422684ae81d303040ab80c70fe622fc46e811f01d22a4c44a819b02fa51040bf81e282fb05f478c984b000905f628b8597032e0ab41d883ad033e4d3a0abc1cd033504a6280801681b7036c18b85211b9604b40948479002e055c0be844b1efd05f606d83171b9604b47c2415781b60c5c6e581291a71036e14c8dca816b251c948819280e302d41e5885901b626640ab817d00e2629c4ef43cbb1a6055e0be815701b662e44d180b513be0f2c0ac840e82af169c0ab4735815258fc15545a781b6038c4cf80b513b605640be83cb081f0de45829776810b021400b4179806e069205ac0b502ae05f41c381c706ea1c6420785a6816b05e40be80e3072a0dd41c289b1283a02d20bcc5a7258e051c91c817881b7036c0be46a18a2e230206dc0db0d42055c07192230b4e0f1c93a837925362812350d8d301b7498c06d89db3172277a06dd2630d42216c071830f152e055c06d83c7028e5d3c4ef45278c26071a05ac0170b4e149c05a472d8872005a393d59d002d157e2af80168e4b073c003801100ba22f2130c03b2c0e48b200fc261003d039e36e866f0a8500ce01980e681b700cc06d471b8066374a12ec03304b905f6019817c8e2700ccba645cd8066173226dc03309b51c3601989328e1700cc69d467b806619ea37bc03331ad17de01985f68de700ccb4146f1806662c2376c0332e251ba601988c68dcf00cc3cb450d80661432371c03316351b7e01989388db300cc49e46bb806623ea35cc03312690c5e0198316863f00cc18f46b18066224a355c03317611aa601989108d4300cc4e9469b80662f4a348c03317ad1a1e0198bd88d0b00cc5c3468180662962335c033162d19960198ac08cbf00cc5d4465d80662f5232bc03317bd19560198a5a8ca700cc5d5464380662f6a31dc033163918c60198b188c5f00cc58f462b80662972314c0331491189e0198a608c3300cc511461380661d4a307c03315f518160198b888bd700cc5c545cf80662e322e4c03316ed17060198a3a8b5700cc562457580662b1a2b8c033156114ce0198ac28a3700cc552451380662b2227bc03314210f9601983e4899b00cc5c744c980662f9224fc03317c5122e0198bac876746bc15541a389160f248d783c307de0a8c24f83ef235e0d040d58047054605040d1801b231a249c01192010a0201fc47341a3a35e0a8c1f781ab0ec2068c1e483c30766223a24fc3b3133a068a245c3ef0e5e06a221bc1c7092a0e8c365848f0549103e37a81e887cf067ca2084d910960d060f483f706820f9a1f7c3ef081e0fbc21b848b108a25048c281a2891710dc0cf8539086e0fbc24581a3015a1812245c23d309d10de1f781a5033206c428989310ca660fc492823d3192513c9e887c4815f2114057441587de103e9db86cd038d0fbe1f781f1834207c403a43ef853e1704064cc1902e502de01180c904d202da049c093002d0e062648bc30d2e4ada188c57703550ad60198317050d001600281b788f2005a04bc097002d037615a857501ba0ad40db91bf0ae21e0429583108667120c26684370c261aaa16bd3ed002d09c6b0180a8835f16d43658004804317c43344017802e0ccc1f782710aa62fc200bc1af06660fbc00b827125f6200c3de802115a62e5416b95fb25462ee4bfd8a6a8043) (ReplayFast.packedGroup 6 0x4794a8986ae806700d41be810f004e0134019807f006a00142f884d701f6049c251836b073254bc35b8e5d0cd901361be80270be2043c03f804d01b2001408d86b705060b1c07e878d0461046e03f810a81b3009c03dc03300690136a68802786fa043c03f807b006a09b400280d9038e042c02684a508da122426b8215009e009c00b80fb09ea16c414e8446809b005c26b80fb024e13d4249802d069a12ec260804d042a16c414e841e81b301fc03d8005006a1b0c36b826d021e0df409980d909420bdc18482f1083a0f7455a407b806a016c03d8034821f079c01a822b00fe060c33986cf000901ee120818280070804115823d0482000c03d82ea80ff01fc0f3410d8e320952073c4d7006901fe0d193b6806b07c401a955100fd027623d801680ff07c401a807f31fe01fc0f8817f1306005a03fc09d03e200d403f93b703e101fe365807e813b01c4152837d021e0e0a01ac075006a0aac073843101ce005c01a811b013a640408e844d0269039e08680e70a024eda086c10d023700d408d93b6826b0e941398328823b1294139849a82371b143aa410d800a0ecc01ad3b7021a039c01a811b0a02005c13f843102fd046e09a866f0dc100d608680e70d9600d2086c64b01ce24b409a86c71275039e038807524ba24b405940a181c6033a03fc071057a0b4c13f8103087e0b2a015c2fb0e35000e001807f00561b5c28080c7021a094a015c0030d961afc36b80e703420fdc141837d09aa08c401580a081cf000c07384fd021b005c218810b86fa08c4226849481cf000c36b807f0d9609b435f86952d76039c222810b05061354695823080bf09d402f410b86de0e441dd83290bae09d40b840e7802e10c4283815702fa127431f858101ce0dbc19482c113ca1ec413a879a81cf401487882c9065501fe00186cb04da1afc36b80a900fe039c038810986fa0e0c08483a281cf1a5407d85010862005c0ab817d0816013c07383b912ea125a073c2c105fe543206dc4a512ea12ea03fc0030d961b5c03a4035826a24b40734003800600d409d8005018e094c218894b0335017e2eb88f2806b001478c800300e2162c9bb869504a600d436e825300e2162c01a82ad0ca2041413680050086259c02f839b17f6106202fc05f021e0e9c1de83a10bfa4d8a02fc3b9076a0ea491b83aa80071b04366805f00fe0c5c136811b088a047403f831700e209b40b582830216000c20f82990519000e085810d01b612b425d802b0bc20a243c380030669043691b810c82d70c5c34a83a708820ef42eb8ab52f5a202c19d8789056a19f41f0413385ee0b4c10a82f08237046c216800482370014021858700e101fe00281a3060d01ee1bb805b00f601fc002811b062e46bc12a411b80b64ddc03d807f038e1b3413686c10d2a0c1c08d82a5088a106208dc11b023b0e441dd842f07362ad4404849100060e9414483288237046c20883a7095e2ad4248880b09821e2414c867d097d046e11880711316202440591e50f12201c33e810d0b460ad41d0410d8b0e175c14c8289051a2d9c202407f80f6016c34a84c70dae1b3c36182f705a60bc4136841d009e17f42eb807f060e036455a97ad10120cc48f2951f04260d1c15c83ad059903660d185b480ff17f41698695062e01fc9b183e080ff0a1c14c833104ca0c2203dc05b061a0c4c03d86d7025a1b3c28081bb002e14842da407b86260c3407d805b0d2a0014290805f05ee0b4c17883010812113c2ee802b1469017e189830d000a148407d8695018e1b0436681df082e15b402f8523034a16e4a26405f84da0a4c2eb805f0baa113c1ef80271469017e1c8842f0736632c193405b8da6071a007c8a5038e184c03d805f034a016c01c800f126205440548141055d003e08681c700b6069403d80d900fe017c01c88a505b24c6c0a886330a0204fc0a0811d0152101c45c86b507d21bbcbd1850f034a0504a2a81470b8a33041e387a7001e04c408d86ff02661a0c58187f1143d04ce512836d164d046e515811b165904c6317860f0d0619aa08ed6e923c64ad4395410d80b6069403d80d90a7e01fc104805f007206ac0a88577002604fc98d89a10c66294c09b91e902622264108826b2dd2478c36e872b13ee638203dc07f038e08240d2805b00720b6403d814d00d2008c07c8271126209a207cc1c7114a184a03fc1c7114a184c0e380f900b6069402f807f03120604104803905b206ac2bb8579134e04cc2a798cd08c609a421c860b0f4a091c36e40f980b6069402f807f029a1c14380832d0a8d01fec6881a480f304dc07f807080bf016c2ec81a50072082430a853f0e0a03640f7926300f201fc02f8069016204fcace951880f30c44537405f8bb214fc0d2813708c211cc0b589c10355016e45282d9034a028c02f8597035615e402d8209016203e430a814d029e062c44088db2aea04c438087030e2209aca1e880100f20474038407981f604342858079291d04361f4810c81f3498c02fc05b01f2165405181a5033e082405881ab00be15e430a84db28aa0d7c1ae959d11fe12ac2a7801730ba03ecb3a87230e4245a4c808f911a7e3c847c1869f12e9067e0518209016203e42ca81a500be185429f85c506ae1c14a2a88ff0956153c39081c681f3016c05181a5041202c407c945500bf028c0d2814d029e)) (q (ReplayFast.packedGroup 6 0x3d741078f1484c33cfc2f18f3483130624bd4424788d6091a112c375044a08c2123c6dd0141055e396813302ad09162c480dc83e3046c050410f821e07c20d3c57b034d08f601680b9019a03141bf97ce847704b42a740dd8abe037210dc14700ce086a116c5591d4e108c37784590c220522115c6d702750846050811b042101fec4a86f5028e3a9c03f93ba844716242b0819f0b51086e2b488d6842b025c9094213805a488c1e3929884230514396816484130c1c05041f181d2059206ec0dd0b5107be073872d002d0286050852683cb4e9c48641d585de204a065c0172b46055a050c0a124be07940658a970b1207540b7853f0a225154a278163152e229401f86e50ac24d6c024c04901e5079654b858902de14440a087090e220c720eac02d019503ee07d9818839b03ecc6241cb81f662b20e4c0fb23b9026607d8098836303ecc4e41af81f6142a079c0fb01e506b607d911c827703ec18f4071827601c209cc13900e104ce0998070825304a40384095812a01c2049c09300e1066e0cd8070833f13e40384127824e01c2097c12f00e104ae0958070811302240384199860a01c2060c0c100e100b60168070806b00d40384193899e16f20c5c39d14e10626117826080bf1a9402f401f84e6007a0c1c221246d06061fd876a82ff0f2c059417d845a26f20b8c445085505ae222842c802f11f400b416588ea005a0abc477002d05162798016826f119c00b413588d2005a099c4f5002d04b62308016823f116c00b411d8c6e005a08dc633002d025604a8016811f023c00b41158852005a087c623002d04363168016820711cc00b40f988ca005a041c083002d03d621e801681d310ec00b40e78aca005a067c01b1165032e06580e90a4e038c06797bb03b21bd40aa87e715ca20b491240cb899215d407485270b32032c07180cf03b2039c3f140e98a4e03a42ba84c90b32032c07a80e3019e1ccc07c80e3019e18ec0aa852525be039c3b940f9acaa173a07ac20101d21324399852701c6033c2ba81550b32032c07d85cf2ba60f6c9c680b716a21f1c292852b0dfa1bec348878510821d1c33a867f01ea13c431c81ac81eb1b7c36c80fb002e1ba422b40e98a4e2b7460480e3019e25a44b598a681cf574c2e7409f813e364a072c2c50d4e088417640e182ca051206fc639002d037600b84ff00e1036627e80168123024403840bb899e585205bc68301b902be38a810c813f45bc2269160810f04bc11f831680fb13c400b405b8aba1dd428e403184fe28bc50c402d81d206940d58579238a03e401a895b015e0b641a488910062513c422863500b60114bb085f52ee222d42e186930886230438b802d0db5016e07c8035015e00c4074863512b6471405482ab2eaa170c931943d03fe576c129871901ce1b82018c0e9034a037c018402d8be2172c0168290806303a407c8035015e0d240d282d91122256c0188147114a02a4155805b04e21b2c496899524c600e406d80e5078e1bdc06c405b81d203e401a82d9034a16bc8e2827f00b65cdc0518039016d016e074803504fe0b6405781a5238a038493184550282461c03e85c3010e5212018c031013e03e2018c0e9114a03d408780af027602540188613020500c608780e905b2069407a813b0072039409b811b24c60aac054805b078e0384057807d0282471404a8891035615e445281c705b21a54054801726f200e40a382670d6a047438c82370326047c08a80310582049499680ba8063107c0188426824b2e6cc828ba2823f0fe41fe848f07410476aed85c30631046e07480df0349043e01a80f981d203e2081cb251f1103d607480f5002e140407c40f581d2069445284450a0a037c01a80e901ce0694222985d114a02a42ed80f50b69039e07481a50072049437240df81d20a6c2988891008a3c64bb085cb2f3a09b41d184930929036e32b86430ca61a6cacb860481b3005ca2394370fc6186c94687f90b3a127c9df848a818f3bec69381031cb102fe60c83ca815f03a4007407f8ace005a03dc23720a501ce05f831b1f9226ac6a5405b983227ca01ac30d006a1b3402d8199061a0c4c4aa830d00b600d436681b080b700d418980c6809f07e41ad8365080500d601a874d061900d601a830d18320fbc0d54035862608ec186858f048a037a019d85f034900b61b1840d0986192c2684027b182005a002c38306fa089c118400380fe00d4013802d1abe001409684d7006a00b4013807f1abe00140968003062d00b601a802d00661af40f385e512d900ce01a8027005a01fc002812d0d86135a016c035004e01fc0198005025a00b460c84d7015e4612019c0350066016c26b4033805a00d4013812d009e461431e8c1904da08d4100811f00fe106c0198451094611b434c9020809f031c0e3403384da04b424682a4805b00cc016803509ae00b4c7f802680670fdc013803504da09e41988033025a0722019c26d04f201fc185833a804f009c01993b6809b03ec26b4027804e06c2019c027006a00b401986d7037500ce013802d006a01fc00286d3037500b603f80330069009e03f8035004e00b4019c6cf0d920012016c07f006a039c0168925000900b6263803505aa0754013865900660a143ce881906fa043c260804f00fe129401680fb024e0d3403d84bb01b6113410a80730eba) (q (ReplayFast.packedGroup 6 0x55440d240a38c8a5f6a039c047034204dc09a8f190402048402381a1026e047c09a80f91e32033c78c81a101f204d408f813701463c640d08135026e30540398201008e047c07c80a105f2049c09440a38402028c36b8073182a04a46098127997a321c1108c16814708040514121902208ac07240cf840204ec36b80a3843e1a8c0948cff10de3082023c1a1026604dc09a80f91e3200b40cd81a5008e1cbc09380cf03320aaca7e80a2819f066c0909331034a07dc0088013019e0542090c121035504a61b09652824f06840cd81a5026e047c09a8f1903ce049c0fe81df02520744ad78269110104a60d081371e3204d4094819b034a1cbc0f3819901f20782094c1a10252184a0fec19b2bce06920f3c253001d06860d0819b034a011c0b541a18342079c0facf19032e05c41f480a883cf068436b8f1902e217cc0b5804709dd078e3518a8718a506860d081c8839f312c61080fd18a107067268e8501fa36520dfc589033606aa0d0c5890356065e021816a831302c402980f283071a5c20d417f83ea20042688365071d05f60a280a0827f193430485d2806b00d405040778dae028202fc241027501160e0817f03a2228c187817d037e059c0b4813f0a96488c0168069053616bc2e280330a3e011c02284d32866170c0ff818300be01dca77800f23ea1c4c129407781521554183861480bf170c2dd854b0a7601dc8fc8735097a017c09d41838c2616bc0c180a9001e1b1412941838d8240da0bfc1bf02d213a20bec1bf02ce04fc911802d038203cc0048150823b1c2408e415ba8aa513c079411b823605140f7408d8e3a1c3c301808c82730c1c0ee80a8823b1c4420141078d42008a082d3d30139032e01c80fa81931a5409d40a782be056c061409f806e03ec00881b0809b1a5402640778142027427681c9013d017e0e480de805f00bc36d80a08083017c02080c90036010402f80770186090c0e3871900f101ee29d854b02c901e61a08141054501de02f80410192031403d80a7023a06dc03b9551048e01e49a640a780c6029c15240c9838e021403d805d0e3e01de0db8f1904a501060208c6318ca0a94002806300be03340e384e5099e2c9c396807701ce032c04c818525b101de0318005054a1394082825d0082017c1bb80cd018a071c38f807700a6020c45f8a29151661fc064405f80be018c152811b014d041627288d280bf017c020838280ef004c79f82a500f606dc69680772aa23c4c78c8f4103063bea02fc0cd00be004c042825700f5017e02f8f1900be61cc061828f03ba039c0b280e9020a21140e941058a72050418e405f87ee61cc12c80850186101c0828295048e041c397805e820f0384c6e4105855a0f9c0d4837502820cbc1ec40c78e5e069203cd2632a4501c601c81a480bf014414a824701ce0594396860a80a3079c14f8c19125a01e2020c05100be078c0d0864b0986014402f81a1008217942f7819680bf0104002800f0172066c02f82e316262c02020c051000a018c02080c700e103262728b02818f0b8c58180bf89ca0a92038c05100820014031825d054901060078041033501460078d5504da003c0288071033619c4290819680e31384152405f962618c2028c05100bd018e2c4855f0b51017e12f823080a3003c6aa8611048e017c028819b0182199c0bf4051801e3554308824700c605fc4ac866f05de0a9414180510649018e147833880bf003c6aa8611048e09d402f819b054a0a0c08394ff0649017e320805e803b04f454c805304f90016002820100c605fc2b9801d018e0804132401d800a018c00e82ad128e01c200ec201020a355400e80050e3e032200ec0bf003a04e478a4105800a01c40318947055501c6100801d05020994696807101420be40c4407184020074002810502fa0a047ce807082fb0804031817f000a05f436285728313018c2a1820102fe066a0bec01d2112251c00241058402018c0bf80050d8e15ca038cd0b1a5a633c03840c7818e081c1068efa818f0074c318f1280c7018c00280c7020a1c7c09cc0bf25c23bfa082c0630193007484440c780c60074844800500c602fc00e871f1e2902fe00e80bf1e26085c77b40bf8416081477d4063800a0804137800e803b00140318201000a007405f8f9d0145018e30382011959007600286070402007477d80631e6a08746568d2c80c700746318c65000a181c100953f03f61c8c03140bfaa56001203dc10502710076100800f003a010605f81a0803b0074100800f000a5fbc303819b195a031c10c82171a61007610080050c0e484400e80050472080400797ef0c0e073c1db847f0bca06840cd80c704320df200ec201190a00161008189070600142c8804130ca00740be839f00ae073c15680a9015a008c28b850d2a4208a200ec01d000a16441c1804130ca062403d800507060104c32817d0679010610782031e11007600e8295044d00760648005803a07f40208189000a089c147807b0679089e100800e803b080400e41fd84c20e0a020c201001e08040c48383008247b42db826303fa099c11390b283fb16ec2db81fc84cf3c6c1068d3884c70e0c0c4820107fe0986141820f046108a60548471048d05f60c4820106aa05f46558590844b4834131418984c2089479f8f350452062469642659aaa003a130c2610f32) (ReplayFast.packedGroup 6 0xe7456f86f5258e25cc7538147084202d2069c09b006a0294b0b8edb155102d604b81048137029401a809b01a60f4c93592751db61bbc05a8b7c81a700d404d8b9f006a026c10285a10fee493437a971f12e63a9c21081f91731031e05b80c70dde034c05ac1610ad205241ca80cf016a1552069c0a503321bd45de9275180d031e05b8199018e2b8c91288330f7a066457180a5049e00d2063c0b7014a031c1e9803503321ccc807941107e2241448192252486209c418852f0a561bec37e80f70fb2460c3ea96b9037206d433096be818f02940cc80352cf22e8c1718900814b066405285ab018e591c2458199093e4efc41f923102b2066424f803516a217aa063c199014a16ac0cc8643018e17ac41c877d0332127c01a83db26be14bc5a840c783321bd424f8733006a186c48380d30cba17ac1ed8908814b00d406381110ad21394bd384cd0ff2200c399977d0c36495c3b885c9072a181405286f5312a10842118739028e07e40f88105092626ec3424111806a031c08897a706a21fdc07b8b530d55044606380352f4e200c3b887f90c360d4427286570ad20e5405298950842108c0a381f903e204143438067012e2cd49b48130818f14cc06387fb0f961fdc94687d9006a139428d851301766154332857101a64bfc10d822c81a715a40be81fe818f5e9c01a40b7833200d405b862b09ee189c1a885c0816f00d40cc81d514f6285c05b84c7099e138453681f101ce07bc0fc806714860b8c06995d3259242743b3837714a2044499880b9018d02de01a819914f60f4c39998f9006a0a94017819914f602dc521817d05c6215c07e8f4700ce03e4c8041d5806a0754a8e864f0649075601a8205054a05f4a6d87f7251a15640fd81d510fe220c50d8a0d145a0b8caf49747005e03f479d8f470df61bf433f8005084a03e49be8f3e83ab0a940be8559093a0754523888b11121decaf486fb0dfa198446c41d58ab200d415282e301a6080c0ea80fd1e8d0816272803481fb01dc07e8035041200bc0d685b484070f3c01a80d3054a246403b8b572bca019c05c810883ff05842ca81f103f207bc382839508ba4cc20fec4a100ee125a0e7d779006905ce0e582a480a30964128805701f500d601a817300a2066a0e0c49306e105ce01a81c70746073c78c84950382124c13640b39a7e03e469c403180621d52028c0030256014203ac075016652a40b941fbad5e28341e88a1a816f290c53680b714f507e6073821083ef100412d94a90561041e083952283eb164c00a41f381be079e07a809c814307d4050405f8d2a017a0e4c6950391078e34a9526839b1a540e6411b823602820d7c695035d078634a873483a31a5429341cf85d202820d1c1a3014106760ce80a0838310dc05040218d2a00820d0c417014106669bb80a0831f25dc0504183917202820a9c6950bed051634a86f282771a543764139901e028209bc6951ac504a634a8fe4824f1a54c174121acd6028208fc6952c79047634a9640822f1a54b0f41158d2a47e2087c503014103f636a80a081f31b4405040d98d9e028206bc6cb0141035635f80a0819f18d405040a78d2a1a2a03cc3e90141005634a8612801b005400680fa80e7035c069866480cb0764302406181ce043a02ec51702a24f52027c05501f5011e06a851a805f00042c4802f2aa206aa017c1a100020364050807d026e1a3c004c231030609b2000c0012c4a16fc00480a70b76013c0d08137026a03e478c8149031e461c15140099e32013c0008043068201e40a8400180ca3c6406780a9004a01cc02381a1026e047c09a80f90b6e00bc34a814500121b0c18386d7022e54740f180fd0c02073c00081fb242e04a40fc806106ce46ca017c5bb035606840238f19019e02a409d811503be047c09a85790afa0694017805d0b8a05042cd81f3230d017678c80cf03be013c08e402f8342011c0d78595009e009409b813501f23c64058952300ba486412a86eb005d04761d6802e80cb51340d2404f8be65894063402f80123c6430984548013009402381a1026a3c640a280092a3a17cc2c286d708a900960d08137023e03e478c802f001216ec2f98115004a013c03241178dae0bda032c5970d12100c22a98e9023a31e42a7404f80ca01141f19186804b06840178009022a17cc2db80cf00e6011c09a8f19004a013c05481390dae47a434a8f0f1ba23e5c5008f20809f3c640d080cf005e00242f981150b7e045c0a9804f0545045e78c81a1026a011c03980cf005e00242f98115004a051405c80d1098e108416a8307022e1da43b687d10ffa16848d48b26804b16fc01280c5117d013e1d682ac804b16dc34a80a902721b0c36b80fd0c0200040fd804f0e4900060128df71caa368c1678000804b2804a449062801306840a28695019e01cc0238137026a3c64b1284330152001c00480250d860c1c36b80f3038203f49a9878b0fea457409085dd0c2e17ec8c041218bae185c55a85f903f6418a017c047035e00bc09040fd9cd6353407e8de8805f06842df8115005e150428b88db037900be6b18f19034203e409a811f026e011c06786130be6045401785bf234e22fa017c5bf0b7612e446d80eb005e230409d812709de461c22a4127833209541b48367024d06661ac835f024f01149a74121a89a58940d240cfabce)))) (q (q (ReplayFast.packedGroup 6 0xb8c50f4019803a0b5400c802306ee00c404b8035003a4b4440a4031803a006401a84eb0332026c2b493bb00ba05ca011c09b0826007401a801905aa005c0118097003a00d4012881507a22082011ca1f0b8201bc1c28d308033005c012801d013600d4073811b00324f3401884e50046170405085a08047009400e80350046585c3404023804a007434183c48033046c00b8025003a00d400c80230063287c65a8a24804700d400e8017023600642728377004a026c91191a1078e187401182d5004a007401a8cb5103e0fcc3074023a4ea19aa00cc1f101ce005c04d80190fca4eec8d095330bfe07c407391e32dd206dc04e80770a6d00660f88017006a007430a84e50032478c0db8077038d006600b809b003226f41ad804509b1006607280770f3d005e00c8041002e008c104809b006a00c403082ab00d200cc020807080d31f941ce8081011626bc0a6806880c300c402080170046082416c809b0b2e090c03087e50ad202044d7818b016205742ef862500ba150c29481830a9d01860208017004600c4104803b006a00ce07d805301fd00c602080170046082416c80cf01ce00c40198f1903ba090c0b280610a921cac03c85430c16063a03cc10f2952074a019c09b0082005c01182090062033c01a82ab015206248c7807b037900c60fc8f19231e02a2011c01d006a008c27281f6804708fc01181a10601008e102801c802f010400c8023006600c400b80d7073d00ce03b80870065005e0118019002e05f4020809b006a00c406b80a9048601e44d781a701f60164029812080f3006401a801702fa026c02e945501f501760ae87db03c9008e00c80170082026c10482d90046057404581a50fb605341ea40238032082401185c703b600e403c80d709de5db447440238136010400b817d003206ac2bd801d0ab2131c2ce87f7251a009401a80fb02ce016402981c3098a0f1c33a97468033010401a80030412042200bc0170006026c00c815d02c6008a019c0d90375006604d8199006a072c10a801701ce0104012801d0b2e000c0478135025a00640198045078e02b406340338e02010401989170e125d540dd403380060104019824900ee0672019c7050062035c38885630b6619541bc8a4e80470104019401980ba153a00bc199006a072c0738041019e00bc00c8215002e14f428b93d530be027200cc041005e039c067809b0a96058c0ae80330139005e00c804104120b640cc80cf006a072c00b80e70136165c011807f0162150c08780790306035c2a7853701d2074a03fc09b008208242cb807f04d2150a03fc20905b2039c06780350306035c03f854f0a6e0e34190402384120b640cc80350396008c07985c7011e035c19040198136066401a81cb019e005c00c803501e606f203fc20905b2039c01a80a90306035c2a7812d19e9005e0738085002d01060cc80cf00fe029404d80b7018a039c01a81bd0082046c079801781ea07cc00080168083033c03f80a5013606f406880b7041202e400e803500ce010426398a90b41031e1e38025003a026c01a865509ca154caf483e30dfe18a205bc09b006a000c01b8487036102b61779388814b006c04d816302ce030c00180370036026c0b38163018622c405681a3053e071c03b807a80ff026c00d807f0fca05741ce92132542053409e407f80fe007404bd3d70ca901fe00e8559006a13ac2ce88030f7a009476d969f1481009603f80250c4d01fe04d80250cae007401a84e52a0e200c3b887f90c361f94068807f0dea019c75384cd0232025c16f862e804b026c012801b02ba1f9400e8213038e0ddc4d7919f040a053c0a68101054a04f406b80770a8500960528a2b003a00d43e982091142291c1718024814b007401a97a70143200c3de81ce804b007401a97a710061ef4272809b07e20af41d483c7005e035c0fe823d038209b200ec199003a29ec00e81990c56009452893a510821ef41e6803514860b8cbc64025803a0664315803514f61ccc0128a6d14860f444844025813605a405281c3033200745398a7b0e0a18ac44d803501d603b452182e307a202d42708423014200940b540a1a196455c03b9152804b066400e803511361c1404d8169014a070c07580ed016a138453d862b14860f4439995c5004a028401e8d89041201bc51440b5806a1cb4073811b03f200f408340a587c6026a00ec09b24460f1c0ae87e5033215a400d80a5093e1ccc05a80b7277648ec0d2923906ee121c00e848b06464efc41d87a90de20d2a05bc19924460f1c3f28035029e053446d865d121217aa05ac1990c86006c2b487e501a205741ce89972426025c91d888100ce12a4075865c814b026c00d85690332488c1e387e5006a029405a80b716521ccc1ce8997247622040a380eb024a24245fc40b78136029405a80b7073a0e54774861c816f026c05280b50ad2488c1e384dd247502d600d85690fca03440ae8199180e2cc41ce8997242648ec4408067012e03ac2548c00814b026c0cc922302ba08041c280a5180e1bd41f18d1b2e160e5c1788719094d029604d80a50332488c1e38385006a0bd43f280d107da1ecc3da87d9251a495c9af82330df214ac5de96ad072a48e42298bf9029a2342052c1992d6e3ba45cd409b816e031c04d8035014a15a406997a710061ef40e78a8f019e) (ReplayFast.packedGroup 6 0x2072c1c9000103860f1800081b7073400040d9835e0002026c04d00010326064800081af078400040d583a20002069c3330001033e1c0800080430084000402b80560002063d58d000102fe0918000817b0a2c00040bb9c16000205bc485000102d63bf8000816726dc00040b196f60002056c67b000102a60a98000814f051400040a582760002050c56b0001027e7b2800081371ab40004097826e0002047c1290001022e0938000810f531c000408596b20002040d643000101fe08f800080f727640004079823a000203bc117000101d64fd800080e755640004071a64a0002037c56f000101aea70800080d34cd4000406595de0002030c11500010166a80800080af0be4000405385e60002028c2fb0001012e16d8000808f19e400040418cee000201ec65b000100ee8fd8000806f137c000403589c60002019c6af000100961708000803b0b94000401985ce000200ac0150001005e3598000801b0d3c000400b814e0002003c4e70003002c37780070002156c97d87f924ae4894003800100161bbc92380170cad000600b81990c86000400380170332190c0a580190016589c00680350b5607e40aa842300b5006600b81990032190c000c0070aae005c0cc800d0002019c35c800b0dde00d4c4987e90fda1f343ad882309161c148ea80ed01d64eb405a852d02e9006600b81990032190a006c0170332127c0cc801d002e197401a92630019007600b81990cba00d400385ab02aa127c0c985ea801b00342f54019802e0664000806700161bbc00385ab034a05549a2400d81de122a000c0030332005c24f8007006a190c0ec87e30fb20004036811b0cba02ec2f540018016066400087190e2a005c003864303b21fb43ad87e301ee208c698848b07121b8c10482590bd65dc4383800c8003005c0cc80070c8607643f187d9093e00d42f580bb0cba046c270806d0846364c0008d8e8017001c00b8199001605bc0c380170332002c321800703b21f8c07b85eb24c6003600b8199000e00d42d5815516a2127a005c01d0016001c01a806d0ab6005c97d87fb247a4e0c9eb86528017001c01a801d00da05bc00582b305aa01d404f803280170074003816f006a002c01980370359002e003816f006a005c00e84e1054a03f4036855b25f6200c3b8800b021234a40598d2d01720afc089400b806a0074270800702de002c15280fd038e066401a801709c2001c0b782a5039601b406a80d7073e03ec02c805302420b0c2bd851b02da06a2005c01d0016006401a84e1054a0034003816f006a06b410481990396035c1cf80fb01da475200cc007006a0074005800d00da06642708d37000203e4085400b803a0034003803500da05bc00581ad05a50036003803500da13842ad92fb10061dc405e80190225002e0038035003a01b416982090016001c01a801d00da13842ad92fb0ff648f43e5816f08aa13bc0a38045007205dc1a989a500a1002e01a800702de0074006802503b6002c07d4037800e05bc01d8034804b001c01a801d00da0664270816f0396364c01b802520b200ee02b822f046e03ec01c876a806f001c01a806d09c2364c0b780bd013e3922012c199006a00740e58201068a005c27080070ab64bec3fd87cb0fee1f6410490df006e4b9c0128686806f001c01a806d002e1a140f685fd0ead00ce0038035003a01b41be403180e6011c342401d803a00c40be8033000e156c01a8017006e1a141a898a30cca475432f4037800e156c01a801725f61fe430d8cb500c900ce00b80070ab64bec3fc861b03b2195a018c0310e0a05f400b80070ab64bec3fc861b0332076406d403181ce07c4395837703e205f401a80d1098e001c2ad92fb0ff2186c3e887f70fb200c42c69357005e10d429695f1004d00c6003801703b21a6a012c017000e156c01a98a30cbe437c16f81390cd5007605f8034803303448ea4017802e001c01a801929221fdc401928d0f7a4e94c5e87aa8033005c003923f000e066401a8b9b0a2a301a00bc007006a06641c3801700320074603873315da0094594838b07a22e6a012c199006a0e4c1049765062900763828007070e00d40cc8557272a61dcbdd814b0dea01ac598815506860e4c57183232615006601a800729221fe430d81d909ca495c95182e305ea0bbc16a932d078e156c1c3801b173e4894475827b0dde196400c804523aa03845808705033200d41c980cf0b8e0dec39588db0396039a00cca8907260dd200bc017000e06645de98771789005e003803529224a8c3fc82e30c3607645be4013818a2304008c5170185001e00b8019006a00c40d6809b0036001c0fc803d0132002e008801307a9001e04d8017003200c40198035035a007427280070132002c01d84d9004a18540c04025806e4f5401d80e70b2e00d40b487050a9e04b402583530d3a070a003c01b0032026c003801100a622f41f1801b0022001c04d801900a622f40188025003a06cc0634033806a00e4a2a80988063026c3f280d1003a00640338017006a139401a85a110061dc408981190172008e16a800e8033007404d80190ad24eec8d093cd028e01741bb8213003a066401a81d726a2036a00cc003002e006401186b1001e026c06280cd018e1fca011c01d001e02e404d80350006001406280cd110e22fc27280d12f9e)) (q (ReplayFast.packedGroup 6 0x16242c9803b23c201441eb800d0542000e45280d48003000c0068001093e229406685891702131c0f581a901c614fc0df801b0012001c2898095096622fa004c0030002127c0718627007a1cc42d68656800f000c0068001093e229405c85890352038c29f803d037e164c472848109321f5c3b880810999000e00384150cb2166401a80010022000c00986572a0e200c3fe87711036008c00a80210b72191c135833f0012184408180df002e18bc16a8057004a066c01880d70d0e626ca2287ff003e0efa004c001002a039c0048067001e04b406c80a301a2046400c84cc8043166400a8089004213ba011c599006a000400880130cae000c00380151dda458428c917701121914324917505ae02b2009c003000e105432c80350002108401786572a0e1fe403587d109961a1a001c007082a00d42cc8013005e000a009c5990002195c21180150941004600384150022066c0a386590b3200d40008015001e579c32b950725fe1ff407380091036184406f8023002d00460088001000e196420a8147099a166400080c70ffa206c40187710ff2186c289803500f60214059868700ce184404781ef286e195a008c147000e1964000802d008a0f8c35584cd00f61a1c02e86270e163222003c599002a00f47cb4003832e004a000c007006e00440168027002a003c00191a107ca000400d856927a206540c6872902be179c440976d01821712001c0030b8218ac27b8d75251e01a2013c011005a001c01b800301c606fc2e0803d09ee012c023803325ae01a2008c007006e000c00880e30b8200f43998047003200cc02088170dfe4a34314806524c613da008c007006e00540728300800f001c02c80ad0022091400a8f988023000c00880e30b8201d43404011802a009a003c011002a001c2638133007e00ac0b092e92ae21c1408697a10e4d00ae01f803900561724021883f2556541c30240438dfe4aec9af98af0a3501065138072807f000c2e0862b0057011c00c80b7017e05ec40b40078022005439680e7000600ac0f7816500d600fc0038035012618aa01fc03d22e500ae06f8611002a00fc01a802b001e00c2015c0c90056437a01fc0030c5617ac05380470e66026c40b928d00ca1d1cc5785aa80273c640b885b70bd217bc0ef8061002a03ba004c09d0a6e02449cb40038012165c01680d50b122e0454b88a5007e02e4931804124c2010c0018011014a016400981eb005e22fc458949901e607cc0f380a90056330c0464013882a198c029804d21d1000e004802d01aa229405c9263008601042cb816f002606f4b9b85410a9a059c02780030185010e35d80b50d51004e2c48b81152e229400d802d01b603b401f80ab036212dc02283c70186004c28b86f909661cc43a2803d21f1010606a80090b122e0429d85a5037a03542c48b810012229401680ab0086022c54b816f24c2157c06d806d01da032c6cd8d8f008e108c3024039891617ac00c9855008e01e2013c00701b2029402c91748013009c00480d5048a001c01e80390cca027c34240398e66091424180b10f9e00e40754009804e00dc00480e10549002601385891702036c004403981722292013c02701aa0044111803d0a6602f43e48839032214ac05d851a8063039c099815700d601c2013c02700220352013c0d50b122e040cf8027006e021a013c58902aa108c284805a802301f40314009801a06fa000c1c70e22071c390801b038e00340208049002214fc00080910e3e015454b8009009e00e411d40098036071c018800d00820124008871f0122000402a8a97005e00240858026801300bc00480cd114900262c4853f00a202440d581510282017c041807d01d261ec00481e90b0a01bc19b82a7075500262c480090355020e02880db320212d4004c0770011015629f801b01ca0364047872d00aa153c01c81a5018603340a1809904861a2201cc03931d1004600080e30ad21c7c07280108093071c00681bf002901060e3935b0029004606c808f0e5a020c0c285d90022153a018c1c7002a038c2c48031005a088c06e80410c4e1a1c32b814b019d0106071803d00921a0402082a90ca90126399803d0b5a01241c980970cbe495433240978e6602843294049807a1a6c318804101a500c60e380490b12038c9ad809700fa547401880ad00b2399a04bc007007a06ac05c82dd0cae1954043c5330c0a01b4043404f80aa013c065817880931c4439080e3114a2a5c01f935b0a7e63a402486e4812b056c3724049a89e515402440918e32071a047c0e501e102262f6803a808700bc02181b0801f0a940478067005a04bc00781a5012a02440448147114a05ac04b8f83084619547de8532812f190c21184a0811f066c095841505a1017e00681bf005201441e04029837e03242c4802900be023c00482a10355023e00d8097011e16240d483930b99025e2c488a503d62e040668277117d023e04780970036229414c80af0c1a05fc1f2838e815f025c057876b2eda0bf2057c0c5019a023c02c80970036162407185930b9a0c0c29f8b81027e12c44658373075e239202fc289114900a602f824b046a0934057858901c600a420140af815e497a03cd2d700e501ae2f7807900d60b5a078c0d9005e1cb4013400183ea0002077c0f100010026004800080bf017c00040eba80e) (q (ReplayFast.packedGroup 1 0x3540068028800700f4136807f0006191400540038002001c2f785f1001a0124028800300ee0a540028f3b1e463d0c77d82250389001e024800101aa) (ReplayFast.packedGroup 0 0x80d50006001400e8a12800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34142 : (runProg 6 (evenMask 217) (s34142,get4 s34142 0) p34142).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3910 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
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
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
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
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h38 h62 h64 h78 h80 h87 h90 h93 h102 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s34142 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,Z7470,(R u1 Z3 1)⟩,⟨Z989,(R (R Z4893 u106 106) u127 127),Z989,Z989⟩,⟨Z1662,(R Z5846 u127 127),Z1662,Z1662⟩,⟨(R u113 Z2602 113),Z6963,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z175,Z4054,Z7589,Z175⟩,⟨Z1111,(R Z5194 u87 87),Z1111,Z1111⟩,⟨Z1890,(R (R Z6286 u16 16) u80 80),Z1890,Z1890⟩,⟨Z2804,Z7149,Z2804,Z2804⟩⟩,⟨⟨Z357,(R (R Z4400 u87 87) u106 106),(R Z7703 u30 30),Z357⟩,⟨Z1226,(R (R Z5334 u87 87) u106 106),Z1226,Z1226⟩,⟨Z2094,(R Z6688 u64 64),Z2094,Z2094⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R (R Z7298 u16 16) u30 30) u80 80),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z593,Z4735,(R Z7850 u64 64),Z593⟩,⟨Z1419,(R Z5528 u87 87),Z1419,Z1419⟩,⟨(R u109 Z2322 109),(R Z6852 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3464,(R (R Z7379 u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7506,(R u65 Z32 65)⟩,⟨Z1005,Z4940,Z1005,Z1005⟩,⟨Z1731,(R Z6026 u64 64),Z1731,Z1731⟩,⟨Z2660,Z6982,Z2660,Z2660⟩⟩,⟨⟨Z192,(R Z4118 u127 127),Z7628,Z192⟩,⟨Z1137,(R Z5221 u127 127),Z1137,Z1137⟩,⟨Z2009,Z6334,Z2009,Z2009⟩,⟨Z2850,Z7189,Z2850,Z2850⟩⟩,⟨⟨Z383,Z4496,Z7757,Z383⟩,⟨Z1253,(R Z5384 u106 106),Z1253,Z1253⟩,⟨(R Z2180 u46 46),(R Z6747 u64 64),(R Z2180 u46 46),(R Z2180 u46 46)⟩,⟨(R u124 Z3097 124),(R (R (R Z7319 u16 16) u64 64) u80 80),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z716 78),Z4780,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u93 Z1493 93),(R Z5577 u87 87),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R Z6892 u30 30),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3545,(R Z7402 u30 30),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,(R Z7533 u30 30),(R u65 Z67 65)⟩,⟨Z1028,(R (R Z4973 u87 87) u106 106),Z1028,Z1028⟩,⟨(R u107 Z1828 107),Z6078,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2688 49),Z7012,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u78 Z275 78),(R Z4252 u127 127),(R Z7654 u30 30),(R u78 Z275 78)⟩,⟨Z1155,Z5270,Z1155,Z1155⟩,⟨Z2046,Z6478,Z2046,Z2046⟩,⟨Z2875,Z7228,Z2875,Z2875⟩⟩,⟨⟨(R u65 Z440 65),(R Z4586 u127 127),(R Z7784 u30 30),(R u65 Z440 65)⟩,⟨(R u26 Z1327 26),(R (R Z5430 u87 87) u127 127),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u107 Z2234 107),Z6779,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3229,(R (R Z7339 u16 16) u80 80),Z3229,Z3229⟩⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z4808,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R u93 (R u78 Z1548 78) 93),(R (R Z5697 u106 106) u127 127),(R u93 (R u78 Z1548 78) 93),(R u93 (R u78 Z1548 78) 93)⟩,⟨(R u113 Z2511 113),(R (R Z6921 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3632,Z7424,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4010,(R Z7563 u64 64),(R u65 Z128 65)⟩,⟨(R Z1063 u29 29),(R Z5020 u127 127),(R Z1063 u29 29),(R Z1063 u29 29)⟩,⟨Z1870,(R (R Z6244 u16 16) u80 80),Z1870,Z1870⟩,⟨(R u62 (R u38 Z2751 38) 62),(R (R (R Z7059 u16 16) u30 30) u80 80),(R u62 (R u38 Z2751 38) 62),(R u62 (R u38 Z2751 38) 62)⟩⟩,⟨⟨Z328,Z4330,Z7678,Z328⟩,⟨Z1208,Z5303,Z1208,Z1208⟩,⟨(R u38 Z2062 38),(R Z6588 u30 30),(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2891,(R Z7263 u30 30),Z2891,Z2891⟩⟩,⟨⟨(R u107 Z548 107),(R Z4673 u106 106),(R Z7822 u64 64),(R u107 Z548 107)⟩,⟨Z1394,(R Z5480 u127 127),Z1394,Z1394⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6820 u30 30),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨Z3372,(R (R Z7360 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R Z931 u90 90),Z4859,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1604,Z5779,Z1604,Z1604⟩,⟨(R u49 Z2529 49),Z6941,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3686,Z7445,Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3793,Z7477,(R u65 Z20 65)⟩,⟨Z993,Z4921,Z993,Z993⟩,⟨(R Z1672 u80 80),(R (R Z5859 u106 106) u127 127),(R Z1672 u80 80),(R Z1672 u80 80)⟩,⟨(R u113 Z2612 113),Z6967,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z179,(R Z4065 u87 87),Z7595,Z179⟩,⟨Z1124,(R Z5202 u106 106),Z1124,Z1124⟩,⟨(R Z1939 u102 102),Z6304,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2834 u127 127),(R Z7171 u64 64),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨Z365,(R Z4406 u87 87),Z7714,Z365⟩,⟨Z1241,Z5353,Z1241,Z1241⟩,⟨(R Z2098 u102 102),(R Z6700 u64 64),(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨(R u124 Z3079 124),(R (R Z7302 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z606,Z4741,Z606,Z606⟩,⟨(R u26 Z1427 26),(R (R Z5545 u87 87) u106 106),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6857,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3489,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R Z7511 u64 64),(R u1 Z37 1)⟩,⟨Z1009,Z4947,Z1009,Z1009⟩,⟨Z1773,(R (R Z6040 u16 16) u80 80),Z1773,Z1773⟩,⟨(R u124 Z2665 124),Z6993,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4198 u87 87),(R Z7634 u30 30),(R u1 Z206 1)⟩,⟨Z1141,(R (R Z5229 u87 87) u106 106),Z1141,Z1141⟩,⟨Z2018,(R Z6348 u64 64),Z2018,Z2018⟩,⟨Z2859,(R Z7193 u30 30),Z2859,Z2859⟩⟩,⟨⟨Z391,(R Z4512 u127 127),(R Z7765 u64 64),Z391⟩,⟨(R u93 Z1292 93),(R Z5403 u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u43 Z2221 43),(R (R Z6765 u16 16) u80 80),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u124 Z3101 124),(R (R Z7325 u16 16) u80 80),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z4787,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u93 Z1499 93),Z5665,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R Z2483 u80 80),Z6904,(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3575,Z7411,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3975,(R (R Z7538 u30 30) u64 64),(R u65 Z71 65)⟩,⟨Z1032,Z4992,Z1032,Z1032⟩,⟨Z1849,Z6094,Z1849,Z1849⟩,⟨(R u113 Z2713 113),(R Z7026 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z285,Z4266,(R (R Z7659 u30 30) u64 64),Z285⟩,⟨Z1161,(R Z5276 u127 127),Z1161,Z1161⟩,⟨(R u38 Z2050 38),Z6496,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨Z2879,Z7236,Z2879,Z2879⟩⟩,⟨⟨(R u26 Z469 26),(R Z4598 u106 106),(R (R Z7790 u30 30) u64 64),(R u26 Z469 26)⟩,⟨Z1365,Z5449,Z1365,Z1365⟩,⟨(R u107 Z2238 107),Z6786,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z3236 u64 64),(R (R Z7343 u16 16) u80 80),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4816 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,Z5754,Z1577,Z1577⟩,⟨(R u113 Z2515 113),(R (R Z6926 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3653,Z7429,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z156,Z4016,(R Z7569 u30 30),Z156⟩,⟨(R u93 Z1076 93),Z5025,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1876,(R (R Z6252 u16 16) u80 80),Z1876,Z1876⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7073 u30 30),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z335,Z4350,Z7682,Z335⟩,⟨Z1212,Z5315,Z1212,Z1212⟩,⟨Z2066,Z6614,Z2066,Z2066⟩,⟨(R u113 Z2928 113),Z7276,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4677 u106 106),(R Z7831 u64 64),(R u107 Z557 107)⟩,⟨Z1404,(R Z5493 u127 127),Z1404,Z1404⟩,⟨(R u124 (R u107 Z2278 107) 124),Z6825,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨Z3393,(R (R (R Z7364 u16 16) u30 30) u80 80),Z3393,Z3393⟩⟩,⟨⟨Z936,Z4864,Z936,Z936⟩,⟨Z1630,Z5797,Z1630,Z1630⟩,⟨(R u113 Z2551 113),(R Z6945 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3712,Z7451,Z3712,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,Z7484,(R u65 Z24 65)⟩,⟨Z997,Z4927,Z997,Z997⟩,⟨(R Z1677 u80 80),(R (R Z5968 u16 16) u80 80),(R Z1677 u80 80),(R Z1677 u80 80)⟩,⟨Z2628,Z6971,Z2628,Z2628⟩⟩,⟨⟨Z184,Z4076,(R Z7601 u30 30),Z184⟩,⟨Z1128,(R Z5208 u87 87),Z1128,Z1128⟩,⟨(R u38 Z1959 38),Z6312,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨(R (R Z2838 u87 87) u127 127),(R (R Z7177 u16 16) u80 80),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z374 u16 16),Z4474,(R Z7735 u30 30),(R Z374 u16 16)⟩,⟨Z1245,Z5358,Z1245,Z1245⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6719,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u124 Z3085 124),(R (R Z7307 u16 16) u80 80),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4750 u127 127),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1447,(R Z5552 u87 87),Z1447,Z1447⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6869,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3505,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,Z7523,(R u1 Z41 1)⟩,⟨Z1019,(R Z4960 u106 106),Z1019,Z1019⟩,⟨(R Z1781 u106 106),Z6054,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2670,Z6999,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z232 65),Z4214,(R Z7643 u30 30),(R u65 Z232 65)⟩,⟨Z1145,Z5248,Z1145,Z1145⟩,⟨Z2025,Z6412,Z2025,Z2025⟩,⟨(R Z2865 u64 64),Z7211,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z400 u80 80),(R Z4566 u106 106),(R (R Z7775 u30 30) u64 64),(R Z400 u80 80)⟩,⟨(R u26 Z1310 26),(R Z5411 u127 127),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u43 Z2225 43),(R (R Z6769 u16 16) u80 80),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3105,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z736,Z4794,Z736,Z736⟩,⟨(R u93 Z1507 93),(R Z5671 u127 127),(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u49 Z2493 49),(R Z6908 u30 30),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3613,Z7415,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3989,Z7548,(R u1 Z100 1)⟩,⟨Z1037,Z4997,Z1037,Z1037⟩,⟨Z1858,(R Z6166 u64 64),Z1858,Z1858⟩,⟨(R u113 Z2720 113),Z7032,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z300,Z4288,(R Z7666 u64 64),Z300⟩,⟨Z1169,Z5281,Z1169,Z1169⟩,⟨Z2054,Z6526,Z2054,Z2054⟩,⟨Z2883,Z7244,Z2883,Z2883⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4608,(R (R Z7796 u30 30) u64 64),(R (R Z509 u90 90) u106 106)⟩,⟨Z1385,Z5466,Z1385,Z1385⟩,⟨Z2242,Z6796,Z2242,Z2242⟩,⟨(R u124 Z3309 124),(R (R Z7349 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4825 u87 87) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1581,(R Z5760 u127 127),Z1581,Z1581⟩,⟨(R u113 Z2519 113),(R (R (R Z6931 u16 16) u64 64) u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3672,Z7434,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z161,Z4031,Z7574,Z161⟩,⟨Z1096,(R Z5041 u127 127),Z1096,Z1096⟩,⟨Z1881,(R (R Z6262 u16 16) u80 80),Z1881,Z1881⟩,⟨(R (R Z2785 u102 102) u126 126),Z7099,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z348,Z4356,(R Z7688 u30 30),Z348⟩,⟨Z1216,(R Z5321 u106 106),Z1216,Z1216⟩,⟨Z2080,Z6630,Z2080,Z2080⟩,⟨(R u62 (R u26 Z2953 26) 62),Z7288,(R u62 (R u26 Z2953 26) 62),(R u62 (R u26 Z2953 26) 62)⟩⟩,⟨⟨Z573,(R (R Z4692 u106 106) u127 127),Z7837,Z573⟩,⟨Z1410,Z5499,Z1410,Z1410⟩,⟨(R u45 Z2309 45),(R Z6839 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3399,(R (R (R Z7368 u16 16) u30 30) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z960,Z4871,Z960,Z960⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5806 u106 106) u127 127),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2555 113),(R Z6950 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3719,(R Z7456 u30 30),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3827,(R Z7492 u30 30),(R u65 Z28 65)⟩,⟨Z1001,Z4933,Z1001,Z1001⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5984,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R Z2652 u60 60),Z6977,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z188,Z4096,Z7614,Z188⟩,⟨Z1133,Z5215,Z1133,Z1133⟩,⟨(R (R u38 Z1967 38) u46 46),Z6326,(R (R u38 Z1967 38) u46 46),(R (R u38 Z1967 38) u46 46)⟩,⟨Z2843,(R (R Z7183 u16 16) u80 80),Z2843,Z2843⟩⟩,⟨⟨(R Z378 u16 16),Z4488,(R (R Z7740 u30 30) u64 64),(R Z378 u16 16)⟩,⟨(R Z1249 u87 87),(R Z5376 u106 106),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2175,Z6727,Z2175,Z2175⟩,⟨(R u124 Z3091 124),(R (R Z7314 u16 16) u80 80),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u45 Z631 45),Z4772,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u124 Z1457 124),(R (R Z5571 u87 87) u127 127),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2435,(R Z6880 u64 64),Z2435,Z2435⟩,⟨Z3524,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7529,(R u65 Z63 65)⟩,⟨Z1024,(R Z4967 u87 87),Z1024,Z1024⟩,⟨(R u107 Z1815 107),Z6070,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u124 Z2674 124),(R Z7005 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z247,Z4236,Z7648,Z247⟩,⟨Z1150,Z5253,Z1150,Z1150⟩,⟨Z2032,(R Z6460 u30 30),Z2032,Z2032⟩,⟨Z2870,Z7223,Z2870,Z2870⟩⟩,⟨⟨(R Z404 u80 80),Z4573,(R Z7779 u30 30),(R Z404 u80 80)⟩,⟨(R u26 Z1317 26),(R Z5424 u87 87),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u107 Z2229 107),(R (R Z6774 u16 16) u80 80),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R Z7335 u16 16) u80 80),(R (R u62 (R Z3179 u46 46) 62) u64 64),(R (R u62 (R Z3179 u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4801,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u93 (R Z1516 u77 77) 93),(R Z5679 u127 127),(R u93 (R Z1516 u77 77) 93),(R u93 (R Z1516 u77 77) 93)⟩,⟨(R u113 Z2507 113),(R (R Z6917 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3617,Z7420,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4001,(R Z7556 u64 64),(R u65 Z118 65)⟩,⟨Z1041,Z5014,Z1041,Z1041⟩,⟨Z1863,Z6218,Z1863,Z1863⟩,⟨Z2734,(R (R Z7053 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z315,Z4299,Z7674,Z315⟩,⟨Z1204,(R Z5297 u127 127),Z1204,Z1204⟩,⟨Z2058,Z6562,Z2058,Z2058⟩,⟨Z2887,Z7253,Z2887,Z2887⟩⟩,⟨⟨(R u43 Z531 43),Z4656,Z7812,(R u43 Z531 43)⟩,⟨Z1390,(R Z5472 u127 127),Z1390,Z1390⟩,⟨(R u43 Z2247 43),Z6806,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3337,(R (R Z7354 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z906,(R Z4843 u106 106),Z906,Z906⟩,⟨Z1591,(R Z5773 u127 127),Z1591,Z1591⟩,⟨(R u49 Z2524 49),Z6936,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3680,Z7440,Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z167,Z4036,(R Z7579 u30 30),Z167⟩,⟨Z1102,Z5047,Z1102,Z1102⟩,⟨Z1886,(R (R Z6274 u16 16) u80 80),Z1886,Z1886⟩,⟨Z2796,(R Z7138 u30 30),Z2796,Z2796⟩⟩,⟨⟨(R Z352 u87 87),(R Z4376 u87 87),(R Z7696 u64 64),(R Z352 u87 87)⟩,⟨Z1220,(R Z5328 u87 87),Z1220,Z1220⟩,⟨Z2084,Z6658,Z2084,Z2084⟩,⟨Z2999,(R (R Z7294 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨(R Z588 u16 16),(R Z4708 u127 127),Z7843,(R Z588 u16 16)⟩,⟨(R u26 Z1414 26),(R Z5523 u87 87),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨(R u109 Z2314 109),(R Z6848 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3439,(R (R Z7375 u16 16) u80 80),Z3439,Z3439⟩⟩,⟨⟨(R Z984 u87 87),Z4884,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1655,(R Z5838 u106 106),Z1655,Z1655⟩,⟨Z2575,Z6959,Z2575,Z2575⟩,⟨Z3759,(R (R Z7460 u30 30) u64 64),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3764,(R Z7473 u64 64),(R u1 Z8 1)⟩,⟨Z990,Z4894,Z990,Z990⟩,⟨Z1664,(R Z5849 u127 127),Z1664,Z1664⟩,⟨(R u113 Z2603 113),Z6964,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z176,Z4055,Z7590,Z176⟩,⟨Z1114,Z5196,Z1114,Z1114⟩,⟨(R u45 (R u38 Z1892 38) 45),(R (R Z6288 u16 16) u80 80),(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2807,Z7160,Z2807,Z2807⟩⟩,⟨⟨Z359,(R Z4401 u87 87),(R (R Z7704 u30 30) u64 64),Z359⟩,⟨Z1238,(R Z5335 u87 87),Z1238,Z1238⟩,⟨Z2095,Z6690,Z2095,Z2095⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7299 u16 16) u80 80),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z594,Z4736,(R Z7851 u64 64),Z594⟩,⟨Z1421,(R (R Z5531 u87 87) u127 127),Z1421,Z1421⟩,⟨(R u109 Z2323 109),(R Z6853 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3465,(R (R (R Z7382 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,Z7507,(R u65 Z34 65)⟩,⟨Z1006,Z4942,Z1006,Z1006⟩,⟨(R u38 Z1742 38),(R Z6028 u64 64),(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u124 Z2662 124),Z6988,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z193,(R Z4120 u127 127),(R Z7629 u64 64),Z193⟩,⟨Z1138,(R Z5223 u87 87),Z1138,Z1138⟩,⟨Z2012,Z6342,Z2012,Z2012⟩,⟨Z2852,Z7190,Z2852,Z2852⟩⟩,⟨⟨Z385,Z4498,Z7759,Z385⟩,⟨Z1254,Z5385,Z1254,Z1254⟩,⟨(R u43 Z2212 43),Z6760,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 Z3098 124),(R (R Z7320 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4783 u127 127),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u93 Z1494 93),(R (R Z5580 u87 87) u127 127),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2475,(R Z6900 u64 64),Z2475,Z2475⟩,⟨Z3569,Z7405,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R Z7534 u30 30),(R u65 Z68 65)⟩,⟨Z1029,(R Z4974 u87 87),Z1029,Z1029⟩,⟨Z1833,Z6082,Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R Z7015 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z276,Z4254,(R Z7655 u30 30),Z276⟩,⟨Z1158,(R Z5271 u106 106),Z1158,Z1158⟩,⟨Z2047,Z6482,Z2047,Z2047⟩,⟨Z2876,(R Z7229 u30 30),Z2876,Z2876⟩⟩,⟨⟨(R u65 Z446 65),(R Z4588 u127 127),(R (R Z7786 u30 30) u64 64),(R u65 Z446 65)⟩,⟨(R (R u26 Z1330 26) u30 30),Z5444,(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨(R u107 Z2235 107),Z6781,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3232 u64 64),(R (R Z7340 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z776 u77 77),Z4809,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u93 (R u78 Z1553 78) 93),Z5698,(R u93 (R u78 Z1553 78) 93),(R u93 (R u78 Z1553 78) 93)⟩,⟨(R u113 Z2512 113),(R (R Z6922 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3633,(R Z7425 u30 30),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4011,(R Z7565 u64 64),(R u65 Z130 65)⟩,⟨(R Z1064 u29 29),Z5022,(R Z1064 u29 29),(R Z1064 u29 29)⟩,⟨Z1873,(R (R Z6246 u16 16) u80 80),Z1873,Z1873⟩,⟨(R u62 (R u38 Z2754 38) 62),(R (R Z7062 u16 16) u80 80),(R u62 (R u38 Z2754 38) 62),(R u62 (R u38 Z2754 38) 62)⟩⟩,⟨⟨Z330,Z4332,Z7679,Z330⟩,⟨Z1209,(R Z5306 u127 127),Z1209,Z1209⟩,⟨(R u38 Z2063 38),(R Z6596 u30 30),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨Z2892,Z7268,Z2892,Z2892⟩⟩,⟨⟨(R u107 Z551 107),(R Z4674 u106 106),Z7823,(R u107 Z551 107)⟩,⟨Z1395,(R Z5488 u106 106),Z1395,Z1395⟩,⟨(R u107 Z2275 107),Z6822,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3373,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z932,Z4861,Z932,Z932⟩,⟨(R u93 Z1610 93),(R Z5782 u127 127),(R u93 Z1610 93),(R u93 Z1610 93)⟩,⟨(R u49 Z2532 49),Z6942,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3707,Z7447,Z3707,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,Z7479,(R u65 Z21 65)⟩,⟨Z994,Z4922,Z994,Z994⟩,⟨Z1673,(R Z5865 u127 127),Z1673,Z1673⟩,⟨(R u113 Z2613 113),Z6968,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z181,(R Z4067 u87 87),(R Z7598 u30 30),Z181⟩,⟨Z1125,Z5203,Z1125,Z1125⟩,⟨(R u38 Z1949 38),Z6306,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R (R Z2835 u87 87) u127 127),(R (R Z7173 u16 16) u80 80),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨Z366,(R Z4408 u87 87),Z7723,Z366⟩,⟨Z1242,Z5354,Z1242,Z1242⟩,⟨(R Z2099 u102 102),(R (R Z6715 u16 16) u80 80),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R u124 Z3080 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z607,(R Z4745 u106 106),Z607,Z607⟩,⟨Z1430,(R Z5546 u87 87),Z1430,Z1430⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6863,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3496,(R (R Z7388 u16 16) u80 80),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R Z7513 u30 30),(R u1 Z38 1)⟩,⟨Z1016,(R Z4951 u127 127),Z1016,Z1016⟩,⟨(R (R Z1778 u102 102) u106 106),Z6042,(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2666,Z6994,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z221 65),(R Z4200 u87 87),Z7637,(R u65 Z221 65)⟩,⟨Z1142,(R Z5230 u87 87),Z1142,Z1142⟩,⟨Z2020,Z6356,Z2020,Z2020⟩,⟨(R Z2861 u64 64),Z7198,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z392,Z4554,(R Z7768 u64 64),Z392⟩,⟨(R u93 Z1293 93),(R Z5404 u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u43 Z2222 43),(R (R Z6766 u16 16) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z3102 124),(R (R Z7328 u16 16) u80 80),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z4789,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨(R u93 Z1501 93),(R Z5666 u106 106),(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R Z2484 u80 80),Z6905,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3577,Z7412,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z88,Z3976,Z7539,Z88⟩,⟨Z1033,Z4993,Z1033,Z1033⟩,⟨Z1850,(R Z6098 u64 64),Z1850,Z1850⟩,⟨(R u113 Z2714 113),Z7027,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u78 Z287 78),Z4274,Z7660,(R u78 Z287 78)⟩,⟨Z1164,Z5278,Z1164,Z1164⟩,⟨(R u38 Z2051 38),(R Z6500 u30 30),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨Z2880,(R Z7237 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u26 Z475 26),(R Z4600 u106 106),(R Z7792 u30 30),(R u26 Z475 26)⟩,⟨Z1381,Z5450,Z1381,Z1381⟩,⟨(R u107 Z2239 107),Z6788,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3237,(R (R (R Z7344 u16 16) u30 30) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4820 u87 87) u106 106),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,(R Z5755 u106 106),Z1578,Z1578⟩,⟨(R u113 Z2516 113),(R (R Z6927 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3654,Z7430,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z158,Z4023,Z7570,Z158⟩,⟨(R u93 Z1077 93),(R Z5028 u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1878,(R (R Z6256 u16 16) u80 80),Z1878,Z1878⟩,⟨(R Z2782 u126 126),(R Z7081 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z341,Z4352,Z7683,Z341⟩,⟨Z1213,Z5317,Z1213,Z1213⟩,⟨Z2067,Z6616,Z2067,Z2067⟩,⟨(R u113 Z2934 113),(R Z7277 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4679 u106 106),Z7833,(R u107 Z558 107)⟩,⟨Z1407,(R Z5494 u106 106),Z1407,Z1407⟩,⟨(R u45 Z2306 45),Z6827,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3394,(R (R (R Z7365 u16 16) u30 30) u80 80),Z3394,Z3394⟩⟩,⟨⟨Z941,(R Z4867 u127 127),Z941,Z941⟩,⟨(R (R Z1646 u16 16) u30 30),Z5798,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2552 113),Z6946,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3713,(R Z7452 u64 64),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3820,(R Z7485 u64 64),(R u65 Z25 65)⟩,⟨Z998,Z4930,Z998,Z998⟩,⟨Z1678,Z5970,Z1678,Z1678⟩,⟨Z2647,Z6972,Z2647,Z2647⟩⟩,⟨⟨Z185,Z4082,(R (R Z7604 u30 30) u64 64),Z185⟩,⟨Z1129,Z5210,Z1129,Z1129⟩,⟨(R u38 Z1962 38),(R Z6314 u30 30),(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R Z7178 u16 16) u80 80),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R Z375 u16 16),Z4476,(R Z7737 u30 30),(R Z375 u16 16)⟩,⟨Z1246,Z5359,Z1246,Z1246⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6721,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z3087 124),(R (R Z7308 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z615,Z4768,Z615,Z615⟩,⟨(R u124 Z1448 124),(R Z5554 u87 87),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6873 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3506,(R (R Z7392 u16 16) u80 80),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,Z7526,(R u1 Z44 1)⟩,⟨Z1021,Z4961,Z1021,Z1021⟩,⟨(R (R Z1782 u102 102) u106 106),Z6058,(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R u124 Z2671 124),(R Z7002 u30 30),(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u65 Z233 65),Z4216,Z7644,(R u65 Z233 65)⟩,⟨Z1146,Z5249,Z1146,Z1146⟩,⟨Z2026,(R Z6416 u30 30),Z2026,Z2026⟩,⟨(R Z2866 u64 64),Z7215,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R Z401 u80 80),(R Z4568 u106 106),(R Z7776 u30 30),(R Z401 u80 80)⟩,⟨(R u26 Z1311 26),(R Z5414 u127 127),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R u107 Z2226 107),(R (R (R Z6770 u16 16) u30 30) u80 80),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u45 Z3108 45) 62),(R (R Z7332 u16 16) u80 80),(R u62 (R u45 Z3108 45) 62),(R u62 (R u45 Z3108 45) 62)⟩⟩,⟨⟨(R Z746 u16 16),Z4795,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u93 Z1510 93),(R Z5674 u106 106),(R u93 Z1510 93),(R u93 Z1510 93)⟩,⟨(R u49 Z2497 49),Z6913,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3614,Z7417,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3991,Z7552,(R u65 Z115 65)⟩,⟨Z1038,Z4998,Z1038,Z1038⟩,⟨Z1859,(R Z6168 u64 64),Z1859,Z1859⟩,⟨(R u113 Z2725 113),(R Z7033 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z308,Z4294,Z7667,Z308⟩,⟨Z1173,(R Z5284 u127 127),Z1173,Z1173⟩,⟨Z2055,Z6528,Z2055,Z2055⟩,⟨Z2884,Z7246,Z2884,Z2884⟩⟩,⟨⟨Z512,(R Z4618 u127 127),Z7797,Z512⟩,⟨Z1387,(R Z5467 u106 106),Z1387,Z1387⟩,⟨(R u43 Z2243 43),(R Z6797 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7351 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4839,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1582,(R Z5768 u106 106),Z1582,Z1582⟩,⟨(R u113 Z2521 113),Z6933,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3675,(R Z7435 u30 30),Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z164,Z4032,Z7576,Z164⟩,⟨Z1098,(R Z5042 u106 106),Z1098,Z1098⟩,⟨Z1882,(R (R Z6266 u16 16) u80 80),Z1882,Z1882⟩,⟨(R (R Z2786 u102 102) u126 126),(R Z7109 u30 30),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨(R Z349 u87 87),(R Z4366 u127 127),Z7691,(R Z349 u87 87)⟩,⟨Z1217,Z5322,Z1217,Z1217⟩,⟨Z2081,Z6638,Z2081,Z2081⟩,⟨(R u62 (R u26 Z2964 26) 62),(R Z7289 u64 64),(R u62 (R u26 Z2964 26) 62),(R u62 (R u26 Z2964 26) 62)⟩⟩,⟨⟨Z579,Z4694,(R Z7839 u64 64),Z579⟩,⟨Z1411,(R Z5502 u127 127),Z1411,Z1411⟩,⟨(R u45 Z2310 45),Z6843,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3432,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z970,Z4872,Z970,Z970⟩,⟨(R (R Z1650 u16 16) u64 64),Z5807,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),Z6954,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3722,(R Z7457 u30 30),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3829,Z7502,(R u65 Z29 65)⟩,⟨Z1002,(R Z4936 u127 127),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6010,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R Z2653 u60 60),Z6978,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z189,Z4102,(R Z7617 u64 64),Z189⟩,⟨Z1134,(R Z5216 u106 106),Z1134,Z1134⟩,⟨(R (R u38 Z1969 38) u46 46),Z6328,(R (R u38 Z1969 38) u46 46),(R (R u38 Z1969 38) u46 46)⟩,⟨Z2844,(R (R Z7184 u16 16) u80 80),Z2844,Z2844⟩⟩,⟨⟨(R Z379 u16 16),(R Z4490 u106 106),Z7744,(R Z379 u16 16)⟩,⟨(R Z1250 u87 87),Z5377,(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R Z2176 u46 46),(R Z6730 u64 64),(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u124 Z3093 124),(R (R Z7315 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u45 Z633 45),Z4774,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u124 Z1458 124),(R (R Z5572 u87 87) u106 106),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R Z2456 u46 46) u64 64),(R Z6882 u64 64),(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨Z3525,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R Z7530 u64 64),(R u65 Z64 65)⟩,⟨Z1025,(R Z4969 u87 87),Z1025,Z1025⟩,⟨(R u107 Z1818 107),Z6072,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2677,(R Z7006 u30 30),Z2677,Z2677⟩⟩,⟨⟨(R u38 Z251 38),Z4238,Z7649,(R u38 Z251 38)⟩,⟨Z1152,Z5254,Z1152,Z1152⟩,⟨Z2041,Z6462,Z2041,Z2041⟩,⟨Z2872,Z7225,Z2872,Z2872⟩⟩,⟨⟨(R Z405 u80 80),Z4574,(R (R Z7781 u30 30) u64 64),(R Z405 u80 80)⟩,⟨(R u26 Z1321 26),(R (R Z5425 u87 87) u106 106),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u107 Z2230 107),(R (R Z6775 u16 16) u80 80),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64),(R (R Z7336 u16 16) u80 80),(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3181 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨Z750,Z4803,Z750,Z750⟩,⟨(R u93 (R Z1517 u77 77) 93),Z5689,(R u93 (R Z1517 u77 77) 93),(R u93 (R Z1517 u77 77) 93)⟩,⟨(R u113 Z2508 113),(R (R Z6918 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3618,Z7421,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4002,(R Z7560 u64 64),(R u65 Z125 65)⟩,⟨Z1042,(R Z5015 u106 106),Z1042,Z1042⟩,⟨Z1864,(R (R Z6234 u16 16) u80 80),Z1864,Z1864⟩,⟨(R u62 (R u38 Z2748 38) 62),(R (R Z7054 u16 16) u80 80),(R u62 (R u38 Z2748 38) 62),(R u62 (R u38 Z2748 38) 62)⟩⟩,⟨⟨Z318,(R Z4310 u127 127),Z7675,Z318⟩,⟨Z1205,(R Z5298 u106 106),Z1205,Z1205⟩,⟨Z2059,Z6564,Z2059,Z2059⟩,⟨Z2888,Z7255,Z2888,Z2888⟩⟩,⟨⟨(R u107 Z542 107),Z4657,Z7813,(R u107 Z542 107)⟩,⟨Z1391,Z5474,Z1391,Z1391⟩,⟨(R u43 Z2249 43),Z6808,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3339,(R (R Z7356 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z921,Z4844,Z921,Z921⟩,⟨Z1592,(R Z5774 u106 106),Z1592,Z1592⟩,⟨(R u49 Z2525 49),(R Z6937 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3682,Z7442,Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z172,(R Z4047 u127 127),Z7584,Z172⟩,⟨Z1105,(R Z5050 u127 127),Z1105,Z1105⟩,⟨Z1887,(R (R Z6278 u16 16) u80 80),Z1887,Z1887⟩,⟨Z2797,(R Z7140 u30 30),Z2797,Z2797⟩⟩,⟨⟨Z353,(R Z4382 u87 87),(R Z7699 u30 30),Z353⟩,⟨Z1221,(R Z5330 u87 87),Z1221,Z1221⟩,⟨Z2085,Z6674,Z2085,Z2085⟩,⟨(R u43 Z3011 43),(R (R Z7295 u16 16) u80 80),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z589,(R Z4718 u127 127),Z7844,Z589⟩,⟨(R u26 Z1415 26),(R Z5525 u87 87),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨(R u109 Z2315 109),(R Z6849 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3460,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3460,Z3460⟩⟩,⟨⟨(R Z985 u87 87),Z4885,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1656,(R Z5839 u106 106),Z1656,Z1656⟩,⟨(R u49 Z2576 49),Z6960,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3760,Z7464,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3767,Z7474,(R u1 Z18 1)⟩,⟨Z991,(R Z4897 u127 127),Z991,Z991⟩,⟨Z1666,(R Z5853 u106 106),Z1666,Z1666⟩,⟨(R u113 Z2604 113),Z6965,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z177,Z4056,Z7592,Z177⟩,⟨(R Z1121 u30 30),Z5198,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨(R u109 Z1930 109),Z6296,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2810,(R Z7166 u64 64),Z2810,Z2810⟩⟩,⟨⟨Z360,(R Z4403 u87 87),Z7708,Z360⟩,⟨Z1239,(R Z5336 u87 87),Z1239,Z1239⟩,⟨(R Z2096 u102 102),Z6694,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7300 u16 16) u80 80),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z599,(R Z4737 u87 87),Z599,Z599⟩,⟨(R u26 Z1424 26),(R Z5542 u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u109 Z2325 109),(R (R Z6855 u30 30) u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3467,(R (R Z7383 u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z7508,Z35⟩,⟨Z1007,Z4945,Z1007,Z1007⟩,⟨(R u38 Z1743 38),Z6034,(R u38 Z1743 38),(R u38 Z1743 38)⟩,⟨(R u124 Z2663 124),Z6990,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u1 Z195 1),Z4192,(R Z7632 u64 64),(R u1 Z195 1)⟩,⟨Z1139,(R Z5225 u87 87),Z1139,Z1139⟩,⟨Z2015,Z6344,Z2015,Z2015⟩,⟨Z2853,Z7191,Z2853,Z2853⟩⟩,⟨⟨Z386,Z4500,(R Z7762 u64 64),Z386⟩,⟨(R u26 Z1257 26),(R Z5389 u127 127),(R u26 Z1257 26),(R u26 Z1257 26)⟩,⟨(R u43 Z2213 43),(R Z6763 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3099 124),(R (R Z7321 u16 16) u80 80),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),Z4784,(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u93 Z1496 93),(R (R Z5583 u87 87) u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2478,(R (R Z6901 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3572,Z7406,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3910,(R Z7536 u30 30),(R u65 Z69 65)⟩,⟨Z1030,(R Z4975 u87 87),Z1030,Z1030⟩,⟨Z1837,Z6084,Z1837,Z1837⟩,⟨(R u113 Z2708 113),Z7018,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u78 Z281 78),Z4256,(R Z7656 u30 30),(R u78 Z281 78)⟩,⟨Z1159,Z5272,Z1159,Z1159⟩,⟨Z2048,Z6486,Z2048,Z2048⟩,⟨Z2877,Z7231,Z2877,Z2877⟩⟩,⟨⟨(R Z455 u77 77),Z4594,(R Z7787 u30 30),(R Z455 u77 77)⟩,⟨Z1360,Z5447,Z1360,Z1360⟩,⟨(R u107 Z2236 107),Z6783,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3234 u64 64),(R (R Z7341 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4812 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u78 Z1559 78),(R Z5701 u127 127),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2513 113),(R (R (R Z6923 u16 16) u30 30) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3641,Z7426,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,Z4012,Z7567,Z139⟩,⟨Z1065,(R Z5023 u106 106),Z1065,Z1065⟩,⟨Z1874,(R (R Z6248 u16 16) u80 80),Z1874,Z1874⟩,⟨Z2764,(R (R Z7064 u16 16) u80 80),Z2764,Z2764⟩⟩,⟨⟨Z331,(R Z4346 u106 106),Z7680,Z331⟩,⟨Z1210,(R Z5309 u127 127),Z1210,Z1210⟩,⟨(R u38 Z2064 38),(R (R Z6598 u30 30) u64 64),(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨Z2893,(R Z7271 u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z554 107),(R Z4675 u106 106),Z7827,(R u107 Z554 107)⟩,⟨Z1397,Z5489,Z1397,Z1397⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6823,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨Z3388,(R (R (R Z7362 u16 16) u30 30) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R Z933 u90 90),(R Z4862 u106 106),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5785 u127 127),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2549 113),Z6943,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3708,Z7448,Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3799,(R Z7482 u64 64),(R u65 Z22 65)⟩,⟨Z995,(R Z4923 u87 87),Z995,Z995⟩,⟨(R Z1674 u80 80),Z5954,(R Z1674 u80 80),(R Z1674 u80 80)⟩,⟨(R u113 Z2614 113),Z6969,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z182,(R Z4068 u87 87),(R Z7599 u30 30),Z182⟩,⟨Z1126,Z5204,Z1126,Z1126⟩,⟨(R u38 Z1955 38),Z6308,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R Z2836 u87 87),(R (R Z7175 u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z369,(R (R Z4418 u87 87) u127 127),Z7728,Z369⟩,⟨Z1243,Z5356,Z1243,Z1243⟩,⟨(R Z2101 u102 102),Z6717,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨(R u124 Z3082 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z612 u80 80),Z4746,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1445,(R Z5547 u87 87),Z1445,Z1445⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6865,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3498,(R (R Z7389 u16 16) u80 80),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,Z7518,(R u1 Z39 1)⟩,⟨Z1017,Z4956,Z1017,Z1017⟩,⟨(R (R Z1779 u102 102) u106 106),Z6046,(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R u124 Z2668 124),Z6996,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z226 65),Z4206,Z7639,(R u65 Z226 65)⟩,⟨Z1143,(R Z5231 u87 87),Z1143,Z1143⟩,⟨Z2021,Z6384,Z2021,Z2021⟩,⟨(R Z2862 u64 64),Z7200,(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z395,Z4556,(R Z7771 u30 30),Z395⟩,⟨(R Z1304 u90 90),(R (R Z5407 u106 106) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u43 Z2223 43),(R (R Z6767 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z3103 124),(R (R Z7329 u16 16) u80 80),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 (R Z722 u77 77) 78),Z4790,(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u93 Z1503 93),Z5667,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R Z2486 u80 80),Z6906,(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3578,Z7413,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3983,Z7543,(R u1 Z89 1)⟩,⟨Z1034,Z4995,Z1034,Z1034⟩,⟨Z1853,(R Z6100 u64 64),Z1853,Z1853⟩,⟨(R u113 Z2718 113),(R Z7030 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z290 78),Z4276,Z7663,(R u78 Z290 78)⟩,⟨Z1166,(R Z5279 u106 106),Z1166,Z1166⟩,⟨(R u38 Z2052 38),Z6512,(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2881,Z7238,Z2881,Z2881⟩⟩,⟨⟨(R u78 Z486 78),Z4602,(R (R Z7793 u30 30) u64 64),(R u78 Z486 78)⟩,⟨Z1382,(R Z5453 u127 127),Z1382,Z1382⟩,⟨(R u107 Z2240 107),(R Z6792 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3307 124),(R (R Z7345 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4821 u87 87),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,Z5756,Z1579,Z1579⟩,⟨(R u113 Z2517 113),(R (R Z6928 u16 16) u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3656,Z7432,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z159,(R Z4026 u106 106),Z7571,Z159⟩,⟨(R Z1091 u87 87),Z5037,(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1879,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1879,Z1879⟩,⟨(R Z2783 u102 102),(R Z7086 u30 30),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z344,Z4353,(R Z7684 u64 64),Z344⟩,⟨Z1214,Z5318,Z1214,Z1214⟩,⟨Z2068,(R Z6626 u64 64),Z2068,Z2068⟩,⟨(R u113 Z2937 113),(R Z7282 u64 64),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z559,(R Z4680 u106 106),Z7834,Z559⟩,⟨Z1408,(R Z5495 u106 106),Z1408,Z1408⟩,⟨(R u45 Z2307 45),(R Z6828 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3395,(R (R (R Z7366 u16 16) u30 30) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z958,Z4869,Z958,Z958⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5801 u127 127),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2553 113),Z6947,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3715,(R Z7454 u30 30),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3825,(R Z7488 u64 64),(R u65 Z26 65)⟩,⟨Z999,(R Z4931 u106 106),Z999,Z999⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5972,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2650 u60 60),(R Z6973 u30 30),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z186,Z4084,Z7608,Z186⟩,⟨Z1131,Z5212,Z1131,Z1131⟩,⟨(R (R u38 Z1964 38) u46 46),(R Z6316 u30 30),(R (R u38 Z1964 38) u46 46),(R (R u38 Z1964 38) u46 46)⟩,⟨Z2840,(R (R (R Z7179 u16 16) u30 30) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z376,Z4478,(R Z7738 u30 30),Z376⟩,⟨Z1247,(R Z5362 u127 127),Z1247,Z1247⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6722 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z3089 124),(R (R Z7310 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z616 u80 80),Z4769,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u124 Z1449 124),(R (R Z5558 u87 87) u127 127),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6877 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3517,(R (R Z7393 u16 16) u80 80),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,Z7527,(R u1 Z45 1)⟩,⟨Z1022,Z4962,Z1022,Z1022⟩,⟨Z1784,Z6062,Z1784,Z1784⟩,⟨(R u124 Z2672 124),(R Z7003 u30 30),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4220,Z7646,(R u65 Z239 65)⟩,⟨Z1147,Z5251,Z1147,Z1147⟩,⟨Z2028,Z6454,Z2028,Z2028⟩,⟨Z2868,Z7216,Z2868,Z2868⟩⟩,⟨⟨Z402,Z4570,(R Z7777 u30 30),Z402⟩,⟨(R u26 Z1315 26),(R Z5421 u87 87),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R u107 Z2227 107),(R (R Z6772 u16 16) u80 80),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7333 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4798 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 (R Z1513 u77 77) 93),Z5675,(R u93 (R Z1513 u77 77) 93),(R u93 (R Z1513 u77 77) 93)⟩,⟨(R u49 Z2505 49),Z6915,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3615,Z7418,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3995 u87 87),Z7553,(R u65 Z116 65)⟩,⟨Z1039,(R Z5001 u127 127),Z1039,Z1039⟩,⟨Z1861,(R (R Z6172 u16 16) u80 80),Z1861,Z1861⟩,⟨(R u113 Z2726 113),(R Z7035 u64 64),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,Z4296,Z7669,Z309⟩,⟨Z1201,Z5293,Z1201,Z1201⟩,⟨Z2056,Z6548,Z2056,Z2056⟩,⟨Z2885,(R Z7247 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u43 Z519 43),(R Z4620 u127 127),Z7799,(R u43 Z519 43)⟩,⟨Z1388,Z5468,Z1388,Z1388⟩,⟨(R u43 Z2244 43),Z6801,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3319,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z883,Z4840,Z883,Z883⟩,⟨Z1589,Z5769,Z1589,Z1589⟩,⟨Z2522,Z6934,Z2522,Z2522⟩,⟨Z3677,Z7437,Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z165,Z4033,(R Z7577 u64 64),Z165⟩,⟨Z1099,(R Z5043 u106 106),Z1099,Z1099⟩,⟨Z1884,(R (R Z6270 u16 16) u80 80),Z1884,Z1884⟩,⟨Z2787,Z7110,Z2787,Z2787⟩⟩,⟨⟨(R Z350 u87 87),(R Z4368 u127 127),Z7693,(R Z350 u87 87)⟩,⟨Z1218,Z5323,Z1218,Z1218⟩,⟨Z2082,(R Z6650 u64 64),Z2082,Z2082⟩,⟨(R u62 (R u26 Z2965 26) 62),(R Z7292 u64 64),(R u62 (R u26 Z2965 26) 62),(R u62 (R u26 Z2965 26) 62)⟩⟩,⟨⟨(R Z586 u16 16),Z4696,(R Z7841 u64 64),(R Z586 u16 16)⟩,⟨Z1412,(R Z5505 u127 127),Z1412,Z1412⟩,⟨(R u45 Z2311 45),Z6844,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3433,(R (R Z7370 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z971,(R Z4875 u127 127),Z971,Z971⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5810 u127 127),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2557 113),Z6955,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3756,(R Z7458 u30 30),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3830,(R Z7503 u30 30),(R u65 Z30 65)⟩,⟨Z1003,Z4937,Z1003,Z1003⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6012,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2654 u60 60),Z6980,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z190,Z4104,Z7619,Z190⟩,⟨Z1135,Z5217,Z1135,Z1135⟩,⟨Z1996,Z6330,Z1996,Z1996⟩,⟨Z2846,(R (R Z7186 u16 16) u80 80),Z2846,Z2846⟩⟩,⟨⟨Z380,(R Z4492 u106 106),Z7745,Z380⟩,⟨(R Z1251 u87 87),Z5378,(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R Z2177 u46 46),(R (R Z6732 u16 16) u80 80),(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u124 Z3095 124),(R (R Z7316 u16 16) u80 80),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4778 u106 106),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u124 Z1459 124),(R (R Z5573 u87 87) u106 106),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6883 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3528,Z7399,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,(R Z7531 u30 30),(R u65 Z65 65)⟩,⟨Z1026,(R Z4970 u87 87),Z1026,Z1026⟩,⟨(R u107 Z1819 107),Z6074,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2681,(R Z7007 u30 30),Z2681,Z2681⟩⟩,⟨⟨(R u38 Z263 38),Z4240,Z7650,(R u38 Z263 38)⟩,⟨Z1153,(R Z5257 u127 127),Z1153,Z1153⟩,⟨Z2043,Z6474,Z2043,Z2043⟩,⟨Z2873,(R Z7226 u64 64),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z414 1),Z4575,(R Z7782 u30 30),(R u1 Z414 1)⟩,⟨(R u26 Z1322 26),(R Z5426 u87 87),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u107 Z2232 107),(R (R Z6777 u16 16) u80 80),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64),(R (R Z7337 u16 16) u80 80),(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3182 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z4804,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R u93 (R Z1518 u77 77) 93),(R Z5693 u106 106),(R u93 (R Z1518 u77 77) 93),(R u93 (R Z1518 u77 77) 93)⟩,⟨(R u113 Z2509 113),(R (R Z6919 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3619,(R Z7422 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,Z7561,(R u65 Z126 65)⟩,⟨Z1045,Z5016,Z1045,Z1045⟩,⟨Z1867,(R (R Z6236 u16 16) u80 80),Z1867,Z1867⟩,⟨(R u62 Z2749 62),(R (R Z7055 u16 16) u80 80),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨Z320,(R Z4312 u127 127),Z7676,Z320⟩,⟨Z1206,(R Z5299 u106 106),Z1206,Z1206⟩,⟨(R u38 Z2060 38),(R Z6570 u30 30),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨Z2889,(R Z7256 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z545 107),Z4659,(R Z7814 u64 64),(R u107 Z545 107)⟩,⟨Z1392,Z5476,Z1392,Z1392⟩,⟨(R u43 Z2251 43),(R Z6809 u30 30),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3351,(R (R Z7357 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z922,Z4845,Z922,Z922⟩,⟨(R u93 Z1599 93),(R Z5775 u106 106),(R u93 Z1599 93),(R u93 Z1599 93)⟩,⟨(R u49 Z2526 49),Z6938,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3683,(R Z7443 u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨Z173,(R Z4048 u127 127),Z7586,Z173⟩,⟨Z1107,(R Z5053 u127 127),Z1107,Z1107⟩,⟨Z1888,(R (R Z6280 u16 16) u80 80),Z1888,Z1888⟩,⟨Z2801,(R Z7141 u30 30),Z2801,Z2801⟩⟩,⟨⟨Z354,(R Z4384 u87 87),(R Z7701 u30 30),Z354⟩,⟨Z1223,(R Z5331 u87 87),Z1223,Z1223⟩,⟨Z2092,Z6678,Z2092,Z2092⟩,⟨(R u43 Z3016 43),(R (R Z7296 u16 16) u80 80),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4720 u127 127),(R Z7845 u64 64),(R Z590 u16 16)⟩,⟨(R u26 Z1416 26),(R (R Z5526 u87 87) u106 106),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨(R u109 Z2316 109),(R Z6850 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3462,(R (R Z7377 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z986,(R Z4889 u106 106),Z986,Z986⟩,⟨Z1658,(R (R Z5842 u106 106) u127 127),Z1658,Z1658⟩,⟨(R u49 Z2579 49),Z6961,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3761,(R Z7467 u64 64),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3773,Z7475,(R u65 Z19 65)⟩,⟨Z992,(R Z4900 u127 127),Z992,Z992⟩,⟨Z1669,(R (R Z5856 u106 106) u127 127),Z1669,Z1669⟩,⟨(R u113 Z2605 113),Z6966,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z178,Z4058,Z7593,Z178⟩,⟨Z1122,Z5201,Z1122,Z1122⟩,⟨(R u109 Z1931 109),Z6302,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2816,(R Z7169 u64 64),Z2816,Z2816⟩⟩,⟨⟨Z363,(R Z4404 u87 87),(R Z7711 u64 64),Z363⟩,⟨Z1240,(R (R Z5339 u87 87) u127 127),Z1240,Z1240⟩,⟨(R Z2097 u102 102),(R Z6698 u64 64),(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨(R u107 Z3041 107),(R (R Z7301 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z605,Z4739,Z605,Z605⟩,⟨(R u26 Z1425 26),(R Z5544 u87 87),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z6856,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3488,(R (R Z7384 u16 16) u80 80),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,Z7510,(R u1 Z36 1)⟩,⟨Z1008,(R Z4946 u106 106),Z1008,Z1008⟩,⟨Z1755,(R (R Z6038 u16 16) u80 80),Z1755,Z1755⟩,⟨Z2664,(R Z6992 u30 30),Z2664,Z2664⟩⟩,⟨⟨(R u1 Z200 1),Z4196,Z7633,(R u1 Z200 1)⟩,⟨Z1140,(R Z5226 u87 87),Z1140,Z1140⟩,⟨Z2017,(R Z6346 u64 64),Z2017,Z2017⟩,⟨Z2856,Z7192,Z2856,Z2856⟩⟩,⟨⟨Z389,(R Z4510 u127 127),Z7764,Z389⟩,⟨(R u26 Z1258 26),Z5398,(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨(R u43 Z2214 43),(R (R Z6764 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z3100 124),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R Z4785 u87 87),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨(R u93 Z1497 93),Z5663,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2482,Z6902,Z2482,Z2482⟩,⟨Z3574,(R Z7410 u64 64),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3918 u87 87),(R Z7537 u30 30),(R u65 Z70 65)⟩,⟨Z1031,(R (R Z4978 u87 87) u127 127),Z1031,Z1031⟩,⟨Z1844,Z6086,Z1844,Z1844⟩,⟨(R u113 Z2712 113),Z7023,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u78 Z284 78),(R Z4260 u87 87),(R Z7658 u30 30),(R u78 Z284 78)⟩,⟨Z1160,Z5273,Z1160,Z1160⟩,⟨Z2049,Z6494,Z2049,Z2049⟩,⟨Z2878,Z7234,Z2878,Z2878⟩⟩,⟨⟨Z459,Z4596,(R Z7788 u30 30),Z459⟩,⟨Z1362,(R Z5448 u106 106),Z1362,Z1362⟩,⟨(R u107 Z2237 107),(R Z6784 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3235 u64 64),(R (R (R Z7342 u16 16) u64 64) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4814 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1572,(R Z5704 u127 127),Z1572,Z1572⟩,⟨(R u113 Z2514 113),(R (R Z6925 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3652,Z7428,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z141,Z4015,Z7568,Z141⟩,⟨(R Z1068 u29 29),Z5024,(R Z1068 u29 29),(R Z1068 u29 29)⟩,⟨Z1875,(R (R Z6250 u16 16) u80 80),Z1875,Z1875⟩,⟨Z2773,(R (R Z7065 u16 16) u80 80),Z2773,Z2773⟩⟩,⟨⟨Z333,(R Z4348 u106 106),(R Z7681 u64 64),Z333⟩,⟨Z1211,(R Z5313 u87 87),Z1211,Z1211⟩,⟨(R u38 Z2065 38),(R (R Z6600 u30 30) u64 64),(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨(R u113 Z2924 113),Z7274,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4676 u106 106),Z7828,(R u107 Z556 107)⟩,⟨Z1401,Z5490,Z1401,Z1401⟩,⟨(R u107 Z2277 107),Z6824,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3392,(R (R (R Z7363 u16 16) u30 30) u80 80),Z3392,Z3392⟩⟩,⟨⟨(R Z934 u90 90),Z4863,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1625,(R Z5796 u106 106),Z1625,Z1625⟩,⟨(R u113 Z2550 113),Z6944,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3710,Z7449,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3800,Z7483,(R u65 Z23 65)⟩,⟨Z996,Z4925,Z996,Z996⟩,⟨(R Z1675 u80 80),Z5956,(R Z1675 u80 80),(R Z1675 u80 80)⟩,⟨(R u113 Z2617 113),(R Z6970 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z183,Z4074,(R Z7600 u30 30),Z183⟩,⟨Z1127,(R Z5207 u127 127),Z1127,Z1127⟩,⟨(R u38 Z1956 38),Z6310,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R (R Z2837 u87 87) u127 127),(R (R Z7176 u16 16) u80 80),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z372,(R (R Z4420 u87 87) u127 127),(R Z7732 u64 64),Z372⟩,⟨Z1244,(R Z5357 u106 106),Z1244,Z1244⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6718,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z3083 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z613 u80 80),Z4747,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u124 Z1446 124),(R (R Z5550 u87 87) u127 127),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6868 u64 64),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3500,(R (R Z7390 u16 16) u80 80),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R Z7522 u30 30),(R u1 Z40 1)⟩,⟨Z1018,Z4959,Z1018,Z1018⟩,⟨(R Z1780 u102 102),Z6048,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u124 Z2669 124),Z6997,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u65 Z227 65),Z4208,Z7641,(R u65 Z227 65)⟩,⟨Z1144,(R (R Z5234 u87 87) u127 127),Z1144,Z1144⟩,⟨Z2022,Z6386,Z2022,Z2022⟩,⟨(R Z2864 u64 64),(R Z7201 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z398,Z4564,(R Z7772 u30 30),Z398⟩,⟨(R u26 Z1309 26),Z5408,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u43 Z2224 43),(R (R Z6768 u16 16) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 Z3104 124),(R (R Z7330 u16 16) u80 80),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z724,(R Z4793 u106 106),Z724,Z724⟩,⟨(R u93 Z1505 93),Z5668,(R u93 Z1505 93),(R u93 Z1505 93)⟩,⟨(R u49 Z2490 49),Z6907,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3579,(R Z7414 u30 30),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3984,Z7546,(R u1 Z91 1)⟩,⟨Z1036,(R Z4996 u106 106),Z1036,Z1036⟩,⟨Z1856,Z6122,Z1856,Z1856⟩,⟨(R u113 Z2719 113),Z7031,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u102 102),Z4280,Z7664,(R Z296 u102 102)⟩,⟨Z1167,Z5280,Z1167,Z1167⟩,⟨(R u38 Z2053 38),Z6518,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨Z2882,(R Z7239 u30 30),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z496 78),Z4604,(R (R Z7795 u30 30) u64 64),(R u78 Z496 78)⟩,⟨Z1383,Z5464,Z1383,Z1383⟩,⟨(R u107 Z2241 107),Z6794,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3308 124),(R (R Z7347 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4822 u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,Z5757,Z1580,Z1580⟩,⟨(R u113 Z2518 113),(R (R Z6930 u16 16) u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3671,(R Z7433 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z160,(R Z4028 u106 106),Z7573,Z160⟩,⟨Z1095,Z5038,Z1095,Z1095⟩,⟨Z1880,(R (R (R Z6260 u16 16) u30 30) u80 80),Z1880,Z1880⟩,⟨(R (R Z2784 u102 102) u126 126),Z7087,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨(R Z347 u87 87),Z4355,(R Z7686 u64 64),(R Z347 u87 87)⟩,⟨Z1215,Z5320,Z1215,Z1215⟩,⟨Z2069,(R Z6628 u64 64),Z2069,Z2069⟩,⟨Z2946,Z7283,Z2946,Z2946⟩⟩,⟨⟨Z565,(R (R Z4690 u106 106) u127 127),(R Z7836 u64 64),Z565⟩,⟨Z1409,(R (R Z5498 u106 106) u127 127),Z1409,Z1409⟩,⟨(R u45 Z2308 45),Z6835,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3397,(R (R (R Z7367 u16 16) u30 30) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z959,(R Z4870 u106 106),Z959,Z959⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5802 u106 106),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),Z6949,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3716,(R Z7455 u30 30),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3826,Z7489,(R u65 Z27 65)⟩,⟨Z1000,Z4932,Z1000,Z1000⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5982,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2651,Z6975,Z2651,Z2651⟩⟩,⟨⟨Z187,Z4088,(R Z7611 u64 64),Z187⟩,⟨Z1132,Z5213,Z1132,Z1132⟩,⟨(R (R u38 Z1965 38) u46 46),Z6320,(R (R u38 Z1965 38) u46 46),(R (R u38 Z1965 38) u46 46)⟩,⟨Z2841,(R (R Z7182 u16 16) u80 80),Z2841,Z2841⟩⟩,⟨⟨(R Z377 u16 16),Z4480,(R Z7739 u30 30),(R Z377 u16 16)⟩,⟨(R Z1248 u87 87),Z5375,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6726,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u124 Z3090 124),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4770 u87 87),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1456,(R (R Z5566 u87 87) u106 106),Z1456,Z1456⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6879,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3519,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,Z7528,(R u65 Z62 65)⟩,⟨Z1023,(R Z4965 u127 127),Z1023,Z1023⟩,⟨(R u43 Z1789 43),Z6064,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2673,(R Z7004 u30 30),Z2673,Z2673⟩⟩,⟨⟨(R Z244 u77 77),Z4228,Z7647,(R Z244 u77 77)⟩,⟨Z1149,(R Z5252 u106 106),Z1149,Z1149⟩,⟨Z2029,(R Z6458 u30 30),Z2029,Z2029⟩,⟨Z2869,Z7217,Z2869,Z2869⟩⟩,⟨⟨(R Z403 u80 80),Z4572,(R Z7778 u30 30),(R Z403 u80 80)⟩,⟨(R u26 Z1316 26),(R Z5422 u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R u107 Z2228 107),(R (R Z6773 u16 16) u80 80),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7334 u16 16) u30 30) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4799 u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 (R Z1515 u77 77) 93),Z5676,(R u93 (R Z1515 u77 77) 93),(R u93 (R Z1515 u77 77) 93)⟩,⟨(R u113 Z2506 113),(R Z6916 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3616,Z7419,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3996 u87 87),Z7555,(R u65 Z117 65)⟩,⟨Z1040,Z5012,Z1040,Z1040⟩,⟨Z1862,Z6186,Z1862,Z1862⟩,⟨Z2731,Z7049,Z2731,Z2731⟩⟩,⟨⟨Z310,Z4297,Z7673,Z310⟩,⟨Z1203,Z5294,Z1203,Z1203⟩,⟨Z2057,Z6554,Z2057,Z2057⟩,⟨Z2886,(R Z7248 u30 30),Z2886,Z2886⟩⟩,⟨⟨(R u43 Z522 43),(R Z4652 u106 106),(R Z7802 u64 64),(R u43 Z522 43)⟩,⟨Z1389,Z5469,Z1389,Z1389⟩,⟨(R u43 Z2246 43),(R Z6805 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3325,(R (R (R Z7353 u16 16) u30 30) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u26 Z894 26),Z4842,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1590,Z5770,Z1590,Z1590⟩,⟨(R u49 Z2523 49),Z6935,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3679,Z7438,Z3679,Z3679⟩⟩⟩,⟨⟨⟨Z166,Z4035,Z7578,Z166⟩,⟨Z1101,(R (R Z5046 u106 106) u127 127),Z1101,Z1101⟩,⟨Z1885,(R (R Z6272 u16 16) u80 80),Z1885,Z1885⟩,⟨Z2795,(R Z7117 u64 64),Z2795,Z2795⟩⟩,⟨⟨(R Z351 u87 87),(R Z4374 u87 87),Z7695,(R Z351 u87 87)⟩,⟨Z1219,(R Z5326 u127 127),Z1219,Z1219⟩,⟨Z2083,(R Z6652 u64 64),Z2083,Z2083⟩,⟨(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R Z7293 u16 16) u80 80),(R (R (R Z2997 u90 90) u106 106) u126 126),(R (R (R Z2997 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4706 u127 127),(R Z7842 u64 64),(R Z587 u16 16)⟩,⟨Z1413,(R Z5522 u87 87),Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R Z6847 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3434,(R (R Z7373 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨(R Z983 u87 87),(R Z4883 u106 106),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1653,(R Z5813 u127 127),Z1653,Z1653⟩,⟨(R u113 Z2558 113),(R Z6958 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3758,(R Z7459 u30 30),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3831,Z7504,(R u65 Z31 65)⟩,⟨Z1004,(R Z4938 u87 87),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6014,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2659 124),(R Z6981 u64 64),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z191,Z4108,Z7627,Z191⟩,⟨Z1136,Z5218,Z1136,Z1136⟩,⟨Z2006,Z6332,Z2006,Z2006⟩,⟨Z2847,(R (R (R Z7187 u16 16) u64 64) u80 80),Z2847,Z2847⟩⟩,⟨⟨Z382,Z4494,Z7750,Z382⟩,⟨(R Z1252 u87 87),(R Z5381 u127 127),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R Z2178 u46 46),(R Z6739 u30 30),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u124 Z3096 124),(R (R Z7317 u16 16) u80 80),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z715 78),Z4779,(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1460 u90 90),(R (R (R Z5576 u87 87) u106 106) u127 127),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R Z6885 u16 16) u80 80),(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨Z3540,Z7401,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,(R Z7532 u30 30),(R u65 Z66 65)⟩,⟨Z1027,(R Z4972 u87 87),Z1027,Z1027⟩,⟨(R u107 Z1827 107),Z6076,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R (R Z7008 u30 30) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4250 u127 127),(R Z7653 u30 30),(R Z268 u14 14)⟩,⟨Z1154,Z5268,Z1154,Z1154⟩,⟨Z2044,Z6476,Z2044,Z2044⟩,⟨Z2874,Z7227,Z2874,Z2874⟩⟩,⟨⟨(R u65 Z434 65),Z4576,(R Z7783 u30 30),(R u65 Z434 65)⟩,⟨(R u26 Z1323 26),(R Z5427 u87 87),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u107 Z2233 107),(R (R (R Z6778 u16 16) u64 64) u80 80),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),(R (R Z7338 u16 16) u80 80),(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3184 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),(R Z4807 u106 106),(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R u93 Z1547 93),(R Z5694 u106 106),(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2510 113),(R (R Z6920 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3620,Z7423,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4004,Z7562,(R u65 Z127 65)⟩,⟨Z1046,Z5017,Z1046,Z1046⟩,⟨Z1869,(R (R Z6242 u16 16) u80 80),Z1869,Z1869⟩,⟨(R u38 Z2750 38),(R (R Z7056 u16 16) u80 80),(R u38 Z2750 38),(R u38 Z2750 38)⟩⟩,⟨⟨Z323,Z4324,(R Z7677 u64 64),Z323⟩,⟨Z1207,(R (R Z5302 u106 106) u127 127),Z1207,Z1207⟩,⟨(R u38 Z2061 38),(R Z6586 u30 30),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨Z2890,(R Z7261 u30 30),Z2890,Z2890⟩⟩,⟨⟨(R u107 Z547 107),(R Z4672 u127 127),Z7819,(R u107 Z547 107)⟩,⟨Z1393,Z5477,Z1393,Z1393⟩,⟨(R u107 Z2273 107),Z6819,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3357,(R (R Z7358 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z930 u90 90),(R Z4848 u127 127),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨(R u93 Z1601 93),(R (R Z5778 u106 106) u127 127),(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2528 49),Z6940,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3684,(R Z7444 u30 30),Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z174,Z4053,(R Z7588 u30 30),Z174⟩,⟨Z1108,Z5193,Z1108,Z1108⟩,⟨Z1889,(R (R Z6282 u16 16) u80 80),Z1889,Z1889⟩,⟨Z2802,(R (R Z7144 u30 30) u64 64),Z2802,Z2802⟩⟩,⟨⟨Z356,(R Z4388 u87 87),(R Z7702 u30 30),Z356⟩,⟨Z1224,(R Z5333 u87 87),Z1224,Z1224⟩,⟨Z2093,(R Z6686 u64 64),Z2093,Z2093⟩,⟨(R u43 Z3018 43),(R (R Z7297 u16 16) u80 80),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z591 u16 16),Z4734,(R Z7847 u64 64),(R Z591 u16 16)⟩,⟨Z1418,(R Z5527 u87 87),Z1418,Z1418⟩,⟨(R u109 Z2320 109),(R Z6851 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R (R Z7378 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨(R Z988 u87 87),(R Z4890 u106 106),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1660,Z5843,Z1660,Z1660⟩,⟨(R u49 Z2588 49),(R Z6962 u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3762,Z7468,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34142 ok34142)

import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s35627 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539327) (lf 57349) (lf 57349)) (node (lf 8486322021408760414342) (lf 927828389891653660) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092016033906830) (lf 139651802185806) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773485263) (lf 90169349013516) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10268778629) (lf 864783498371137576) (lf 10268778629) (lf 10268778629)) (node (lf 100617462112403) (lf 1135017065582231580) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568620961942) (lf 9150485886046581620800) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 13872496543863466164312) (lf 103365100175396) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 114359947853960) (lf 1135012670153392192) (lf 114359947853960) (lf 114359947853960)) (node (lf 105565801316524) (lf 7527136360068471586846) (lf 105565801316524) (lf 105565801316524)) (node (lf 1013431976714764496) (lf 1044957718492545036) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211535) (lf 134151425392676) (lf 3211535) (lf 3211535))) (node (node (lf 1279072873654468628) (lf 8264898033328603856920) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 99135754527523827993837576) (lf 9298167911833444024360) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 132506789404873) (lf 13959323728) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408201) (lf 15570108472) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1597579) (lf 918841536568459288) (lf 1597579) (lf 1597579)) (node (lf 31338833158153) (lf 11543085084) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027448525) (lf 1116992775226589236) (lf 14027448525) (lf 14027448525)) (node (lf 16175194321) (lf 1044938477039058956) (lf 16175194321) (lf 16175194321))) (node (node (lf 11476770955) (lf 12886237248) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864357) (lf 1144046255204073500) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564270233) (lf 9298167925027583557696) (lf 14564270233) (lf 14564270233)) (node (lf 17114833147) (lf 104464342564920) (lf 17114833147) (lf 17114833147))) (node (node (lf 99516071190661) (lf 1144026468625399884) (lf 99516071190661) (lf 99516071190661)) (node (lf 139650863194270) (lf 9371864810638310735902) (lf 139650863194270) (lf 139650863194270)) (node (lf 1990887) (lf 14966587440) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 103365501911082) (lf 3490077) (lf 3490077))) (node (node (lf 8191210140627843104910) (lf 136349643374616) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 7969930299079227113608) (lf 1116992774689718316) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 9150666052579048063144) (lf 10738532360) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424599) (lf 16376103028) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221568645) (lf 12215148572) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 16643981340) (lf 1400875) (lf 1400875)) (node (lf 16175079633) (lf 9298239976024551850036) (lf 16175079633) (lf 16175079633)) (node (lf 16712114419) (lf 738678309751390228) (lf 16712114419) (lf 16712114419))) (node (node (lf 9887797121271134789636) (lf 107214598996020) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 1098981675319574676) (lf 6641602572536254922782) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2056415) (lf 8855446073854818779212) (lf 2056415) (lf 2056415)) (node (lf 1139548161054572732) (lf 8560036937906308562980) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 12282224791) (lf 1144052854756982908) (lf 12282224791) (lf 12282224791)) (node (lf 614467) (lf 109962437656616) (lf 614467) (lf 614467)) (node (lf 16443580645) (lf 1004417077253636134) (lf 16443580645) (lf 16443580645)) (node (lf 3309863) (lf 1098976173398310960) (lf 3309863) (lf 3309863))) (node (node (lf 352291) (lf 1144014371111813144) (lf 352291) (lf 352291)) (node (lf 44535388872717) (lf 138550545711156) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 1044909887320358920) (lf 15772246187) (lf 15772246187)) (lf 3309929))) (node (node (node (lf 11208351879) (lf 10940039198) (lf 11208351879) (lf 11208351879)) (node (lf 12684992677) (lf 123157516910620) (lf 12684992677) (lf 12684992677)) (node (lf 679959) (lf 1080976072969683020) (lf 679959) (lf 679959)) (node (lf 2023543) (lf 801722101290909716) (lf 2023543) (lf 2023543))) (node (node (lf 927828394254614662) (lf 123158390030432) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 31339638497305) (lf 7600869293167915466782) (lf 31339638497305) (lf 31339638497305)) (node (lf 2072797) (lf 1004396184519131144) (lf 2072797) (lf 2072797)) (node (lf 3252619) (lf 97867541135396) (lf 3252619) (lf 3252619))) (node (node (lf 119307817394313) (lf 6346391613663047041048) (lf 119307817394313) (lf 119307817394313)) (node (lf 5302198343) (lf 1135007172930797608) (lf 5302198343) (lf 5302198343)) (node (lf 15638257831) (lf 122609505796144) (lf 15638257831) (lf 15638257831)) (node (lf 3359035) (lf 15972810800) (lf 3359035) (lf 3359035))) (node (node (lf 99517145063557) (lf 9150593950447406153752) (lf 99517145063557) (lf 99517145063557)) (node (lf 44535523139599) (lf 138551351017536) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980222125) (lf 8781289767206029213708) (lf 16980222125) (lf 16980222125)) (lf 3506553)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878288798956634136) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 1134993975837704220) (lf 31338833174565) (lf 31338833174565)) (node (lf 62127843434573) (lf 139653010145376) (lf 62127843434573) (lf 62127843434573)) (node (lf 1080995317913796814) (lf 93467883945996) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13490135177) (lf 1008913530189774888) (lf 13490135177) (lf 13490135177)) (node (lf 1089971177462849698) (lf 1080976068271767580) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 6510288921) (lf 8265060184905422045248) (lf 6510288921) (lf 6510288921)) (node (lf 13872496542763149099064) (lf 11007164452) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013707411) (lf 927851487487967304) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 9150449838557864919070) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 122606285078542) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277077) (lf 936839987327270950) (lf 3277077) (lf 3277077))) (node (node (lf 1302559) (lf 94568200896536) (lf 1302559) (lf 1302559)) (node (lf 128106595147973) (lf 9372080988917983051816) (lf 128106595147973) (lf 128106595147973)) (node (lf 128108608430249) (lf 15570108499) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375437) (lf 936853188714823742) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 1135014318682636312) (lf 1089541) (lf 1089541)) (node (lf 57728186064937) (lf 927836086473162780) (lf 57728186064937) (lf 57728186064937)) (node (lf 132506252353743) (lf 7527136372163099492404) (lf 132506252353743) (lf 132506252353743)) (node (lf 7852679219) (lf 134149814779916) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 13691805772) (lf 13624270987) (lf 13624270987)) (node (lf 103915996995749) (lf 92369580261406) (lf 103915996995749) (lf 103915996995749)) (node (lf 761883) (lf 9372026958916594040896) (lf 761883) (lf 761883)) (node (lf 17114816747) (lf 134153036365940) (lf 17114816747) (lf 17114816747))) (node (node (lf 810731505810817156) (lf 1080987068958376032) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 35738356228145) (lf 9150593953745941037086) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925315) (lf 1310803) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 9002812842170206535722) (lf 3440927) (lf 3440927))) (node (node (lf 106113677910169) (lf 7084360455804573614104) (lf 106113677910169) (lf 106113677910169)) (node (lf 8560262142083443753096) (lf 7600977387255553949740) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052578913616040) (lf 7231862342004387381256) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3318163) (lf 127557308317776) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 109964249595932) (lf 11074183301) (lf 11074183301)) (node (lf 1053936882281627786) (lf 864790088797028380) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16443285653) (lf 900825490804768832) (lf 16443285653) (lf 16443285653)) (node (lf 16443662517) (lf 738671705970737172) (lf 16443662517) (lf 16443662517))) (node (node (lf 13758472325) (lf 918833290969448500) (lf 13758472325) (lf 13758472325)) (node (lf 100617327796375) (lf 105563719991326) (lf 100617327796375) (lf 100617327796375)) (node (lf 1126021967398912154) (lf 9372062994310682837068) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 14093884496544365527102) (lf 9002776810074652622884) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31337759285257) (lf 10200776728) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 136350717116456) (lf 1613893) (lf 1613893)) (node (lf 1876165) (lf 122606955462698) (lf 1876165) (lf 1876165)) (node (lf 3244331) (lf 134148203675696) (lf 3244331) (lf 3244331))) (node (node (lf 1400995) (lf 8265006119719660945432) (lf 1400995) (lf 1400995)) (node (lf 14027432139) (lf 13691699276) (lf 14027432139) (lf 14027432139)) (node (lf 16980467917) (lf 1044909887320424456) (lf 16980467917) (lf 16980467917)) (lf 3342703))) (node (node (node (lf 7305658333200028598407) (lf 878307491057238046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416605737) (lf 900825483422728220) (lf 35737416605737) (lf 35737416605737)) (node (lf 974871) (lf 1117015865104990304) (lf 974871) (lf 974871)) (node (lf 17114800375) (lf 103364025581588) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805698697) (lf 136352529563768) (lf 10805698697) (lf 10805698697)) (node (lf 66524816023593) (lf 9297969747952281223198) (lf 66524816023593) (lf 66524816023593)) (node (lf 1040479) (lf 1004417075240370184) (lf 1040479) (lf 1040479)) (node (lf 3514795) (lf 11006312484) (lf 3514795) (lf 3514795))) (node (node (lf 972861642219094152) (lf 7084261376612771282968) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 15503843527) (lf 7600923341861002149928) (lf 15503843527) (lf 15503843527)) (node (lf 16577781927) (lf 1826864) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 855787295239290930) (lf 3350935) (lf 3350935))) (node (node (lf 8412490009117514285188) (lf 9298239960631389061144) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 100948774286038799349235726) (lf 136352864600136) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135039063197843628) (lf 738678309214519308) (lf 1135039063197843628) (lf 1135039063197843628)) (lf 3375485)))) (node (node (node (node (lf 1335429) (lf 878296495538143256) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 100066832744476) (lf 26940786663433) (lf 26940786663433)) (node (lf 53331750395977) (lf 138555109113976) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974385) (lf 1071933684510490636) (lf 1974385) (lf 1974385))) (node (node (lf 1138699) (lf 918841537910636588) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 1008919572671741980) (lf 1482805) (lf 1482805)) (node (lf 1843417) (lf 9371864829330008408128) (lf 1843417) (lf 1843417)) (node (lf 1121531563521933528) (lf 93469226172458) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1220629) (lf 1135017068199903304) (lf 1220629) (lf 1220629)) (node (lf 8523341855) (lf 7600959365160463040542) (lf 8523341855) (lf 8523341855)) (node (lf 942187) (lf 1004417075643023374) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 1044926379994841126) (lf 3424537) (lf 3424537))) (node (node (lf 10551960982613777367054) (lf 98966247473176) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 128107132035269) (lf 112161729380396) (lf 128107132035269) (lf 128107132035269)) (node (lf 136904835899593) (lf 5239505895649074839560) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408207) (lf 936856487249707076) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1409392645) (lf 89620801110044) (lf 1409392645) (lf 1409392645)) (node (lf 128104447402149) (lf 12080021532) (lf 128104447402149) (lf 128104447402149)) (node (lf 132505178579145) (lf 9150449850652492824628) (lf 132505178579145) (lf 132505178579145)) (node (lf 16577880243) (lf 8781388847497343172622) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 16107724912) (lf 1155085) (lf 1155085)) (node (lf 134702322573477) (lf 7379454321087469649950) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007691) (lf 8265060189303468556360) (lf 1007691) (lf 1007691)) (node (lf 208915598884980) (lf 13959954512) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 2080563207) (lf 1135030264486920288) (lf 2080563207) (lf 2080563207)) (node (lf 175926222979120) (lf 9372026940224896368670) (lf 175926222979120) (lf 175926222979120)) (node (lf 8929278100447367282850) (lf 122606552809508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 11408965674) (lf 3195173) (lf 3195173))) (node (node (lf 123708011454623) (lf 9150395792063801491480) (lf 123708011454623) (lf 123708011454623)) (node (lf 13893214411) (lf 9372062976718496792620) (lf 13893214411) (lf 13893214411)) (node (lf 1958123) (lf 747672308155727880) (lf 1958123) (lf 1958123)) (lf 3473761))) (node (node (node (lf 1105927) (lf 123158389325852) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1080962874132037660) (lf 26941055131661) (lf 26941055131661)) (node (lf 134154915709076) (lf 1080969475899916352) (lf 134154915709076) (lf 134154915709076)) (node (lf 16712114405) (lf 9002749779680795328532) (lf 16712114405) (lf 16712114405))) (node (node (lf 1215988393071165446) (lf 1116999922052169780) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 1107989974220161190) (lf 123155906297886) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321693) (lf 9372063005305799114848) (lf 6510321693) (lf 6510321693)) (node (lf 140204578889919) (lf 103365099257892) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10330573028832560988168) (lf 900803493189877784) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 13758963909) (lf 7084360464600666636328) (lf 13758963909) (lf 13758963909)) (node (lf 15369543845) (lf 1044957720505810986) (lf 15369543845) (lf 15369543845)) (node (lf 3211569) (lf 127555966140464) (lf 3211569) (lf 3211569))) (node (node (lf 55528894341157) (lf 9371810764144247308312) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912724033677) (lf 16912924796) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175112397) (lf 1044938476770623496) (lf 16175112397) (lf 16175112397)) (lf 3482023))) (node (node (node (lf 9740205152082650513412) (lf 1008913529518686238) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1369129474381414440) (lf 1080969471201902620) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 2023641) (lf 1144046258962284656) (lf 2023641) (lf 2023641)) (node (lf 16577880247) (lf 1098981673104474132) (lf 16577880247) (lf 16577880247))) (node (node (lf 14026907785) (lf 900825489529700416) (lf 14026907785) (lf 14026907785)) (node (lf 4228276267) (lf 918834390145531934) (lf 4228276267) (lf 4228276267)) (node (lf 2089183) (lf 14966390792) (lf 2089183) (lf 2089183)) (node (lf 3227913) (lf 1044938478649671716) (lf 3227913) (lf 3227913))) (node (node (lf 2080612379) (lf 8855148807692109463576) (lf 2080612379) (lf 2080612379)) (node (lf 1646665) (lf 9298023796645367906344) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 122608701374532) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473729) (lf 134152364916786) (lf 3473729) (lf 3473729))) (node (node (lf 1324114368224616482) (lf 756691601501437980) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 114912858267791) (lf 123158993305676) (lf 114912858267791) (lf 114912858267791)) (node (lf 69826572574799) (lf 6125057699778824273932) (lf 69826572574799) (lf 69826572574799)) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 107214598766616) (lf 1335431) (lf 1335431)) (node (lf 57727112241161) (lf 1008898681950502940) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396716465226540220488) (lf 918834391621926964) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129454063665) (lf 9395699724) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2885804043) (lf 12080930868) (lf 2885804043) (lf 2885804043)) (node (lf 29140480991253) (lf 1135030259721961500) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272265) (lf 9298086860234290741312) (lf 15101272265) (lf 15101272265)) (node (lf 8523849851) (lf 1310768) (lf 8523849851) (lf 8523849851))) (node (node (lf 10182836929063844724740) (lf 1080976073842098252) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200551833759) (lf 9371846796239801221150) (lf 140200551833759) (lf 140200551833759)) (node (lf 1990885) (lf 1004396185324437524) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 114360350015526) (lf 3375389) (lf 3375389))) (node (node (lf 105014166282391) (lf 112160387203096) (lf 105014166282391) (lf 105014166282391)) (node (lf 128106595131529) (lf 139649520484396) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803241) (lf 6124958618387998687240) (lf 136905372803241) (lf 136905372803241)) (node (lf 3539279) (lf 13960183888) (lf 3539279) (lf 3539279)))) (node (node (node (lf 4630814725) (lf 94568939094044) (lf 4630814725) (lf 4630814725)) (node (lf 127554691580068) (lf 13690830876) (lf 127554691580068) (lf 127554691580068)) (node (lf 16174948557) (lf 9371864822732938641460) (lf 16174948557) (lf 16174948557)) (node (lf 66528306159669) (lf 107761669537806) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 9887797112474035109892) (lf 16913031292) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 134702859460757) (lf 9150341752166807830558) (lf 134702859460757) (lf 134702859460757)) (node (lf 1827037) (lf 9372026963314640552008) (lf 1827037) (lf 1827037)) (node (lf 16980599029) (lf 16375873652) (lf 16980599029) (lf 16980599029))) (node (node (lf 12282175639) (lf 1144046259834699888) (lf 12282175639) (lf 12282175639)) (node (lf 106115624304800) (lf 94569274638376) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564549) (lf 122606686961702) (lf 7852564549) (lf 7852564549)) (node (lf 3326245) (lf 12617859114) (lf 3326245) (lf 3326245))) (node (node (lf 15101075617) (lf 918834389742878744) (lf 15101075617) (lf 15101075617)) (node (lf 13893197963) (lf 113261777895476) (lf 13893197963) (lf 13893197963)) (node (lf 16846282987) (lf 846770197561163784) (lf 16846282987) (lf 16846282987)) (lf 3309923))) (node (node (node (lf 9597689991) (lf 139651063988252) (lf 9597689991) (lf 9597689991)) (node (lf 11611234469) (lf 105565330604060) (lf 11611234469) (lf 11611234469)) (node (lf 974937) (lf 1117002670965456968) (lf 974937) (lf 974937)) (node (lf 139104664461493) (lf 9002776801278559600660) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671480967) (lf 107215270101056) (lf 10671480967) (lf 10671480967)) (node (lf 9076653868811560468630) (lf 139648580960286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843421) (lf 9372081032898448162936) (lf 1843421) (lf 1843421)) (node (lf 1148555359906676926) (lf 11006246948) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 88520954929289) (lf 1080947480969052184) (lf 88520954929289) (lf 88520954929289)) (node (lf 15369609413) (lf 9150395800859894513704) (lf 15369609413) (lf 15369609413)) (node (lf 7449927719) (lf 14965735472) (lf 7449927719) (lf 7449927719)) (node (lf 3227955) (lf 13153894448) (lf 3227955) (lf 3227955))) (node (node (lf 88255274414891845003001860) (lf 8855355973274968883224) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758931085) (lf 113262583201856) (lf 13758931085) (lf 13758931085)) (node (lf 16174915757) (lf 127552476479496) (lf 16174915757) (lf 16174915757)) (lf 3408249))) (node (node (node (lf 10268778631) (lf 1144003926154002462) (lf 10268778631) (lf 10268778631)) (node (lf 1369155863667154984) (lf 918844280247222300) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 1826967) (lf 7527172407557188288576) (lf 1826967) (lf 1826967)) (node (lf 9372063017957968363702) (lf 747687708834709540) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 936836692953890952) (lf 927847087293972544) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 106115557138605) (lf 1116992773750194206) (lf 106115557138605) (lf 106115557138605)) (node (lf 12986944728738600517712) (lf 122604942131212) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195149) (lf 8781532974780047196196) (lf 3195149) (lf 3195149))) (node (node (lf 10671579275) (lf 92369177608216) (lf 10671579275) (lf 10671579275)) (node (lf 57729259970569) (lf 9371846801737359360040) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 1540179) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195205) (lf 134153036005432) (lf 3195205) (lf 3195205))) (node (node (lf 127005875314855) (lf 100066161573916) (lf 127005875314855) (lf 127005875314855)) (node (lf 8781650092566125297862) (lf 139651667968076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192090831) (lf 7231862344203410636812) (lf 132507192090831) (lf 132507192090831)) (lf 3408255))))) (node (node (node (node (node (lf 90117) (lf 89620398440472) (lf 90117) (lf 90117)) (node (lf 1035927981061849222) (lf 1008893184392282140) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1712209) (lf 131956428636256) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 765688906225369100) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11342520453) (lf 900812289282998307) (lf 11342520453) (lf 11342520453)) (node (lf 133602945179827) (lf 1144024264971190300) (lf 133602945179827) (lf 133602945179827)) (node (lf 1777753) (lf 9298059838636526469184) (lf 1777753) (lf 1777753)) (node (lf 13872496543863466164280) (lf 1044925284241702948) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422724115) (lf 1135014321366990912) (lf 3422724115) (lf 3422724115)) (node (lf 138551351550132) (lf 7600923336363444011038) (lf 138551351550132) (lf 138551351550132)) (node (lf 8302034753247350751392) (lf 1071979316256817164) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3244303) (lf 846770199574429734) (lf 3244303) (lf 3244303))) (node (node (lf 1279072873654468620) (lf 8855193843688383250456) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 99135754527527676485877768) (lf 9298239969427482083368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404841) (lf 14966980688) (lf 132506789404841) (lf 132506789404841)) (node (lf 3424585) (lf 15972810808) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1335443) (lf 1008913529116033048) (lf 1335443) (lf 1335443)) (node (lf 57728185999397) (lf 810742494416699420) (lf 57728185999397) (lf 57728185999397)) (node (lf 123709085573321) (lf 1135007173736103988) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192074449) (lf 12617613324) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 13624254603) (lf 13087801408) (lf 13624254603) (lf 13624254603)) (node (lf 64325255864341) (lf 1135043453861691420) (lf 64325255864341) (lf 64325255864341)) (node (lf 16711884953) (lf 9371954901322555981888) (lf 16711884953) (lf 16711884953)) (node (lf 16980599027) (lf 127554087092280) (lf 16980599027) (lf 16980599027))) (node (node (lf 10268876933) (lf 1008919579315667022) (lf 10268876933) (lf 10268876933)) (node (lf 1144019871287656606) (lf 8855364983772758523934) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1892547) (lf 14966816928) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 1098971775351783466) (lf 3522845) (lf 3522845))) (node (node (lf 8191210140627843072142) (lf 138548666662936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8560226109437932765320) (lf 7527172396562072010796) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 8855486620552901755048) (lf 6125057697579801018376) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359067) (lf 107764890763326) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000375941) (lf 13087719452) (lf 10000375941) (lf 10000375941)) (node (lf 10994736873683535806474) (lf 16912449564) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8855446076609906966728) (lf 9372026952319524274228) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 136905641320629) (lf 103364831641620) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11610988683) (lf 864790095440904244) (lf 11610988683) (lf 11610988683)) (node (lf 1098977826827436180) (lf 9150359766565317345310) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056395) (lf 9298167931624653324364) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 91270471270436) (lf 2089087) (lf 2089087))) (node (node (lf 12282159239) (lf 1144052856904466556) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 113260972589096) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 1044957720237375526) (lf 15638241477) (lf 15638241477)) (node (lf 3326247) (lf 12616925232) (lf 3326247) (lf 3326247))) (node (node (lf 417827) (lf 7379562404179991855128) (lf 417827) (lf 417827)) (node (lf 12249052440094493458500) (lf 139650057355316) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16980517099) (lf 1071931485487235080) (lf 16980517099) (lf 16980517099)) (lf 3342697))) (node (node (node (lf 13355835527) (lf 13087522846) (lf 13355835527) (lf 13355835527)) (node (lf 11611185293) (lf 136351656640540) (lf 11611185293) (lf 11611185293)) (node (lf 778263) (lf 1117004869988712524) (lf 778263) (lf 778263)) (node (lf 8523817079) (lf 846774596413046804) (lf 8523817079) (lf 8523817079))) (node (node (lf 9597722761) (lf 131953610063907) (lf 9597722761) (lf 9597722761)) (node (lf 66524279119913) (lf 8264952079822667284510) (lf 66524279119913) (lf 66524279119913)) (node (lf 16980353229) (lf 122604673695752) (lf 16980353229) (lf 16980353229)) (node (lf 3260675) (lf 103365099323428) (lf 3260675) (lf 3260675))) (node (node (lf 720660063086346376) (lf 86871619387416) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13893181639) (lf 1144014372185554984) (lf 13893181639) (lf 13893181639)) (node (lf 16577847527) (lf 127558314950704) (lf 16577847527) (lf 16577847527)) (node (lf 3391803) (lf 103366038847538) (lf 3391803) (lf 3391803))) (node (node (lf 125906229469349) (lf 9298167903037351002136) (lf 125906229469349) (lf 125906229469349)) (node (lf 61028331806735) (lf 139650862661696) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135039063198040268) (lf 6051198665889813790732) (lf 1135039063198040268) (lf 1135039063198040268)) (lf 3539321)))) (node (node (node (node (lf 1106053) (lf 756694357796782104) (lf 1106053) (lf 1106053)) (node (lf 22542605918217) (lf 1144001175226662940) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412361) (lf 136355548954736) (lf 53331750412361) (lf 53331750412361)) (node (lf 1144046262788374734) (lf 801717702841729036) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 13490266249) (lf 1116985077504344104) (lf 13490266249) (lf 13490266249)) (node (lf 8929043885775664726162) (lf 1117004865827602460) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 8120901705) (lf 8855355995265201438784) (lf 8120901705) (lf 8120901705)) (node (lf 1121531563521933528) (lf 91270202982438) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12013723795) (lf 1008916280780783688) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 9298023791147809767454) (lf 4362592287) (lf 4362592287)) (node (lf 843877) (lf 122605076348942) (lf 843877) (lf 843877)) (node (lf 3293461) (lf 1044926379994775590) (lf 3293461) (lf 3293461))) (node (node (lf 10551960965571011592206) (lf 6641602569237720039448) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 110514274869385) (lf 98967589650476) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803301) (lf 15571083368) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391821) (lf 1044939579771912254) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 1143997876691820568) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1080958476085461020) (lf 57727649128457) (lf 57727649128457)) (node (lf 15101206735) (lf 7600923348458071916596) (lf 15101206735) (lf 15101206735)) (node (lf 16577896691) (lf 10738581518) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476885643) (lf 13826023502) (lf 11476885643) (lf 11476885643)) (node (lf 103915996995733) (lf 6641584558137745408030) (lf 103915996995733) (lf 103915996995733)) (node (lf 680011) (lf 9298276011418640646208) (lf 680011) (lf 680011)) (node (lf 1144052860663513322) (lf 1540256) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1237015) (lf 1117015865977405536) (lf 1237015) (lf 1237015)) (node (lf 175926223028280) (lf 9298167906335885885470) (lf 175926223028280) (lf 175926223028280)) (node (lf 1925283) (lf 1310815) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 97867943788586) (lf 3490079) (lf 3490079))) (node (node (lf 123705863954585) (lf 7379508360984463310872) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663051) (lf 8265060173910305767468) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 8560027915313891016712) (lf 1925227) (lf 1925227)) (node (lf 3375457) (lf 130855843250256) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 112161125400604) (lf 13221666949) (lf 13221666949)) (node (lf 128654337392778) (lf 900818886352863260) (lf 128654337392778) (lf 128654337392778)) (node (lf 134155184308420) (lf 918839889314283584) (lf 134155184308420) (lf 134155184308420)) (node (lf 139104933028069) (lf 6567779561946705330196) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 13758734477) (lf 918841538447507508) (lf 13758734477) (lf 13758734477)) (node (lf 105015642742935) (lf 109961766567966) (lf 105015642742935) (lf 105015642742935)) (node (lf 1810525) (lf 9372081008709192351820) (lf 1810525) (lf 1810525)) (node (lf 14093884494345342271550) (lf 93469494558756) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 10330428896601853558792) (lf 810731499300290584) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681079912863791333380) (lf 138549740404776) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876133) (lf 122608164356138) (lf 1876133) (lf 1876133)) (node (lf 3309867) (lf 458800) (lf 3309867) (lf 3309867))) (node (node (lf 1466531) (lf 8855301930079440338968) (lf 1466531) (lf 1466531)) (node (lf 13758980293) (lf 15033876576) (lf 13758980293) (lf 13758980293)) (node (lf 16980467885) (lf 9127264264) (lf 16980467885) (lf 16980467885)) (lf 3375473))) (node (node (node (lf 1122313) (lf 900827138461597726) (lf 1122313) (lf 1122313)) (node (lf 62125695672361) (lf 918839882200645660) (lf 62125695672361) (lf 62125695672361)) (node (lf 103367511432038938879508502) (lf 1135030263614505056) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712130791) (lf 1098959680723943444) (lf 16712130791) (lf 16712130791))) (node (node (lf 14026924169) (lf 138551552819324) (lf 14026924169) (lf 14026924169)) (node (lf 66524816023577) (lf 9371756724247253647390) (lf 66524816023577) (lf 66524816023577)) (node (lf 778271) (lf 1044957718224109576) (lf 778271) (lf 778271)) (node (lf 3547567) (lf 855787294299766820) (lf 3547567) (lf 3547567))) (node (node (lf 972865490711134344) (lf 7379409281792660979736) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 13893165191) (lf 8265006128515753967656) (lf 13893165191) (lf 13893165191)) (node (lf 15503777959) (lf 122608297689144) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 1044938479589195826) (lf 3375425) (lf 3375425))) (node (node (lf 8412526037914533249156) (lf 9372026936926361485336) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 100949364644900102929465358) (lf 138551887888456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135035764260307116) (lf 765699906978791436) (lf 1135035764260307116) (lf 1135035764260307116)) (lf 3391869)))) (node (node (node (node (lf 1597573) (lf 10939990040) (lf 1597573) (lf 1597573)) (node (lf 57727649128487) (lf 864783491727163420) (lf 57727649128487) (lf 57727649128487)) (node (lf 62127843418185) (lf 139654620758136) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 1098955282677366796) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1006739467) (lf 1008900885470511148) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 1117005965339246620) (lf 31339638579237) (lf 31339638579237)) (node (lf 1777865) (lf 8265069192104676802624) (lf 1777865) (lf 1777865)) (node (lf 136905708339416) (lf 103365502828586) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 15944596496403) (lf 1135017070347386952) (lf 15944596496403) (lf 15944596496403)) (node (lf 106115691372703) (lf 8855337962174994251806) (lf 106115691372703) (lf 106115691372703)) (node (lf 106994141370981130044981282) (lf 1044957718626762766) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473689) (lf 11140530214) (lf 3473689) (lf 3473689))) (node (node (lf 88521357615255) (lf 12215058456) (lf 88521357615255) (lf 88521357615255)) (node (lf 114912455598217) (lf 123156845821996) (lf 114912455598217) (lf 114912455598217)) (node (lf 136904835899561) (lf 6051162634893771505672) (lf 136904835899561) (lf 136904835899561)) (node (lf 3440975) (lf 1044942878306795588) (lf 3440975) (lf 3440975)))) (node (node (node (lf 2483134469) (lf 107212987154460) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 1490972) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432137) (lf 9298023803242437673012) (lf 14027432137) (lf 14027432137)) (node (lf 16846315699) (lf 846770197963816974) (lf 16846315699) (lf 16846315699))) (node (node (lf 42333143932939) (lf 16644333688) (lf 42333143932939) (lf 42333143932939)) (node (lf 134702322573461) (lf 7527028273677414498334) (lf 134702322573461) (lf 134702322573461)) (node (lf 614427) (lf 9371864833728054919240) (lf 614427) (lf 614427)) (node (lf 1711436586065756252) (lf 1071984265401319528) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 10268893331) (lf 1144037463741677664) (lf 10268893331) (lf 10268893331)) (node (lf 106115691421857) (lf 9298275992726942973982) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 122608164306980) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 882808892466692138) (lf 3227941) (lf 3227941))) (node (node (lf 12953329817) (lf 9371756720948718764056) (lf 12953329817) (lf 12953329817)) (node (lf 15772262603) (lf 12215287860) (lf 15772262603) (lf 15772262603)) (node (lf 2056427) (lf 747672308692598792) (lf 2056427) (lf 2056427)) (lf 3490145))) (node (node (node (lf 1006706695) (lf 131954482479132) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 1116991671687872540) (lf 24741897609229) (lf 24741897609229)) (node (lf 134155184144532) (lf 1116998272918945856) (lf 134155184144532) (lf 134155184144532)) (node (lf 136905641205941) (lf 90169885884436) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1216014781350232070) (lf 1135014320561684532) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 1107989974220161174) (lf 131951999451166) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369933) (lf 9372081019704308629600) (lf 8389369933) (lf 8389369933)) (node (lf 140204578824383) (lf 1044925280483147812) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 10330573028832560971784) (lf 918817891967795224) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 112713432342661) (lf 7379508369780556333096) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 1099000916034355242) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 1540144) (lf 3244337) (lf 3244337))) (node (node (lf 88253503491431971867082756) (lf 8855337958876459368472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14832771277) (lf 17047142526) (lf 14832771277) (lf 14832771277)) (node (lf 16175112365) (lf 12617580552) (lf 16175112365) (lf 16175112365)) (lf 3506545))) (node (node (node (lf 79791760605869319544422404) (lf 1116982328389730334) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11216124835161333661736) (lf 1116998268757737500) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777815) (lf 1135043457754038392) (lf 1777815) (lf 1777815)) (node (lf 17114783975) (lf 12617678868) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027071629) (lf 900827140743299136) (lf 14027071629) (lf 14027071629)) (node (lf 1414197357364789274) (lf 927841589400289310) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 1826975) (lf 1004380791624548364) (lf 1826975) (lf 1826975)) (node (lf 3293449) (lf 1098981674178215972) (lf 3293449) (lf 3293449))) (node (node (lf 237595) (lf 9150296712871999160344) (lf 237595) (lf 237595)) (node (lf 57729259986953) (lf 9371810772940340330536) (lf 57729259986953) (lf 57729259986953)) (node (lf 66528037642281) (lf 122609506680912) (lf 66528037642281) (lf 66528037642281)) (node (lf 3506497) (lf 104466221613112) (lf 3506497) (lf 3506497))) (node (node (lf 10847144904496058220550) (lf 774706000279355420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131405666967695) (lf 131955086458956) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573222) (lf 6567779557548658819084) (lf 13503584177088541573222) (lf 13503584177088541573222)) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 864780748853870616) (lf 1597575) (lf 1597575)) (node (lf 31339370061861) (lf 1080956277062172700) (lf 31339370061861) (lf 31339370061861)) (node (lf 12396716473473078755400) (lf 927841590876684340) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 1657386792662138960) (lf 855787292689154060) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 5033517067) (lf 13087703092) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412517) (lf 1144037459110920220) (lf 64324987412517) (lf 64324987412517)) (node (lf 16711950553) (lf 9371873836529263165504) (lf 16711950553) (lf 16711950553)) (node (lf 1024123) (lf 103366039699506) (lf 1024123) (lf 1024123))) (node (node (lf 99516071190675) (lf 1117004870861127756) (lf 99516071190675) (lf 99516071190675)) (node (lf 105565935550622) (lf 7600977379558972555294) (lf 105565935550622) (lf 105565935550622)) (node (lf 1876163) (lf 1044957719029415956) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 127554489745446) (lf 3391773) (lf 3391773))) (node (node (lf 105014166282383) (lf 113259898847256) (lf 105014166282383) (lf 105014166282383)) (node (lf 128107668971721) (lf 8264952087519248678956) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789159081) (lf 8781289765007005958152) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211601) (lf 1099005865044639848) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 107213926793244) (lf 9463472261) (lf 9463472261)) (node (lf 1044928033423917192) (lf 13825064988) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 132506252353737) (lf 8855446060660679245876) (lf 132506252353737) (lf 132506252353737)) (node (lf 68727597867061) (lf 114358739402766) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 9887797121270128132100) (lf 17046986878) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 134702322458773) (lf 9297915704756752678942) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810635) (lf 9298276015816687157320) (lf 1810635) (lf 1810635)) (node (lf 16980598973) (lf 747687701318516772) (lf 16980598973) (lf 16980598973))) (node (node (lf 10671546515) (lf 1135043458626453624) (lf 10671546515) (lf 10671546515)) (node (lf 12953567392) (lf 98967321215016) (lf 12953567392) (lf 12953567392)) (node (lf 7852564517) (lf 122606687027238) (lf 7852564517) (lf 7852564517)) (node (lf 3162407) (lf 104465013653546) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880453079192) (lf 1008906382290452504) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8634004080183119200394) (lf 123157382692916) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943819) (lf 74770549178376) (lf 16040943819) (lf 16040943819)) (lf 3178857))) (node (node (node (lf 10134560903) (lf 756694358199435294) (lf 10134560903) (lf 10134560903)) (node (lf 12684992683) (lf 109963377180700) (lf 12684992683) (lf 12684992683)) (node (lf 729111) (lf 1135017069474971720) (lf 729111) (lf 729111)) (node (lf 16980549813) (lf 81367618945044) (lf 16980549813) (lf 16980549813))) (node (node (lf 13892706439) (lf 109964250497096) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542185) (lf 819754098831556638) (lf 35737953542185) (lf 35737953542185)) (node (lf 15101305037) (lf 14966587475) (lf 15101305037) (lf 15101305037)) (node (lf 1148553160883421374) (lf 801730897383931940) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88520954912905) (lf 1116976278524887064) (lf 88520954912905) (lf 88520954912905)) (node (lf 13758931077) (lf 9371756729744811786280) (lf 13758931077) (lf 13758931077)) (node (lf 16040927463) (lf 14966816816) (lf 16040927463) (lf 16040927463)) (node (lf 3309875) (lf 1044949469739221040) (lf 3309875) (lf 3309875))) (node (node (lf 99517413531813) (lf 9298077831044803428376) (lf 99517413531813) (lf 99517413531813)) (node (lf 14832738445) (lf 123158187999296) (lf 14832738445) (lf 14832738445)) (node (lf 16980418765) (lf 130851011411976) (lf 16980418765) (lf 16980418765)) (lf 3424633))) (node (node (node (lf 11342520455) (lf 1144021518340046878) (lf 11342520455) (lf 11342520455)) (node (lf 11216124835161333661736) (lf 927851479636181020) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 2023623) (lf 7600959383852160712768) (lf 2023623) (lf 2023623)) (node (lf 2039929) (lf 765702107344224292) (lf 2039929) (lf 2039929))) (node (node (lf 114358739894408) (lf 1008911880586788928) (lf 114358739894408) (lf 114358739894408)) (node (lf 139101174472885) (lf 1135007172259708958) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 122604942196748) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3244301) (lf 8781587017975575740452) (lf 3244301) (lf 3244301))) (node (node (lf 86871821664394) (lf 6641584554839210524696) (lf 86871821664394) (lf 86871821664394)) (node (lf 57729796874249) (lf 8855364989270316662824) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751488355205487591464) (lf 1827004) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227973) (lf 1540152) (lf 3227973) (lf 3227973))) (node (node (lf 819747502366670982) (lf 864777994168942620) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8191291231262545068174) (lf 123159127523406) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203907735783) (lf 8560027917512914272268) (lf 140203907735783) (lf 140203907735783)) (lf 3441023))))) (node (node (node (node (node (lf 90119) (lf 107212584484888) (lf 90119) (lf 90119)) (node (lf 1384489) (lf 1080950779503951900) (lf 1384489) (lf 1384489)) (node (lf 44535523156041) (lf 136354475212896) (lf 44535523156041) (lf 44535523156041)) (node (lf 9372026984762366017742) (lf 846770197829599244) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13490004101) (lf 900812289283219496) (lf 13490004101) (lf 13490004101)) (node (lf 133602945163411) (lf 927853678659469340) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288969) (lf 9371846814931498893376) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466033208) (lf 1071946882005975076) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10134659219) (lf 1144021520621748288) (lf 10134659219) (lf 10134659219)) (node (lf 138551351550124) (lf 8265006123018195828766) (lf 138551351550124) (lf 138551351550124)) (node (lf 1013431976714764448) (lf 1099000914021089292) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3293455) (lf 91263223595046) (lf 3293455) (lf 3293455))) (node (node (lf 10478164980977407000588) (lf 9150341748868272947224) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135754527527676485861384) (lf 9372026945722454507560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 136904835915977) (lf 1071984269629177960) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457353) (lf 16375513144) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597587) (lf 1080971123154092056) (lf 1597587) (lf 1597587)) (node (lf 57727112224777) (lf 900814488306286620) (lf 57727112224777) (lf 57727112224777)) (node (lf 132505178595529) (lf 1144014372990861364) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175145169) (lf 104463000387596) (lf 16175145169) (lf 16175145169))) (node (node (lf 10403045515) (lf 13423370312) (lf 10403045515) (lf 10403045515)) (node (lf 64324987297813) (lf 1144050653250650140) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 9150666030031676768320) (lf 761931) (lf 761931)) (node (lf 16980599019) (lf 1310776) (lf 16980599019) (lf 16980599019))) (node (node (lf 12147957909) (lf 1135020366734786638) (lf 12147957909) (lf 12147957909)) (node (lf 139650796011678) (lf 9150512888952648220702) (lf 139650796011678) (lf 139650796011678)) (node (lf 1892515) (lf 127558315409512) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 11408900138) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140077751713934) (lf 139648178307096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8560262138234951729288) (lf 7600959372857044434988) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9150634525732254580904) (lf 738665108900970504) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3473755) (lf 114361960628286) (lf 3473755) (lf 3473755)))) (node (node (node (lf 11074117765) (lf 105564055535644) (lf 11074117765) (lf 11074117765)) (node (lf 128654404575394) (lf 17046683676) (lf 128654404575394) (lf 128654404575394)) (node (lf 16443449493) (lf 9372062981116543303732) (lf 16443449493) (lf 16443449493)) (node (lf 16980549875) (lf 10738630676) (lf 16980549875) (lf 16980549875))) (node (node (lf 13758472331) (lf 878307492533633076) (lf 13758472331) (lf 13758472331)) (node (lf 1098981675319459988) (lf 98966650126366) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1663131) (lf 9371954907919625748556) (lf 1663131) (lf 1663131)) (node (lf 14093884496544902529118) (lf 765702100364902436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6715326495144419672198) (lf 711652306021744664) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1630403) (lf 123156577386536) (lf 1630403) (lf 1630403)) (node (lf 15638241445) (lf 14966636582) (lf 15638241445) (lf 15638241445)) (node (lf 3162411) (lf 114354578456624) (lf 3162411) (lf 3162411))) (node (node (lf 1351843) (lf 7527136356769936703512) (lf 1351843) (lf 1351843)) (node (lf 100344237589254090412032012) (lf 12886392896) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175161549) (lf 9127198728) (lf 16175161549) (lf 16175161549)) (lf 3162479))) (node (node (node (lf 11208417415) (lf 100066498166814) (lf 11208417415) (lf 11208417415)) (node (lf 12684992653) (lf 138550679928860) (lf 12684992653) (lf 12684992653)) (node (lf 974919) (lf 1144026467752984652) (lf 974919) (lf 974919)) (node (lf 8523800691) (lf 9002812830075578630164) (lf 8523800691) (lf 8523800691))) (node (node (lf 10805698701) (lf 131953610063939) (lf 10805698701) (lf 10805698701)) (node (lf 66524279119897) (lf 8855247890182446678046) (lf 66524279119897) (lf 66524279119897)) (node (lf 794719) (lf 122604673761288) (lf 794719) (lf 794719)) (node (lf 3293443) (lf 1044925280483213348) (lf 3293443) (lf 3293443))) (node (node (lf 7969714099905612644488) (lf 6641539518842936737816) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 15503794375) (lf 7379562412976084877352) (lf 15503794375) (lf 15503794375)) (node (lf 16040911047) (lf 130856849883184) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 1098976173398360114) (lf 3506491) (lf 3506491))) (node (node (lf 6641602578041397330052) (lf 9371954879332323426328) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 61028197556239) (lf 123158724870216) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135039063198040236) (lf 9002677717688710758412) (lf 1135039063198040236) (lf 1135039063198040236)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 878294296514854936) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 11274616860) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434569) (lf 138554572243056) (lf 62127843434569) (lf 62127843434569)) (node (lf 1144046262788341966) (lf 76969572433932) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 110512261243017) (lf 1144006675268616232) (lf 110512261243017) (lf 110512261243017)) (node (lf 1089970077883973778) (lf 1135019264605519900) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973286937) (lf 9150503900445091135552) (lf 5973286937) (lf 5973286937)) (node (lf 136905708437736) (lf 1044926383753330726) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 12013756563) (lf 1080973874818842696) (lf 12013756563) (lf 12013756563)) (node (lf 8523358271) (lf 9371810767442782191646) (lf 8523358271) (lf 8523358271)) (node (lf 876645) (lf 122608164126734) (lf 876645) (lf 876645)) (node (lf 3375385) (lf 11140464678) (lf 3375385) (lf 3375385))) (node (node (lf 10551960982613777399830) (lf 9150359763266782461976) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 128107132035271) (lf 12215222316) (lf 128107132035271) (lf 128107132035271)) (node (lf 132506789388489) (lf 15973736558) (lf 132506789388489) (lf 132506789388489)) (node (lf 3457357) (lf 1098982775300456510) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 1143997876692082712) (lf 2483101701) (lf 2483101701)) (node (lf 57728185999369) (lf 1116987273641295900) (lf 57728185999369) (lf 57728185999369)) (node (lf 16174948559) (lf 8265006135112823734324) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 6125057700878335901710) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 15033720928) (lf 13624500363) (lf 13624500363)) (node (lf 134702859460787) (lf 819747501761691678) (lf 134702859460787) (lf 134702859460787)) (node (lf 1007699) (lf 9372062987713613070400) (lf 1007699) (lf 1007699)) (node (lf 2072701) (lf 12751994942) (lf 2072701) (lf 2072701))) (node (node (lf 2080579607) (lf 1135030259721961507) (lf 2080579607) (lf 2080579607)) (node (lf 175926223028272) (lf 9371954882630858309662) (lf 175926223028272) (lf 175926223028272)) (node (lf 1990851) (lf 1004393987374891044) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 103365501976618) (lf 3522847) (lf 3522847))) (node (node (lf 12953329823) (lf 8264952076524132401176) (lf 12953329823) (lf 12953329823)) (node (lf 5302231115) (lf 8265069181109560524844) (lf 5302231115) (lf 5302231115)) (node (lf 7449960491) (lf 8781388844198808289288) (lf 7449960491) (lf 7449960491)) (node (lf 3408225) (lf 134154378182736) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221798021) (lf 112163272884252) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 918833285130780700) (lf 1417261) (lf 1417261)) (node (lf 120960776175764) (lf 927847088569040960) (lf 120960776175764) (lf 120960776175764)) (node (lf 16980582645) (lf 738671706507608084) (lf 16980582645) (lf 16980582645))) (node (node (lf 918828891447050372) (lf 1008913530995081268) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 135802505322663) (lf 112160789856286) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510321741) (lf 9150666047623862812768) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 801730896981262372) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573011789929414664) (lf 100065758904344) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11953940559313576148996) (lf 139649252048936) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443547845) (lf 1004410480452206634) (lf 16443547845) (lf 16443547845)) (node (lf 3326251) (lf 107764756545584) (lf 3326251) (lf 3326251))) (node (node (lf 1351717) (lf 9150449835259330035736) (lf 1351717) (lf 1351717)) (node (lf 13758980237) (lf 16107618416) (lf 13758980237) (lf 13758980237)) (node (lf 15772262573) (lf 882808890184990728) (lf 15772262573) (lf 15772262573)) (lf 3441009))) (node (node (node (lf 40134926082057) (lf 918841536971112478) (lf 40134926082057) (lf 40134926082057)) (node (lf 62126769446957) (lf 927847081589604380) (lf 62126769446957) (lf 62126769446957)) (node (lf 1827033) (lf 1144037462869262432) (lf 1827033) (lf 1827033)) (node (lf 16712130743) (lf 9932570644) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027071631) (lf 139650191876222) (lf 14027071631) (lf 14027071631)) (node (lf 66524279021593) (lf 864791194616987678) (lf 66524279021593) (lf 66524279021593)) (node (lf 1843423) (lf 1099000913752653832) (lf 1843423) (lf 1843423)) (node (lf 3178761) (lf 882808892064038948) (lf 3178761) (lf 3178761))) (node (node (lf 972865490711117960) (lf 7526983234382605828120) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15503777927) (lf 8855301938875533361192) (lf 15503777927) (lf 15503777927)) (node (lf 9076870068535266164902) (lf 127558314950712) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408193) (lf 1098981675117740082) (lf 3408193) (lf 3408193))) (node (node (lf 8412526040113556504708) (lf 9372062965723380514840) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 100949364644900102929432590) (lf 139651399532616) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039062795190444) (lf 87970325856268) (lf 1135039062795190444) (lf 1135039062795190444)) (lf 3416479)))) (node (node (node (node (lf 1138823) (lf 13087473688) (lf 1138823) (lf 1138823)) (node (lf 31338833174537) (lf 900812289282998300) (lf 31338833174537) (lf 31338833174537)) (node (lf 62128917192781) (lf 139654889193596) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913457) (lf 9395634188) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 2885787659) (lf 1008913530458210348) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 1135020364117164060) (lf 31339638579221) (lf 31339638579221)) (node (lf 2040025) (lf 8855365002464456196160) (lf 2040025) (lf 2040025)) (node (lf 136905574121688) (lf 11409817642) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 29139004497941) (lf 1144024269602144328) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200686117047) (lf 9150485867354883948574) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892581) (lf 14966439950) (lf 1892581) (lf 1892581)) (node (lf 3490073) (lf 1044938478783889446) (lf 3490073) (lf 3490073))) (node (node (lf 88521357615247) (lf 105563317338136) (lf 88521357615247) (lf 88521357615247)) (node (lf 128107668906181) (lf 136350985551916) (lf 128107668906181) (lf 128107668906181)) (node (lf 128108474212521) (lf 7231754255613330292744) (lf 128108474212521) (lf 128108474212521)) (node (lf 3457359) (lf 13154877508) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630618117) (lf 92369915805724) (lf 4630618117) (lf 4630618117)) (node (lf 128104447385737) (lf 12885426204) (lf 128104447385737) (lf 128104447385737)) (node (lf 132506252353741) (lf 9371810779537410097204) (lf 132506252353741) (lf 132506252353741)) (node (lf 1126035163149394098) (lf 12617629710) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 42334217805837) (lf 16644595832) (lf 42334217805837) (lf 42334217805837)) (node (lf 103915996881045) (lf 8264898036627138740254) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007643) (lf 9150593976835685220424) (lf 1007643) (lf 1007643)) (node (lf 208915598884956) (lf 15570567272) (lf 208915598884956) (lf 208915598884956))) (node (node (lf 10671562903) (lf 1117024662070427760) (lf 10671562903) (lf 10671562903)) (node (lf 106115624304800) (lf 9372062969021915398174) (lf 106115624304800) (lf 106115624304800)) (node (lf 7047258181) (lf 1044957720103157796) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 936852087995236394) (lf 3260709) (lf 3260709))) (node (node (lf 15100813465) (lf 864791194214334488) (lf 15100813465) (lf 15100813465)) (node (lf 13758980235) (lf 105565196386356) (lf 13758980235) (lf 13758980235)) (node (lf 1925323) (lf 8560036922513145774088) (lf 1925323) (lf 1925323)) (lf 3514795))) (node (node (node (lf 2617319431) (lf 136352529055772) (lf 2617319431) (lf 2617319431)) (node (lf 26941055082509) (lf 1135006070465789980) (lf 26941055082509) (lf 26941055082509)) (node (lf 729171) (lf 1135012671428460608) (lf 729171) (lf 729171)) (node (lf 16712114357) (lf 6567806583544469602324) (lf 16712114357) (lf 16712114357))) (node (node (lf 10671480971) (lf 1144021519816441908) (lf 10671480971) (lf 10671480971)) (node (lf 1107986125593821334) (lf 136350046027806) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241755165) (lf 9372063014101892137072) (lf 6241755165) (lf 6241755165)) (node (lf 1148555360443678942) (lf 1071946878650023972) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 88520954929301) (lf 927825091356753944) (lf 88520954929301) (lf 88520954929301)) (node (lf 15369576645) (lf 8264952085320225423400) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 14966669354) (lf 7449944167) (lf 7449944167)) (node (lf 3309873) (lf 12751192112) (lf 3309873) (lf 3309873))) (node (node (lf 88255274414894044227608610) (lf 9371846792941266337816) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 14027432077) (lf 109964048269376) (lf 14027432077) (lf 14027432077)) (node (lf 16980517069) (lf 104462731952136) (lf 16980517069) (lf 16980517069)) (lf 3252619))) (node (node (node (lf 9740205152083657170950) (lf 1134996726899245086) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1369155862660481064) (lf 1135012667535654940) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1827015) (lf 1144050657008795768) (lf 1827015) (lf 1827015)) (node (lf 17114783927) (lf 104463537258516) (lf 17114783927) (lf 17114783927))) (node (node (lf 14027071625) (lf 918839888039215168) (lf 14027071625) (lf 14027071625)) (node (lf 1414197357364723738) (lf 1008906382693105694) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1843297) (lf 1004384090159480844) (lf 1843297) (lf 1843297)) (node (lf 3326217) (lf 12617809956) (lf 3326217) (lf 3326217))) (node (node (lf 253979) (lf 9297870665461944008728) (lf 253979) (lf 253979)) (node (lf 57729796874309) (lf 7527172394363048755240) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129453998121) (lf 127555966140499) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522881) (lf 107764756545592) (lf 3522881) (lf 3522881))) (node (node (lf 10847144904496058220550) (lf 10603446300) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131405532717199) (lf 136353133035596) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666995278) (lf 738667308461096972) (lf 13503521126143666995278) (lf 13503521126143666995278)) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 878307490654584856) (lf 1204363) (lf 1204363)) (node (lf 26940786647049) (lf 1134999473395925020) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858317001) (lf 1008906384169500724) (lf 114912858317001) (lf 114912858317001)) (node (lf 13577312605488242360368) (lf 882808890453426188) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 9597722763) (lf 1491107) (lf 9597722763) (lf 9597722763)) (node (lf 64324987412501) (lf 1117024657037197340) (lf 64324987412501) (lf 64324987412501)) (node (lf 15101272217) (lf 8855446067257749012544) (lf 15101272217) (lf 15101272217)) (node (lf 8523833451) (lf 11946688562) (lf 8523833451) (lf 8523833451))) (node (node (lf 10268876947) (lf 1135019267223158860) (lf 10268876947) (lf 10268876947)) (node (lf 139650863194294) (lf 8855355976573503766558) (lf 139650863194294) (lf 139650863194294)) (node (lf 1876131) (lf 122606553661476) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 130853024677926) (lf 3440925) (lf 3440925))) (node (node (lf 8191075032088930599054) (lf 123155503644696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 128107132035209) (lf 9150395803058917769260) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835670185) (lf 78074452492296) (lf 136904835670185) (lf 136904835670185)) (node (lf 3342673) (lf 15570796648) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000343173) (lf 1335324) (lf 10000343173) (lf 10000343173)) (node (lf 127554691580040) (lf 15033171996) (lf 127554691580040) (lf 127554691580040)) (node (lf 15101206729) (lf 9298167918430513791028) (lf 15101206729) (lf 15101206729)) (node (lf 66528306044981) (lf 8781695092272004923406) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 9887797121271134789642) (lf 17047249022) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 846776247694688404) (lf 9371702681051725103134) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056413) (lf 9372062992111659581512) (lf 2056413) (lf 2056413)) (node (lf 16980549821) (lf 747687701855387684) (lf 16980549821) (lf 16980549821))) (node (node (lf 12282159251) (lf 1144050655733727352) (lf 12282159251) (lf 12282159251)) (node (lf 12953551008) (lf 12215189544) (lf 12953551008) (lf 12953551008)) (node (lf 6778560549) (lf 1004407181648838694) (lf 6778560549) (lf 6778560549)) (node (lf 3211559) (lf 97860293378096) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 1116992773347541016) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 131953475846196) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 103363220209672) (lf 16040943787) (lf 16040943787)) (lf 3211625))) (node (node (node (lf 11208302727) (lf 774708756708950046) (lf 11208302727) (lf 11208302727)) (node (lf 11611234445) (lf 112162400469020) (lf 11611234445) (lf 11611234445)) (node (lf 680007) (lf 1144024268729729096) (lf 680007) (lf 680007)) (node (lf 16443547829) (lf 103364025516052) (lf 16443547829) (lf 16443547829))) (node (node (lf 13892837519) (lf 112163273752652) (lf 13892837519) (lf 13892837519)) (node (lf 35737953542169) (lf 7379508364282998194206) (lf 35737953542169) (lf 35737953542169)) (node (lf 16980386013) (lf 1004384089891045384) (lf 16980386013) (lf 16980386013)) (node (lf 9408965512754617893054) (lf 846774597486788644) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 119307817394325) (lf 1134990677302804504) (lf 119307817394325) (lf 119307817394325)) (node (lf 8412634141899923931268) (lf 864791195288076328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577798375) (lf 122608297689136) (lf 16577798375) (lf 16577798375)) (node (lf 3424565) (lf 13959299120) (lf 3424565) (lf 3424565))) (node (node (lf 95119098552453) (lf 9371864807339775852568) (lf 95119098552453) (lf 95119098552453)) (node (lf 8117504253868195217548) (lf 131954281152576) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980418733) (lf 6051171644292049518604) (lf 16980418733) (lf 16980418733)) (lf 3449251))) (node (node (node (lf 13490004103) (lf 13087604776) (lf 13490004103) (lf 13490004103)) (node (lf 1466419) (lf 1008916274136809500) (lf 1466419) (lf 1466419)) (node (lf 1630359) (lf 8265042170506912530496) (lf 1630359) (lf 1630359)) (node (lf 66528440393785) (lf 90170691289124) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 114359947870348) (lf 1008913531800387648) (lf 114359947870348) (lf 114359947870348)) (node (lf 139101174472877) (lf 1144014371514466334) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348688) (lf 122608164110348) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3293453) (lf 114360215797796) (lf 3293453) (lf 3293453))) (node (node (lf 1279038238836817932) (lf 819747501359038488) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754527527676485877828) (lf 8855446054063609479208) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205353373736) (lf 14966833214) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293509) (lf 12751192120) (lf 3293509) (lf 3293509))) (node (node (lf 1035927981128999074) (lf 900806791724777500) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8781650092566125297806) (lf 136353267253326) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192058063) (lf 8781388846397831544844) (lf 132507192058063) (lf 132507192058063)) (lf 3473791))))) (node (node (node (node (node (lf 155659) (lf 734173610880778264) (lf 155659) (lf 155659)) (node (lf 26940786663461) (lf 1116979577059786780) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750412365) (lf 138553498501216) (lf 53331750412365) (lf 53331750412365)) (node (lf 1144046262788374758) (lf 9002776796880513089548) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11342651529) (lf 1008898686447255592) (lf 11342651529) (lf 11342651529)) (node (lf 819754100241744018) (lf 1008918473160097820) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8120967257) (lf 7600977398250670227520) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543862660726840) (lf 1098968479770247204) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10403094675) (lf 918844288233209928) (lf 10403094675) (lf 10403094675)) (node (lf 138551150149804) (lf 8855301933377975222302) (lf 138551150149804) (lf 138551150149804)) (node (lf 1013431976714698912) (lf 14966423564) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3326223) (lf 103365233475622) (lf 3326223) (lf 3326223))) (node (node (lf 1279072873654419468) (lf 9371702677753190219800) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 114912455614661) (lf 9298275998224501112872) (lf 114912455614661) (lf 114912455614661)) (node (lf 136904835915945) (lf 1099005867393450088) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539273) (lf 882809993186279486) (lf 3539273) (lf 3539273)))) (node (node (node (lf 7158066364012550996100) (lf 1116999920173121560) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339370061833) (lf 918828887084204060) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027448521) (lf 7379562419573154644020) (lf 14027448521) (lf 14027448521)) (node (lf 132507124957392) (lf 127552744914956) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 11476787339) (lf 13691543628) (lf 11476787339) (lf 11476787339)) (node (lf 11363716797751741415444) (lf 1144052852273938460) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 1007709) (lf 9298239982621621616704) (lf 1007709) (lf 1007709)) (node (lf 17114816755) (lf 104466222415934) (lf 17114816755) (lf 17114816755))) (node (node (lf 12147925125) (lf 1080987066810892384) (lf 12147925125) (lf 12147925125)) (node (lf 1581121) (lf 9298086841542593069086) (lf 1581121) (lf 1581121)) (node (lf 1990891) (lf 130852622024787) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 801734195918815274) (lf 3408159) (lf 3408159))) (node (node (lf 10805829785) (lf 819754098428903448) (lf 10805829785) (lf 10805829785)) (node (lf 8560262142083443769480) (lf 8265042159511796252716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579047833768) (lf 846766899026231304) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490139) (lf 130854635290686) (lf 3490139) (lf 3490139)))) (node (node (node (lf 13221601413) (lf 107215269134364) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 100067638149148) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 16443482261) (lf 9372080995515052818484) (lf 16443482261) (lf 16443482261)) (node (lf 139104664576181) (lf 6272631656766815633428) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 11610988677) (lf 900827139937992756) (lf 11610988677) (lf 11610988677)) (node (lf 105015642841255) (lf 12215107614) (lf 105015642841255) (lf 105015642841255)) (node (lf 2056347) (lf 9372026965513663807564) (lf 2056347) (lf 2056347)) (node (lf 14093884496544902398014) (lf 846770199440212004) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1253401) (lf 756688302966538264) (lf 1253401) (lf 1253401)) (node (lf 1663171) (lf 131952670539816) (lf 1663171) (lf 1663171)) (node (lf 2007269) (lf 122606955397162) (lf 2007269) (lf 2007269)) (node (lf 3195179) (lf 127550328602672) (lf 3195179) (lf 3195179))) (node (node (lf 1368227) (lf 7600923333064909127704) (lf 1368227) (lf 1368227)) (node (lf 12249052438445024641036) (lf 13423263816) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16175161517) (lf 103363220275208) (lf 16175161517) (lf 16175161517)) (lf 3285391))) (node (node (node (lf 13356032135) (lf 107214598815774) (lf 13356032135) (lf 13356032135)) (node (lf 846771849111306380) (lf 139650191573020) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 581655) (lf 1144027567264612430) (lf 581655) (lf 581655)) (node (lf 16712130803) (lf 97866467393556) (lf 16712130803) (lf 16712130803))) (node (node (lf 14026924173) (lf 136351656992888) (lf 14026924173) (lf 14026924173)) (node (lf 35737953443865) (lf 9150395795362336374814) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 122608164077576) (lf 778319) (lf 778319)) (node (lf 3318163) (lf 1098968476816965668) (lf 3318163) (lf 3318163))) (node (node (lf 972865490711134356) (lf 819742003800817688) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 13490512007) (lf 7527136365566029725736) (lf 13490512007) (lf 13490512007)) (node (lf 16040911015) (lf 134155384815664) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 11945836594) (lf 3522875) (lf 3522875))) (node (node (lf 8412526040113757855906) (lf 9150666008041444212760) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100949364644900102929465414) (lf 131954818023496) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1080992568731861164) (lf 81373255860236) (lf 1080992568731861164) (lf 1080992568731861164)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 774708756306296856) (lf 1204357) (lf 1204357)) (node (lf 31339370061863) (lf 810740295393411100) (lf 31339370061863) (lf 31339370061863)) (node (lf 62128917192783) (lf 139654083887216) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144045712696983758) (lf 103363488645132) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 7379454317793297612932) (lf 810742501865848876) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1089971177395601554) (lf 1144026463994478620) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8120901657) (lf 9298077853035035983936) (lf 8120901657) (lf 8120901657)) (node (lf 136905708437720) (lf 11141382182) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 801725406134829203) (lf 1117002671837872200) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 69823350956063) (lf 7527172388865490616350) (lf 69823350956063) (lf 69823350956063)) (node (lf 876647) (lf 1004410478573158414) (lf 876647) (lf 876647)) (node (lf 3408153) (lf 103365233541158) (lf 3408153) (lf 3408153))) (node (node (lf 10551960982613777399822) (lf 9371720692151699734552) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 114912455614601) (lf 105564659515436) (lf 114912455614601) (lf 114912455614601)) (node (lf 132506789388457) (lf 16376389748) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359055) (lf 12752224318) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4630585349) (lf 1144021517937393688) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 1144008871808172060) (lf 92919941079177) (lf 92919941079177)) (node (lf 123709085556937) (lf 8855301945472603127860) (lf 123709085556937) (lf 123709085556937)) (node (lf 16443662515) (lf 7231862345302922264590) (lf 16443662515) (lf 16443662515))) (node (node (lf 7453250302387237781643) (lf 15033983072) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 99517816152213) (lf 7084306415907579953182) (lf 99517816152213) (lf 99517816152213)) (node (lf 679963) (lf 9372081002112122585152) (lf 679963) (lf 679963)) (node (lf 1711436586065756252) (lf 13154648132) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 2080563219) (lf 1135030259721961539) (lf 2080563219) (lf 2080563219)) (node (lf 1441187619047669808) (lf 9150666011339979096094) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990819) (lf 122606552743972) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 1098971775351849002) (lf 3178789) (lf 3178789))) (node (node (lf 15100813471) (lf 8855247886883911794712) (lf 15100813471) (lf 15100813471)) (node (lf 5167996939) (lf 9372026947921477763116) (lf 5167996939) (lf 5167996939)) (node (lf 7181262891) (lf 90169080578056) (lf 7181262891) (lf 7181262891)) (node (lf 3440993) (lf 130857453863016) (lf 3440993) (lf 3440993)))) (node (node (node (lf 7231862348606289805445) (lf 123156241842204) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 1008905279020367900) (lf 26941055131685) (lf 26941055131685)) (node (lf 134155184308372) (lf 1008911881861857344) (lf 134155184308372) (lf 134155184308372)) (node (lf 139104933028021) (lf 846766899831537684) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1171471) (lf 1080971125033140276) (lf 1171471) (lf 1171471)) (node (lf 855784546461073558) (lf 113260301500446) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389402717) (lf 9298276029010826690656) (lf 8389402717) (lf 8389402717)) (node (lf 140204578889967) (lf 90163711967268) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10330573028832560988180) (lf 864774695634042904) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 11953940561512599404548) (lf 819754099502645288) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547813) (lf 1004417077522071594) (lf 16443547813) (lf 16443547813)) (node (lf 3178801) (lf 114361826410544) (lf 3178801) (lf 3178801))) (node (node (lf 29140078370853) (lf 9298023787849274884120) (lf 29140078370853) (lf 29140078370853)) (node (lf 14027432133) (lf 16644489336) (lf 14027432133) (lf 14027432133)) (node (lf 16980517093) (lf 936852085713534984) (lf 16980517093) (lf 16980517093)) (lf 3457393))) (node (node (node (lf 9740061028098481635332) (lf 1008895937332641822) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 62126769446953) (lf 1008911876090232860) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777863) (lf 1135039059707527280) (lf 1777863) (lf 1777863)) (node (lf 17114783987) (lf 855787293226024980) (lf 17114783987) (lf 17114783987))) (node (node (lf 10805682313) (lf 139651064447102) (lf 10805682313) (lf 10805682313)) (node (lf 11511308765289616048152) (lf 900819991636017182) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1827023) (lf 9127485448) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 936852087592583204) (lf 3211529) (lf 3211529))) (node (node (lf 1269787) (lf 8264852997332330070040) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 9150449844055423057960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 1826872) (lf 1908841) (lf 1908841)) (node (lf 3440961) (lf 12617924658) (lf 3440961) (lf 3440961))) (node (node (lf 1324080283297005574) (lf 9372080980121890029592) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 131405666967751) (lf 113263388508236) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 10738565132) (lf 1957999) (lf 1957999)) (lf 3441021)))) (node (node (node (node (lf 1204359) (lf 878300893584719896) (lf 1204359) (lf 1204359)) (node (lf 57728185999399) (lf 918826688060915740) (lf 57728185999399) (lf 57728185999399)) (node (lf 62128917192777) (lf 864791196093382708) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856716849) (lf 97865930522636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5033271307) (lf 1144008874291871788) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864371) (lf 1117015860944044060) (lf 64325255864371) (lf 64325255864371)) (node (lf 1777817) (lf 9150512907644345892928) (lf 1777817) (lf 1777817)) (node (lf 2056315) (lf 12617777200) (lf 2056315) (lf 2056315))) (node (node (lf 29139004465157) (lf 927853686511222860) (lf 29139004465157) (lf 29139004465157)) (node (lf 140200686117023) (lf 9298059819944828796958) (lf 140200686117023) (lf 140200686117023)) (node (lf 1925349) (lf 1004392886789505044) (lf 1925349) (lf 1925349)) (node (lf 3522841) (lf 12617826342) (lf 3522841) (lf 3522841))) (node (node (lf 105014166282395) (lf 109961363914776) (lf 105014166282395) (lf 105014166282395)) (node (lf 119310502109321) (lf 138550008840236) (lf 119310502109321) (lf 119310502109321)) (node (lf 136905372803273) (lf 6051171642093026263048) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490127) (lf 1044949475376562256) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2483200005) (lf 107213658325020) (lf 2483200005) (lf 2483200005)) (node (lf 92919873962120) (lf 13422362652) (lf 92919873962120) (lf 92919873962120)) (node (lf 15101206733) (lf 9150503893848021368884) (lf 15101206733) (lf 15101206733)) (node (lf 2007157) (lf 8781532962685419290638) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997285959254020) (lf 16912769148) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 134702859460773) (lf 8855193846986918133790) (lf 134702859460773) (lf 134702859460773)) (node (lf 104576584825608356753915930) (lf 9298167929425630068808) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 208915598835804) (lf 15973220462) (lf 208915598835804) (lf 208915598835804))) (node (node (lf 10268893319) (lf 1135039060579942512) (lf 10268893319) (lf 10268893319)) (node (lf 12953567420) (lf 9372080983420424912926) (lf 12953567420) (lf 12953567420)) (node (lf 7047258149) (lf 14966620196) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 1044938479052324906) (lf 3309861) (lf 3309861))) (node (node (lf 123708011454617) (lf 900819991233363992) (lf 123708011454617) (lf 123708011454617)) (node (lf 15772278987) (lf 112162266251316) (lf 15772278987) (lf 15772278987)) (node (lf 1925291) (lf 91268592222216) (lf 1925291) (lf 1925291)) (lf 3539297))) (node (node (node (lf 2617368583) (lf 138551552344092) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 1144013269854748700) (lf 95119232770189) (lf 95119232770189)) (node (lf 729159) (lf 1144019870683217984) (lf 729159) (lf 729159)) (node (lf 16980549861) (lf 765693304271880212) (lf 16980549861) (lf 16980549861))) (node (node (lf 13892706443) (lf 105565331415104) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220062870) (lf 138549069316126) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8389369885) (lf 9372081028500401651824) (lf 8389369885) (lf 8389369885)) (node (lf 1148555360443547838) (lf 1098968476816900132) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 84122774184073) (lf 1008889885857382424) (lf 84122774184073) (lf 84122774184073)) (node (lf 13490495621) (lf 8855247895680004816936) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 122607492284464) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 936856480001851440) (lf 3162419) (lf 3162419))) (node (node (lf 88255274378863047984037892) (lf 8265060162915189489688) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14832738501) (lf 112163071557696) (lf 14832738501) (lf 14832738501)) (node (lf 16980517037) (lf 114358336749576) (lf 16980517037) (lf 16980517037)) (lf 3375481))) (node (node (node (lf 9740205152083657170948) (lf 1135014319085289502) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1369155863667154988) (lf 1144019866924613660) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 2023647) (lf 1144052856032051324) (lf 2023647) (lf 2023647)) (node (lf 16577781943) (lf 134150351650836) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970460827784) (lf 918841539252813888) (lf 87970460827784) (lf 87970460827784)) (node (lf 11585104751532353863706) (lf 1080963976731164702) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 12986944728738600517712) (lf 1004393985764278284) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3178765) (lf 104464611000356) (lf 3178765) (lf 3178765))) (node (node (lf 10671579283) (lf 9371657641756916432920) (lf 10671579283) (lf 10671579283)) (node (lf 44535120437257) (lf 9298059825442386935848) (lf 44535120437257) (lf 44535120437257)) (node (lf 66527500509225) (lf 130856850522222) (lf 66527500509225) (lf 66527500509225)) (node (lf 3547567) (lf 127555966140472) (lf 3547567) (lf 3547567))) (node (node (lf 100616656707719) (lf 810734797835190300) (lf 100616656707719) (lf 100616656707719)) (node (lf 131405532684431) (lf 138552156323916) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735787) (lf 846766899294666764) (lf 140203907735787) (lf 140203907735787)) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 900827138058944536) (lf 1335435) (lf 1335435)) (node (lf 57727649128485) (lf 1144006672784883740) (lf 57727649128485) (lf 57727649128485)) (node (lf 132505178595533) (lf 1080963978207559732) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194345) (lf 936852085981970444) (lf 16175194345) (lf 16175194345))) (node (node (lf 10403029131) (lf 1597622) (lf 10403029131) (lf 10403029131)) (node (lf 31339638464533) (lf 1135039055815114780) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885001) (lf 9150593972437638709312) (lf 16711885001) (lf 16711885001)) (node (lf 1040507) (lf 12617777208) (lf 1040507) (lf 1040507))) (node (node (lf 12147925139) (lf 1135019269370642508) (lf 12147925139) (lf 12147925139)) (node (lf 1144019871287656606) (lf 9298077834343338311710) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925351) (lf 122606956314666) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 93462246850602) (lf 3473693) (lf 3473693))) (node (node (lf 8191210140627843104918) (lf 131951596797976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8560262142083443769540) (lf 9371756731943835041836) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 87970057486344) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359063) (lf 15973449838) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 1597468) (lf 11074084997) (lf 11074084997)) (node (lf 127554691563656) (lf 16107044892) (lf 127554691563656) (lf 127554691563656)) (node (lf 16174948553) (lf 9371954894725486215220) (lf 16174948553) (lf 16174948553)) (node (lf 139104933028083) (lf 127552879132686) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 81000834017453136196747268) (lf 100067639058484) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1098981675319574692) (lf 94568603549726) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1810587) (lf 9372081006510169096264) (lf 1810587) (lf 1810587)) (node (lf 16980353213) (lf 846768000416923684) (lf 16980353213) (lf 16980353213))) (node (node (lf 10671546503) (lf 1144050657881211000) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 105564391079976) (lf 565315) (lf 565315)) (node (lf 1908965) (lf 1004410480183771174) (lf 1908965) (lf 1908965)) (node (lf 3227943) (lf 103366038798384) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 1135007171857055768) (lf 319523) (lf 319523)) (node (lf 44535388921869) (lf 136351522422836) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 936823494652854280) (lf 16846250155) (lf 16846250155)) (lf 3228009))) (node (node (node (lf 13355786375) (lf 878296495940796446) (lf 13355786375) (lf 13355786375)) (node (lf 103915460010125) (lf 113261912113180) (lf 103915460010125) (lf 103915460010125)) (node (lf 974931) (lf 1008918478931624012) (lf 974931) (lf 974931)) (node (lf 9298276040563618513076) (lf 1098959680723877908) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 113810124955787) (lf 123157517459552) (lf 113810124955787) (lf 113810124955787)) (node (lf 66524816023605) (lf 7527082316872943042590) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810637) (lf 1004392885984198664) (lf 1810637) (lf 1810637)) (node (lf 3227907) (lf 9002812838871671652388) (lf 3227907) (lf 3227907))) (node (node (lf 119307280490633) (lf 1143997876691763224) (lf 119307280490633) (lf 119307280490633)) (node (lf 1630279) (lf 1008906383364194344) (lf 1630279) (lf 1630279)) (node (lf 15638257863) (lf 122608700391472) (lf 15638257863) (lf 15638257863)) (node (lf 3178809) (lf 15570108464) (lf 3178809) (lf 3178809))) (node (node (lf 125905692598437) (lf 9371873814539030609944) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695823) (lf 136352327729216) (lf 1695823) (lf 1695823)) (node (lf 15369609389) (lf 6124958620587021942796) (lf 15369609389) (lf 15369609389)) (lf 3473785))) (node (node (node (lf 92919001325703) (lf 107214598897704) (lf 92919001325703) (lf 92919001325703)) (node (lf 11289920812058490978322) (lf 1080973869248479260) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 2023575) (lf 8855337980866691924032) (lf 2023575) (lf 2023575)) (node (lf 66528306077753) (lf 90170691354660) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 114359947870344) (lf 1116998271643877440) (lf 114359947870344) (lf 114359947870344)) (node (lf 139100905971885) (lf 7379562407478526738462) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457315920) (lf 1004410478438940684) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3162383) (lf 127554355527716) (lf 3162383) (lf 3162383))) (node (node (lf 10478164980977407000588) (lf 7084306412609045069848) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 99135164195684672269221896) (lf 9150593959243499175976) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 136905372803303) (lf 14966882372) (lf 136905372803303) (lf 136905372803303)) (node (lf 3342661) (lf 13959299128) (lf 3342661) (lf 3342661))) (node (node (lf 1035920284480454790) (lf 918821190502694940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8781650092566125265038) (lf 138552290541646) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203907735759) (lf 9002749775282748817420) (lf 140203907735759) (lf 140203907735759)) (lf 3506559))))))
set_option maxRecDepth 524288 in
private def p35627 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1edc0c6872d8eee1cb289ace9f1d520a84740513389b610dc281513189a2122486c814f0f5e44be3ee8710a25b19ac3338530a15742ac0c6512b8fda1fac35a51298ed61dcc3fb87b50e4a1ecc0c684a909f5441e27484d1220d449e2ff83f8a24b13c418b819f098e1b5a878d0f10e49448e1f98608a2431aa43538530a23f010c094801d019944763538634a1c3139420884f88e571cac870832ca23703741fd511989be113a88bc3510895445621083b107b9444e29f85e4a22302c40c1510f8306443605880f6a2171ed43d950858b62187c842510982120a1a883c48921ca13ea882c1730301440e0c09101a1621c3a851c171025a428c0c650ff9f8e053a87ec12d219143ee26e86c0a177162c85d504d8ab614fc82650f988b613ea87bced1053e3d0a329cf6f1dea0a4c7bd46438c86194c29850f58d361aca2fbc5f70bf614c2879c4a302cd43ae27490eaa1e31fdc3d550c389d2430a877c4f3062643b60a0819ea1d713ec3d587f721871c943fa90c2a1d3128c85c50d189d24342862c4d72189435e27690d6a1cf05e406a819ca1cb0cac871c7b321c31ed43b950df893e165c34950dd8f56436e3fb87f4a18b0c3c86250d9891213ea86bc49509b2141286ac6c70fea1fdc869c76b0655434626790a5218e1fac22c87ed0f5a13ea860c4ed2181433e1b183a6a19b1e5c35950cb8fda1faa864c4eb061605d40c647818fda1e02863c4e90d32429436387eb0fda1fe2862c4e90d3242943f587ed0e4e1fe4861c18d08d21b1a860c49b215d42fe2ad86d4a17b1acc27d87978f2e1faa85dc66909e215fc29886a90bee1b5285cc13902cd42de3288fdd0a61192e31f864b0a6142d63da872aa1673f5c0c050b18fda1c6a857c4dd0a0942b63d987b50fc142ae19590a98e4a1fdc3b550a7827219d416950a58d321aca851c18121431c9484fc7f70e3117b627685eca13b19a484dc65521331254347509782f2067a0ebc03903ad425626f83510899424e175848f02a1424605090048e7701c439d87e50dd915a62b585690901423e2de86068d2b19d436b452b838e15ac34a410d8a4e14ac086828ca11b010c066508b8fc242263da8714a10f14fc2d050858a7e179a124c5b701420974124502984e240a439850838d7a151c2f550818ace181a83fc0ab099141f624f8480a023159c2de9011040541ee2db8244a0f311fc0b442b383960aca83bc54d0cbd1d1e2d6907283e7015c0de874703e6142c28781d520ce41ca3a3c1bd0e761cf43f287e70e5e1d1c0ea850d20e541d62ad8606856704241599008a0e70264121507189b2113a837c66d20db127c2ce8690a0d7029c123506989c21b02833c7450e5d1df63d4877ca0cb1cfc3975063819a41861e683db0991417e1b283a6a0bb0424021812886cf0d9c013434d867e0d3282dc1cb0a3e149c1018017051d41661858adaa0af072c00a801d040614841475055812602da829c6110bc541462498480a09f15042d1504d8c3e168a34ac06704011a3634684710d291efe3ea87bea09716c42f246f98fce1be2824c4e30d81411e3a483f72005411639d87e520871d3c13850418a96179281fc5bf099140f635f86bb1f6940ee8118278a073071402482b503d940de249844e8e2f0544375c6eb0e2d40d63ac87d50e9140ce0338480a063156c2d1502f8ab61682816c06103fd40ae37c90298fce1d42803c1c5200d1cfe3f2873a8dc30714026855103d50fde370873e80c70d1403183f70aca0dba813c5e3204b16cc2da84c884e709cc811c73b0fca1d3a810c14305ad407e0e2854f0c5e07b4007828aa03b18bc32f501b8fce1d1a3afc5b7048d1d5e3ab87e50ebd40663a286f6a02f0d0c026855106b9405624a84508e170464373c6e70e151d163f28744a02716dc2f35011802a091a37ec7a90df9403e37d877b8faa1dea806c1c5009a15440f447338faa1cca805c5c1015a0922804c62f0519401e2a7862f051a003c0f650058b7a091a2f6c4d90922140a2f4c5e90a2e17b2801c1c100ae07ca800c7f70e493ffe2a1859e9ffb0bb44da43a980aa0ea27fdc23d046e15142cf4ff9815a13227fbc5310bfa179a7fac0a70b6e092a7f9c5670b62183a7f8c6630d0e0cbc7f7c7db0fba1dba2d4c5a915622c542b98b129fdb1f7c7f5c7d10f093fa62768499087a140a2d4c5a9157215c455b45a98aea15dc59745a78b5214542d34fe789da12442404dab8426081c6d54fe589da126c2824fd189de3f421cac395071212027f1c5bd0c11357e6af84809fc33efc0d28fdf82f2009a1d4c55703e90e8e1d4846f07453f762dd85b909913f6e25081688afb12840b5457b8afa142c2bd4fd982f202ba7ebc71b0f2f1fb43d643c5875a0f12374c6e90f2d3f56092816888c711a423186c69fa713bc1b183b1083a0fea7e8c36307fd3f3e276842f09b614027e6c63305193f2e6d88dbb042e3702306c5bd0495182e306851f0c153f260a88fc78e4a1fdc3864fc5894605aa7e1c6c70e561ed43ff4fc18cee14c20b6c17305e5058e0b6847302c51e6e055824888370ddc1a5841b0ef21f9c3cd4fbf827605dc0d24fbd8a82167a7ddc2df065517262e485db0a613ee62e585dd0a613ede4de8c5305ba30827dac09f014613227d9c10905153ec60de81d69b2b3ec4019802d1b293ec66fc802b1b51) (ReplayFast.packedGroup 6 0x6e48b8510983964422857c4f1215d1d1e0e08746a0d70724835502d838e40b2848c1c921213fd60e48ff4a013072c80450078562401a80fc2b1203d49262b38fe29f9b072c7e6460d839218320f6c1c503d907ae0e281ea8f3707243cd41e7838a079a0f4c1c503d107960e281e48403071c1004203838e080a283c4ed0a0d141627685048a0713b4281450189da14020ffc1c703fd07f60e381fc83f7071c0fd43bb868e0eea1aec34306b90fee27783fa8a1313b4284436f868a0dba125c1c9049509160e48244848f072412343fd89de0ff21fcc4ef07f10ffe27783fe880313bc20046dd89e21b7236ac4f10da91b6627886d8851b072c146428f83960a3a145c1cb05150a1e0e582868513072c1444fb383963eca923c1391f89068e27981a2833b13cc0ce419f89e6067a0d0c4f303411b5e27886d68db713c436d51a38d42468a922c31522f94476337911c84930724124500b8392402a7e7c4991f9d3efe2798fbea34f04cc0b251458d1e1a348d386672289490e35486a70bf642ec321868c834b13cc0d2524186ca120291fc363084e0e9a91ec7170f6d48ee24f85970d1545ae8b58684a17f19cc85f52398cae19142fb52378d421a520a5c577029548d62e19168a46713bc1b18480a46301ac348856f070948be15182a51dc548b60b3816b023a45ba873c4f321cd48260a082d2a28f15bc1cf513989ae441286cc4ed228d1e063c0878a8f6715142d14785827205a2388c4e521b21ecc3d787b50fba1f8438892088e2b139489c414b80da123c176814b08d211940a887130e2a1f443da87850fc20e04344922b869218dc225522981aa03640135209891e0bb403685772411489e1d183a10a82157c2d044fb89ca13ea8cdc69b21791f7e096919a8297123c1768577244a1a1c23387df0fc21f443da87850e2a0e040a5834902221132912c48f05da01b42bb815121161a1a911c6630d32135c31d87eb0d6548863ec8680a43f04948bd520d8cd2483290ec4eb025a063290dc40b23b5430e0e290c2a43313748da47258ae61c9290bc111089d48560888166a4271a9435185308f071f743c151438b9e450a908c2db1ef51c6e3f681110e364412907c66d241b1934347520b8f6e4414391c7770e45456626e9158a41347940a85207826a069c0448164a2cb13748b25205822244125d5c405175545de274869f22ed480e34387d70feb1fdc27487f50d8d480627690ae8eb31f543ac51ffa15a1a1a8fec66d0c9e1a3a8fdc4d10d3e47e60b9831121d743ac8fbc45b23eb11647e151f38cda1a4a8f8c64f0d19456627681af22b147be243869f062243aa88dc4f306c6109c88d51a1892e468234ac4f306321a528f6c4f30bfe037436a847b229947ae0648026a3d3112c88b83550bcd479e27684410a0145d627591748e4b13ac197876b0ede1fdc3ee87250fb606348f2c4690d0d478e198818123c342c43b651df8ae63d7a8eec5751ebd476e1b08382a3b31f6c3ee87cca3af06d47f451d5822244ee24a913aa3a7128c34751d1838a0afa8e7c6930abe12028e6c6690d1d46f615f91bd0581472e14e8180a39318dc8b346e580121ea437251c789a205c489bc4eb226d468632d91a0a00b072480251c5825a053a8b3c4e122cd470e044843f01fd47061748ea4a37f04440c051bd809207a2893c363224d46ee2508089020203fc04e80cd008e010c1d0847d02c946e67f58712a3571a1c2f891ab0fbd46de2d38eb4a36b13b424e81b50a091e3e3fb878ea36713743afc4ed03561274282415383921d7a0a5c15308b6052a8d8c4b5094e06028d7c14f225e1dba8d6c4e522ba438c7dd51ab8c3a1f3e3e887cea35311cc23f868ea34f19ac2bf868aa34b15cc34351a389e219a436b503789c2196c81b513b8c9a44ea8d0c4e122ad3f2e09a84f3034e06740b5816701aa4682116cf0b045a3f2a8d0c11b22dd467e3d987b50ee60cc28cec4251fa1466e34d8663232542ae27590aa8fd71a14168c2d10fd542a6185812d065642a486451999f76460c8cbd0cb0ed9440626b8115228244040a751958d3e464e1888fc389d23f0a8c3c48f230d435627490d4a32304440a6518f824e047c013518d8c7642f28c5c1732281462608e8026a2b71394267869922b5461e0a7908b0d090b463f687d8859f0b3c23f82d0a30b1c843da87f0a3071a6c8c0c63b0d6545fe8a586809f873f0c0c6517d8cea45828bdc13922f3125c0b3516189e245828bbc663061a43528bac18d21520cba886c0cf221943b625f84b921d945ce044857ca2e313b48ac516f810201e4013516d8cc6431a85ec4e5090e133c85e47638fda1d8a8b5d0db0fad1e7e3fb879f08d545a633786730a61459e24b844ea2cb13b421d84990a011dd63bb8774a2c71ff43cac7d10f29458635086d6a0d3196c834515f85f60cf28aec48709a213ea8adc6c721ba13ea8acc4410a0d455e092844ea2ab122c8a9c5710d0d13de242841709ed45467da8026a29f1a8c360514d885a0ffa8a5c46507054526336868ea28f136c21a8500a28b162c8a1c5c30a61450608a8180a18715140f3509f82e21a641888181213e430a89fc181213e1fd289ec4f3062644f402c81a2a27b13cc18990ef212e05dc013513b89c2113a89cc4d121b143e63b587730fee1ed439287b321f2063289bd0d9025a)) (q (ReplayFast.packedGroup 6 0x91a3f5c7eb23054e6680d8750a72f05cc26b8182a6271344989538389a24e0c3e35395827215f29c9c1151fa94e468588182a71f440c0a6538d8cda437a9c5c7f50f554e263908764a6df05cc9b75387893e165c1cf52438cd21b5c92186daa70b158410153838f5a42c49895381a1961c9a9bfc7f10e421f6a8cac66302e204b48ca4e278cfe389a9bec49b22914dee31b91cca6f304541728fd4a6ef029c01353758a7e1a32820c5b720814dce3d690b122714dc68598714a6df42c40c0536da2724dae7eb8714883f107c1fe5369868e132296bc63b25ad4d9e1848336a6cb17fc1fc536382ea48729b0c55b22414d7e36b86db239a1a4c35486a70ab61504298535da2421b529adc17506221a7c8755359808a07b29abc6630d0916562c485950a614d562a385b10a614d4e3548608a6a3403c1a5534f8b3a1a4a9a6c31522421b5a969c17525a54d2e10e8f4aa6931dfc39c46018c0618042985347889e112c09193458a920d729a1c17901be06729a0c5710916198c27483ad06c217c41f387930f2a4cdc3fe84ad0d894cfe0b8818ca67b0dbc240533b8fd21aba99cc69b0dc54cde3c1846b070604ac98f533588d61fea999cf9d266315047de932f8a42197a3b3c2f30ece1fca996d31326573f5c27d53298fc24c9e88584faa64b18b432f53238baa173c1ae53218f4e1a1298fc06b02d54c7609c816aa6370d8c1fc5319a1ce3fda98bc7ad250f42c48659286a4cf137c88c844d0c6e0d2493353158f4e1e0c933531382e20602988c7f1221613f2987c5ff0da948d62e79234a61b0eb4371530b88e211fc0b2530988fe059a8f8c59923e14c1e1b0925ea60b128c981c5990d254c0606d8026a5ff166434652fd80c2080a97dc6690d254be687884f8a5ef021c0b152f58d424bce33486d4a5e3021c0b552ef89e611ec36e819709914bb6237847d02d14bae2c98530a5d304ac0c552e7894605a2972c47f02d54b8e3ca87b0a5c304d40b552df880e497a96ec3090dad4b6e2d885e6a5b30c640cf52d785ca1a1296ac55b0c114b4e188921ca5a3011c1ae52cf87ce458c36252cd88fe067a1bfc78306fd4b2e0a0867506320b4a956c48d0c6e114c1a48385255a0dfa964c1f90cee15b2963c59d0b260d72960c66325814b16172814f258711a434252c18be21b1295fc671050618d295ec3e7257712c436252b9896a1b1a83dc49120f54ade24782e524454ad634c92b38cc61b12958c01d0251043e09e810ea55f029c80252ad88ce19fc0a852aba2d21b52954c69f254f198c36352178c6e485a1facfdd07ea0eea952c36307f54a8e90986c0a5430ed41ee529f8cc6456a94ec5470bc94a6e1d984c8a5330274066529789361422839c14320e54a5624d8500a527134427d817125231eac800818aa51f42840c547d381161f4a91fd0dd09f51f4e24f859d247d1ba61f3861b0dd21f4a3c0c37d0f020f0a946c13b004d4a2e33192898d321b1a943d1b10d654a1632d8452821f0a0408752838a9a0d72940c3b107f149fe1d683e8a4fb04ec087527b8ace080a93ccfdd0c1149de229901705891b9635086d88a271b9428952758cea1b5a939c54306b949c626b90f4a4df03a404187e6a04307dc810526981420332933d2690d010f961f286e2a4cb1e9c9329267069218dc229526d809a15440f6526ba15a13fa934c46506f9499e2b88688a4cb1e0c3d3857106fa119434352638d421b52373c6e70ea9498691c86d4a4bf0eb41f3525da1621f6a92dc56f047d49662689252a45b1e3c1f351ef8896113c093835ca2bb012c1ae46df8dbe02ea8a6c3b107f50f261e484c8a28317c41f346df8dbe1bea89ec7370dfa0302898c66d0d2144a60889118a24f00f4020844ca1f3017c24050b786b2112a851c637213f0444228507b89b21402839c13d004d404632090b69fef125c916441b8b623fda19fc33f08353ff60a0913c9fc3135c84f4fd589ca44c26d5c4e522511fde27590a28fdb139487c47e789e63f823efc1750fbd1f960ba91ee8fbb09bc8ef47db89ae45023eac425224d1f46277914c83af14f40eb47c989ae42923e3c4e522b91f160e4907a8f8706fc83947b9839240423dac2e91ff91ea61088daa875308641d44777892e3f520c7c4eb031d07be0df81ee89ff139427f427f838609fa0f8c1bf03e1090e0e0824286970cfc1a5434f867e0d3a0eac1bd03a90fa627383e889fb139427e46c789d21b1a0c5c4eb0315064627581908d9313a436446c589d21b12366c4e90d990fb627383ec87cf139c1f343eb89ce0faa0ecc1bd03b1074e0de81d28ecf1ddc3b347a18f6a1e82390c7b50e411b7e3ea86de8de31f5437847798fce1de2398c7e70e611e363e8878c88d71f7423547a78fba1f6a3aec7dd0eb91e2e3f6878a8dc71fdc37147618fee1d823b4c7690f911e963b487c28f3b1da43ce477f8ed21dfa382c7a90e091bce3d486f28e131f1c38447a38fca1f1237fc7e50dfd144e3dc8512896f1e9425b47a18f4e12da371c7a3096d11ae3d0846a80131b8c00446df8dbe002292bc66323271a7c0ba9192a4ab155c0fac1bf03e913de27284f6831b13ac0c65253891213e627284f8a4a3007414651178926137c88b524f826a067a365c4e90d9542fe27890bea26713b4899524d894647ca903c4a1240d425e2799096a497) (q (ReplayFast.packedGroup 6 0x75429d8d050a7a33fc01b844919e9535602b94cca9a713c42798320a9a313c42798b4d06222aa2a67c05703e953362ac81f4a99713bc278861f0c1552262d69488a99316b4a5954c78c2251daa62c5cd0a61530ea5d8d36a4ab015c92a54b589de13c42de94b4a98313bc27885bd0ab6183aa5fc0a70c1952f60b884d102fd52ee1318d06a97305a40dd54b7899a4d6aa30c65528c152d62b3860ea96313c427684f3296152ce04c9489a91209c2a58cb4d15522d148fd8a0ca95f13bc27894ad8c22182aa55c567205952a614894a4a94f00cc0e954a5849a099412d82611a0e355469b80330b5a02540e990670485528e27784f3014e35b603080e09a6b34d46b68d59043e34c2a50c49d0a09527e25186929ac70a7c7794d359a6a358c1118d2e9a6b086c1148d34a93b055c9de549b857e112415e5499806a0d2c80780b8a92f093ca4ac02d1f61524e2aa9492a9170254a4554938a6e4fd4a4851238b62159c3109122a92300cc7d8548fa02e0d74020823ea91b0e4c80b548b8b5a09d4a44d399048540162b383430392401490980ab015a521e27084c8a907015ca41548584ea40ac05d54838aae408e13a902303e952063bf86f4a8ff0254121547d822a0b847ea5133893a06d489943e986c2102c1f4547b893a06dc0b354798c5e0a2aa3bc5b10bc539167228e89053e3a92a3ac49509c2193422554738bfa0da41fc4fd981be3f62a30c4a3024a4464a308450a8e314fca37c5470d1551b6242840b09f151ae08380a5004d506e242941aa8d3121427f446788ae119c27c90f10319519e0a08313035a068a98ac48b0ae24c52971c40f0be2519c362845908ca13e497183e6a8cf1ff43ff879522160f9c22b84f8a8cb125c040812302c9518e26890e509f5518633681390d2205a4a2fc0410a860e641ae545d8b6e152c12c85e6a8b70fe407080fa84af095c02280cca8b3214c2b88848a8af03bc07a83dca8ab0964a1854538496099aa28c3710b3d36c653f85731429286e50d857114292d5e5ab857116a536966d2821f042608ac6d14da59b4a08941068db09db751447a94da59db63692a28cef504aa388a79bcf371de2093c7a84e219de2388412a8f50a89f0b14084828ea89b187c843544b8042004c0665449925615c448554118a9607a2491d411066d24664918919121a10544834919882e104448c49239252242c2068922a88f06a40cf506382f6418aa22c5711f39510e0db9200a883153c0f3543f9dde387c12a8f4ea7234e44393543b89c2195c2a4844aa8235044a1d9245287b06e45e5543ba34649145e792451466121c26884fb0f5a42c40b994392822060408a81b3248a264aa1cd24505f62ecaa08d41105fa1a8436c8f65287147fe0e782e31dd13bde8ff82f11ded50e6756943785e23a52a1ac2e51d4950ce1498e889def3df41498ef6a3ff3cc41498eca8f371e6c26450ada15a1a1a7b2c5bd04893b7e9ff81009db7086475d4e65890e15cc730d1ff09f5392e9b5918a9c17382c7308edf0546392a730c2a1053e3992705cf651cc20a9476d4df3a86637cc1278e0aa823491417d94111d3950ce12982511d9950c62a581e6a5fb159c97e41879e423ec20bec17d0952061aa17c48709f550b60418100a857133427c5429899a105427c5427838e071411d54258092114aa11c049009a1132a10c5230a521822a0fc51d002214bc094865f089d50761a88e04a46b48d4360526b8612471a8a9c487082e49ac8a9541b899e13e20a7c48f029d506624884d90a094af62f883612579505e25883e6a82b436c36254138a8e197aa06c44b281a113aa08c2890c6618c436b540f889e112c084940d809604a2a05c43f0b360e9aa04cfbf027e06943f384c506d60fea09fc47d027e0feca03c3b9004d50161ff83fd08fa13140d2509589264252a01c493074d50069a481d8a7ff010c023844c9fbf4fa47ef52358d4248d493052298a7e08ea7efd22927d2068c0d0813f1fbd4ff68b486daa7f7020c03d8026a75301149d44425884a17fc31353f9891213ea9fbc08b01fd4fd62bc87a50e714fce2cd8626a7e31a7c9c553ef88660e8a9f6c36b01b60fea9f5cadf080e2b82832c5371f6241940fa4e05811638129f4c1770276067a9f3d34906954f9621f8100a4fb05dc93e53e38af201c49f0c6f30f814f7e3d68714a7bb05dc264528d827e4a328a0c413075a0d848a053cd89b64f329edc66314cd4b36966850508e211cc89252cd897e12f418b92cd27b30c5c36b53d788e21b5a9eac499087a14229e9c42b0c114f460b8921ca79f1e9c34353cd886e141a9e5c69b0d694f2629385e6a78f18ec8cd53c5899e1faa9e1c7a10fe14f0635486dc9e47381c709ce1304a63c8a9dfc1531bed3c8639986fa9c1f3fd41334e058b3610fc1d147eb8c761faa6fbcdf71c0a383c7904e05849e09547024e0f84a6383a6fbced11d8e09446fb4e07849e095470353bd820a05129ddc0492773153c0f653b786222b1a87fc12d21fe48729dac4a709f54ece86e84f887370e6c1c68480a763157c2ae8480a75f070412781d6a75b3e849d5cf6f05363bd29c5d38b09f14ea62a5826303d94e9e27984f106494e9616890a4a2d718ec34c916b0d8d4e8e88584f8a7431a14856d0ad09f14e7e3318c6ca73b123c3d3912f0d0e11a40a7539b801a) (ReplayFast.packedGroup 6 0x19a424052e38d3e4b8aa73c343068a148c28d849329cd53d623882d4a9e7148c28d85a5295a1682a78c1ff05a953be04385a2a7474e8c3f854ed81ba1002a75c49109b2112aa74c343068a148c28d8499087a539e1cf83a101161682a72c2f90679538e334949ea9c310cca584e6b868614b428d8497089a112c092865e82af055c2404e519c1639ac1498e50a9bf181c20054dd904e15c440f5449a89224a2a56c43f29611ea66d294ad0f523b0410e8db4a9b70d0c1a284a107495366a1092f2a9af05d4a68c3110d8e5336234818ca9870bf419e54c180260084a5dc5d5019952e62788345294719d4a51491788064e1c2ea8909922e101c2088908922f245c2058906a9630d0c1a2808909420e82a57c42d26cb0d1c1a29364a95b36946e08ed304163c2a9c3c343068a4e1aa54c4950899529625183450cda528e09c8480a91704d48795411a4b23f5c8c553f582820b5a9dec4a323994e66175814ea5d7076c15f51f981ae0ee41fd5067a8ee178c2d986d4a04713642264f21a77a041400581289b0f161c9754d7d8ab616e429846b7893619a49af46b18d62129c35b4d77893a42ba6adc4fd21e2063a6a5c4a7096a44da699cd5b1a66352a6b8c4ef09e6347e005800d01c1217e45b88b90a6120ee0a98245001a347a408c83b1022217c8e388948753015c81141bf837e0ea268dc32709e213cc1908d1a9a67093c6994d6d8022033268dcd1b1af935ae02294109a3f145c0f44d1d9a3e3472690c0a102a5347e690824f1a3d35962a2804503d1357e2b081fc99fb33f46af8d329ac3087c12a8b389abf09546ad4d079ad2341c1288d549abb151411a8d57807e07a2672c23319c935460388d4f8de61cda6a6c51f0bcd351e37f80d29a770944a454d398ac20802698c4f109e6241418888689a5f1cbc3a287469a5b34b46ac8d2f041234e2696cd311a5a086c69d4d31841e081c6984ce58ac20174100400789e613c46bd82f90642001c6a38d1b08ee11e466f8ce505520b4a6a3c4f109da13cc51a8bdb17c647ec5644d4395ae47ec5214d418be22ffa69fc56703f934f62f88a3a80c301840fd4d25861e2f1268dc4f109e6344e185830d15b133ae18889f499cb08146ae8d6b041e089c1148ceb1a79338e4fa935b1489337e69a8cdf19ca3564104822119c5337e69a82051a5e34c410782271a5a342c66f4ce5840a081c10d821d1a76342c6724ce3840a34d469c8d0b19c5344602e81fe99d707f40fd856100ba33aa687c05d03f534369cc82769a170174684c56103fd2d0e27784f1169a17c45a14d0581ea189a003c0071af5340e3a98733294d34061de844299ff0dc42214cf9a49208ea67bc4cf26b5339e79080b68b571bf405b42f195920c445f14007800e076ca5841f386161a7c26790ea83ab0c84169406f89ae1a6c8fc40079a6e001c2d582f903aa01ac276847909e611b46a381f305e252e469040078b560a441268007294e1cdc379872f0e7e00cc0e682f903aa339c6b28cf31a7201bca518d0a80df13b4279805300de051c0dd8d2099e70154a664ce789e213cc67383211ab9339e03594d1298252d411d4ce180ba33762b381fe8b57001c0ea85ab012a0a4412694a70e6e1bf401982f908ea11dc276847909e611b467180bb077a34840dd8081011203d46b083c1268a357a178c2ab05e2355a2d5c25b1a8d07560ea825b1aa90756148824d000e529c39887510e6e1bf4397874500660bfc04a94a9048616ac27784f104ea02ec30883bd0bc614543028d8c800f0a44a61800704ca07520f9d4d31ab907561268cf919fe1cc43a8824d294a33746814007849a35a400381d50522530c01681d30e621d440f9473580aa07d20f9c275295e36320eac0071ad2530ca5d82910e6a099c1268d77299607546a88ceb03e6038c68941f3a99613bc27881f31fe6350a0eac53703aa1cc43a88cdd89de13c4a5682748e6b001ca61824d0522097468194cb1a0214dc0ea872f0e7e1cd4a5a8cf68e6b13bc279855703ea014402b8cf3014e0382014c4ef09e2182a003cd0704ba0a44a618d691a0e341412680290e5e1cdc39f87450efa1bcc00387350a7a00e466e8ce11a120ddc68683d519cd343627784f31a9e16b43a382431a22024400294cd1ada3502684c34b077a339c13a80710c2e00146a78ce98b5a090a673c4ef09da110c308827499c301ac23a846d06e20e8407980e700e2014c6844cdd849a352c3a38d0d01c6339a39acce10b5a3532003c0290522011c1ec854906ba0dc46878d3f000d00a614881d300520752003c549008e0f641ae8d1b0b5a0a4427684f30e5e1cd43a287090486000c0038cdd024a09c413a83270c2e06ec692945f072233a2687c29106e234fc68d85ad005a343c83381d29a7f14dc30a855527ea0752687c371052200b40e987370e721bcc3d28d0f0a6e348e30a85550af1343e6878d1b9aa20e446a78d198c2e09d2687c371048633b6002807099c313bc2798d4d0e8e090c6878091000a53346b68d3e800f011c1ec835d000e33841cc8d50800f13b42798243000e04640a38271064e06ec69140298a7614dc29e8533005200b401b8d7107b20d7466e84491b0e517c6764cdd99ba0e6468d4d05837a09343a9874f0e661d140eb81d303aa000c01b850d0a7609741218d4d1a3211246a94cff83a6)))) (q (q (ReplayFast.packedGroup 6 0x1ad425883c2a45746140c14fed89161364248922b1fd9581690a8180abb71dbc22d95da9fdb3fb438e91beab9f1c8c3cc519382e2124416f8fbb21561db43b7846921621e9c34295cf03011a762b8848b0f4e48ac23291548c7b116ca9446398222059208bc26f066102ce26a817105be198c18791932a523eec86a86390c7a04bc098876b0eda1dbc34e90db21621e9c365818103061a1c2aa81170165144e2208508816702cc2895603861e2f0a4d3c2df05d6269a5ffc5ff17fd58061858fbaa4ff101c93f55e185c6578222bc3ad04de115aaffcc2705c62d92afec5730ae22d92afdc677248157e68938168abef1a84afac31b0dad57ce09c8c1cabe30e040358162abdf04e40468fdaabdb0c7c75655eb89a643d232cc6590c8e14c2af4c2df02ea0c2caf3845b2155579e185817505be3eec85595db0edd10a6214907aabcb198c0ba83110d3e565c95387f90ff61d8c3d38681052e0bcaaf1c3f70df54c8624c84230a01464e33183f123261fec22d9320abc315cc34155df861e2692aeec5c10775576e3d392c29fe30c2c7f843c7ab9a0f1a838c49120e10d9e1a28366abb30dcc23555d785ca305a0a6c14d0222408aadbd2132b6d54a63319528abab1be4377522b8f4e1e0c344922b06f9574e2fb86d4aba319d436a55cf822218dc83855cd8692572e31b94eaab93093c77a55c7a4ae30d2ae2c53f0b3d560e0ed9582ab870c3c636473b837e015439d55c1980609b45c955bf980609bc5a255bd861e3022addd5bb004d548680090db2a4156ee83981f700f6036cadcc36b00d156de36086451f7156d692b8ca2ab67022c1d351d98d06476430d44b78f2a12da22ec3ad0f1e1b8c22e925eab630c2c1888ca2ab5f1474ad6c52f0cbd56ae1858bda82a301b40a8532f8a2a4cbaad4c2eb21513d8e7718f63053239a23b3c76721e9569e28d852d0cbd569628d85230b4155e628a9578ab47146c291859ea9bf148c1a28529068e537aad0cd1102d5567e28e8525038e07142cf8238ab3b0b5c167867105194f9604493e4ab3715cc75a55998aee565e331869f0622480aacac04903d5070e045823c838307040e182f6ab270124aad559183b60b12a27d44f057d563e084828cab1b19dc3388fb8ab1707ec0fe80650ad1562624890712506408aac3d07309015616056824aa79314649e4558380f607dc11b5581838a0724133557f862231b293bc65b24ed55f6238847305a93ef611f82370ac23ef2939c39124e5262e176898aaaf7152c0f5517f891615c4209917eaaf3147c2f155778b6e092a912c663025a4892abac47108e60b4a316c62d0d55461e0969186aae75584a095571862a49d2ab7c2630bd155b61768ea4aad70b3c16b813d051954e611c9539047d55a633a86daa6771a6c99c933a9f073d2c7c186151f01559e23684c8aacb18bca9e55638a8e152422955618a32149c2f1533989d64ce2aafc63b2a815576203942aaab7152c0f6530181ae4c02aacc54f03d5555e096925719a555561888c08a2d7198c8b541d78bfe075aaa9c36b08015546331952ca55713bc1b19050884b198c91241d783ae109426183b70b1a4aaaaa7c79721e955360e78ef4aa7754ec3f4554b862a0cdaaa4c5c70a61551e18892a8aa8b14541015543880e3252aa0c48709f61ebc3d3912f258954fe1b191f8aa7b153c32f553ba1b64a2a93bc44f092649daa9cc05d040554de208938aa3d3124c8f45535899a4fe29f8c31127e154ce8938164aa630b44341552f84da2622a96c12d232554ae19590ab0eda12d486591809fe3134c9e5919706590cbe187832f08b63fc23fac30f0fea548e80090db2a4554a618790ab096a4352a93c175061645d23fac2eb21a50cbe331830f065e45d43b584b50fe9549631d86b0aa470c3ca90d2a7096a48727e3c30b025a4d8c7e39092aa3f400486d818f096a4a9aa8ec48f05d61a1aa8dc3ad2a170d84a8555198b06163c890551783b608da6d8c3450901286e6d885771435540626684f6a9eb030c0638026a34f125c08e91a69ac33ba47a58f811ac23862984c471261153ce0e581c705a9536e09c94f502d548b604494f329b546ae18595008f97210c420802688af17c48d5861d08ae48b43e551ab8cc646aa03bc12525ed01d603a800100ed1a0e34184590d114ce60ba9338aa2b04e49785513858a0af4317828eaa2321944338026aa1f21d443b8026aa1b198c18790c6a54b109c952550b8cc61a7c2f892ceaa1315c420983ad06c21ba2a83c30d14cd3fb622790230c6e0d243448fed06f94fde21f93f6aa0b10ac281846f08e60feca81c4c5033954061868afca907084ca414b4789a64f2a5a1cb43168d53de128947ea92f0874a4b4d638546358a862c1712189527627894f6a89b156ca265447826a511a7ecc05b29390ee61dc8fd884af028412b54d7814e054a96cc49b23991f560a092d883af13c43ea41bd837a075a811c4912045510e24e9442a59b06c496653bb85764eea94ac4dd25290fc634f830d254d018e7f3907b07e2018c2b2843b0c1151ee09c947a8ecb0bcc3b28763216a1fe4a6b540787fe0ff41b59406a9ff06dca0c466f8ce619bc89085f70db153f6205836107cd53ee80084eb0d3643240ba84610dc50fd626480a907e953e60d3813502d6439c8b743e9875a0fa2a7bc3450946) (ReplayFast.packedGroup 6 0x46845f2922305a246840b291331aee45c426e8fe9093a140c201842b08ae05c444180812b12044450a8f4b143618f2441d22305a246840b291331aee45c426e8fe9093a140c201842b08ae05c433d85a702c6044450a830f0c7a3a8c0b58d9f025608ac8ba463d910622145ba8b530c7a02ca50dc26f17cd28565bc8cb31972135413791e288af2a0c50a8a7f143629e453d82e908ad592e243964aac47059c0959622809f1284091804eacd746fc227564b8ed61dccaf8d0db2216592a5f2c2df05d22d4a5a0c1cb038e0b620b2d223168257c404482d1272a29840b291a117c905961858175094242ac195812b0eda1dbc0b290b10f4e044488292c309aa18dc88b8c5eaccf175c180561f8eda42c48d855f19682488c04482d102ea0c2cb0f91a12be257a4b0091ad0c6e1fb4266911714b957c624395f109a2291aaf8c30b02ea13ec3d587ad200242c40c78a47019e57c2b0fd395244557ce3f6832a97cb0b7caf99172865f09bc2b9832e96833a945f2922305d228dc9c1811125ee2d02911c2d1244613747f483c3132d45c626e9170a327129c8c956198cb641c2affc63720e1488e91195e787862672acdc171022a43fa679c21119e5547e800951f031e05c44af53ef86523a5a911c3c32446566c9f795ad85be26429f7c30b02ea121cb20894b2b5a579c3f68637099a4fbaad6d6011321566e24382d12b361eac3d69001216205d4185818f019e56b4174897901162524af8c4d1221d56b6b208948ab37121c3e384fb099a196c9f7d11712a54cc62199618a4ef138493b5223ab52265a168c2d12ce144468998bda85a30b44b364689822244e2168d66f038219ec16886892222312491181c10cf64fbc75c93311d6a15c462853ef8c762ed2911c1c100ee5992888c67b2cde1a24168849703825454b3d4b658cf6169c63f959b16c91a26219868885a359bc89981c105a2313c91182d12222599a911c1c12cde44cc33d84390d122f5426f849700ee0494227844d06922f6c31b848b038258443d792230aee2cfa911c7830f4e122c34084652be11a2684a8123024a488a168d66f226607045ed867b2cde10e490f813928ca488c344848b05a258443d690b12cd54c963d690b12625488e88b93ef264a1504ad6468985a2125ca8a921f2cde44cc0e08c7d2bfe121c344922285a304e4a3284972a2a487cb3784390cf644cc0e0967d108a292450984cf0c764c9453482d12c3d4c9624b84df212a0d440449325023a0e8423a83671f6a0ed4b2c566fa83259ba9cac089272959e68d38026acdf59bcb0456218a92151c225511182e259e40e084872c221eac3d687af200242c43d389b52222125c04392f702d604440959621297959ae8bd92e982224c4a888c4d702e259ac044917325d24442b35cc170c762d74b0f8c48a44732149118c268d13125ca8a8139038213c433a848106be125c24396110f5e1e0c3d387ad219642c426b931302225a040b2967f00d61a242bb918316a11a26344966b070159fe8c18c26acdf59e40e0967f2cde313ab41c42d23f159b6b3c966cacdf0704b378c4aad031eb485887ab2002135c0b8808922220594974c0cf25d159fe0e0921f132946e68dc91daacf35064b3c518589ae4612ad9c47b08e2166cad95679838259e45ed5185ac8a461435a567d838229bab3cd6792ce14536210914cacf759945ea5679acce59de26887152ceb1eb4b39d0cb279559c60e08be0acdf121cb069610acdb07044ca5111887e444407c566b869259a631b8450ac1b1a6cb065667838228d2b32c67b0b4e3ad4b31c5710aee2db2b30c2e316bd597e28f85e4acbb0c5419d561f85c6587ab2dc35b07b95966219835107b9595e3f8910b09ed44de2679136acab04b492b8c90aca71c4459f42d185a243d2b28c43902013a862b8895086470c8c750564f825a26fab26c02d03b158aeb158182ac974ed495341c1ac9607045e8564bac16487c75282eb0382268ab24c08702d608fc11b81372709591e1378b4aac8b135405a8182ac8709f417956418616518ab1fc7ab200243f2aedc1750ec91d6eaed832a83835064b1d8bcb0eb60702385c1030e155896096909300d65892b1ec65d06b2114ab1dc4872c7358443d690cb2c6f133c9e55631890e5736b0886df8f5a0d0634d95cc83830f0c4a49631064e50647558305049a135c0b883bd133a121cb0893830f561eb480087612162060c018830b0d360704a7d90c90682025c09781310dbd58d6088939cac673ae475a867f1d4958c6a0c95a9133256a434d960d2c4e2672b06c7ad21965832b17c4d7279558b624e85128eb7487cb05470b8e161d6aae6d0cb27ff135c35a46af84da0cc21e1c2eb1d490d5e1e195cd0d5d013e1ab912727fe508c027472b8e560632b15c0b101f958a6175899ea60f101498356138f56584c7e15627890e5842b12c1712c47060cb10d10d0315587e2bb8682a7df0d4404493eeac3b0d44249836700fa0e82b0dd11706a202242199226ac33032c080561782224e0ab0ac2eb13210dfe1bf87aeac2712a427d5325a22e151c9925611899e13ea9d0c487274154ae31d82df06561dbc3d392c32a5612a485552c388b64b0aaedd5db2155583e3f99270a06b09fc81a8242ac1b134c35a53cf88d24f3a83bc44d20ee113ab05c3272c130c0c755560789a6)) (q (ReplayFast.packedGroup 6 0x26521b9d2fd047905fe004899502ca0dcc0bf800917b604b40049379176a0b4432d8171025a1c543d590010316033c3d787ad21620df41b884e100125954989917f0222114c1a483c5070a020c99143c5a3f632a21c2c4110e2a1eb43c584d1001203dc07f80b1085a0f148fd8c9a86fb04b400495b5025a00249bc8bb5025a1c543d690b100120b4421289a882ff059431c848f025a05c400482d1221a23f447d8c8906fa30b41728115238a43fc38986eb02fe0c247f587e300d6443c64e85710826452c8aa437d85a200248868c8909aa238c32d829109c2123c0b88111089e114c23883492b56487439487a70f06461c64e857108260df4232838502921a1a8c3c189183657da8bfc411225e1e0c3d384e10222488c0a492ad22fd443e35085cf0cdd443609687150f5a42c49bc82d100124c4c5da91c70612196c27086a102224f5c22746398c7205920bfc4d502e21c3438790012162062c886817e98c304b49bc8bb48c73002463082d10c72322463e8c2d09aa40dc08888e3ab561fda31cc00918c20b4438a87ad21622f545da842589a205c48df903686e704b40b2800906e618e41b888e309aa443c5b584251945443e00496529fdb0dc4b32463986e60594004863905a1367e4158ea498e318dc9ab4639891e04b431c8c611352571c6388111206d31c609681711faa56c487f437382ca002416883732ada2daa1b9c6a106e6471a630c48f025a0b9408a9393238a322438784d52162462a1b9c30924ea0dca60fc2d102ca00241b9943518350dce1b98ea498371a842e786750dae1b5418491c711fa23ec6169239257e17da478cc7d11e623c48e383090cdd2d4e219808b222e0d4432283a30b121722235c413228217c41d683610f264b3c256846a935f113c2298493202d19be33786d69353495c64248e5882e105463c48e3992231e45b392251389220e31b918690571ed44bf82e313511ed617282ed16a118e609682ed24ae2dca1b9c7b516b9059651a800982ca238c2b883730012367c0b8888309160b44472882b0c721374899849d0a06100c21589af061e2d4c16f8c192682306a4d7c171184a319463382df09aa0d847f648e59b3e05944718373110600241688d7723c6464c8878bca91c70dcc0048d9f1106059424582d1135e20ac31c913322e231846388c1f11c623940594639810e05c48c9938321560cac09584690ee6442c3e38c6d092e18e4985538382e2570c26887c727061eac3d68111200242c424b9622a61743545f2d61f065526be4158bcd1106367c004837305a235dc8c98087135e2f928c9c2df25ee585c60e4be59b3e00240b882d121560cac095876d0ee61754858910b0f8e317c24b84d52c0926be6bb86a106122f2c36b938302224c2a415c00923c6220a1b9d09300130dcc16f82eb132220ac5f2837305d6577c004882d865a1dac384d0db07e100261688be500120dcc38482eb2bbe0624190952f05fe3a9a415cbe506e60bac4d2470985d645c44cf437385a200245f28d9f02e20594245830b06e615c45a94373861645c4245870906e626bc4f58663232643521b9c17109160dcc87f811518851c261859171133e05c424590ff02225862004d3cf05d626746cf8be5279e0bacaef81710f8e1eac800818d025e04c4175951f0f5a42c426882df23f64414415882d030600c404980090e1204629e7cbe51b3e4f3cade899d02e204b485553cf8f8e1edc3ba832b2bbe1f1c3d7912f0f5a42c43d5900109a258925f2c16506e20b4433d86a117ca18442b88eb5266b42fcae2510f8ae205c424584d10f8e105c8a987ab0f5a1ebc2348465200242c43c1818b0706033c035910e97cb0b445f291712b52267a5f2d5e717ca3a94175899297cb367c0b293352c522f9299ac6751b3e1f1c3d690b10f56400426882d10d4205c436b86d50612471c8d6818d031e04ac0678ea529e658ac3118eb50cfe3ae432d8817247112bea7a80f686e704b424584eb0cc60c3ca9188850fae1c3425784b506e61a1a994d39d0edd4a0e136832ca447105c24584e124c92d5e20b8b56a4071fb419651c1882e13fa845d08b22a9367e4418ea51b3e0b7c8e08a4723c7125ca8a51c19b3e424e8d082d09b3f3a945c2c2eb12912de63eb95f10fc10dce84992a706e64cd25abc7ab28d11da63b48742910705946cf8b792382220c16891e3170a480c16f837123422d5a901c3710cf646da5c2d2031aee0c2c0b8848b16a615c48bb8b84a40705c42458b7d0ae20c2c5a951e3a382220c16891e305be480c8d08b4ea4072de444184d10f8e1eb485891e5a40a45ea8f1cb7917ca05928bac44d2506113a6cfc2d122e247045a28b792382220c0b282d117ca0b7c6cf91fb23422d6a6cfc2d116f21f1c3d690b109a2220c0c48d9f2bee441408893089b3f0b443508b790f8e1eb485887ab200213440b8867506161b540c78183019e02c431080fc97cb122cb204b79a38228325bac7ab0f5e40043d391e503192d4e19590ab279e1dba53fc66314361a1c25393289437198c9014a1580920792442c2eb025a122c27586632a460c3c7e187d70e1a487425686872126576439448839d4a0ba417589788c7b4afc2e4445785be0ba4175897a82cb0b449118165093a35dc26e8fe908ae021ca8a816b0256495c62e445782ca0b4426e8fe92446) (q (ReplayFast.packedGroup 6 0x121c27f43eb8f1e436c1f54685891e0bac34255d789ae42c486595b5a27256ac87a55b38e321fa489c92712b570444aff433986260ce29afc3150cea12549af5591802a07faac2d4a90cbd55b610f94909dcb3b3c77282131d7954fe17082e313193936726829d1dcd54be2b4933caa4f1a8487d49a7864e269c7db55238b7e0912a8fc1150fed546e09a81a90af9541627384cd261939de73b8f85053e3c02a73c10702514aee193800887db19d436e43eb87da0fac23292baa9a31c543db87750f5a42c43d590db0ec21344244869f061a05cc36482f528c60cb40c182e71a7552d606e932b035e12ec25f83fb286b11f40ce47098e121eaaa0fc37906954a5e22092969f973f2c0bb94f8a83b19a498253d7861e0b7419553c5890e4f129e7c1b32a294ed626884faa7433f3436b52ad822205249565383899e45b29bcc1750616063a0c8c30f03214d3646b9347827219b4a7953418636468a2c8c5910b0a44828fbc1750d3e47dc27f4191a1b640040c85337899e13f285bc651216d4cb60e581c7059e227285bc495216d4cae0d79504a0b710fcad945c18b82561282bc2c720ae416c125532589164cda933c48b24cd49962459264a63f008ca0f52c5891e4b12972c4e1268d4016a5a9004827f04ec09f52bd8cea4d3219fc02f067d49862c2868aa44f0f3c3135225899e553cb08520f8c9a445a8f1c495241d46fe26788f4a32705d486d90010d3e53428c3c567211d118e2c586908323063c0c884b508c545fe2c28365073d444620784fc8d97400486d86c90d9612d4a664dab861e1dac3b98dab21b6442c9da8462a21b55ec13350f1a1e213f2852c545212701240f6508b8d321ad27f6c36907f53fae7ee86069cc3125488c4d9f891258426bbd5d713692de62438b789937352c09684870cc65484b094c7d8a96076c2f3458d884e54fa1dac58d076931be8c18c2898c3133c8c143b58b0214c2057c3b5015d314609682eb2a4d30be0ad823c98571ccca484c27890200641b7461b8ae2186a60fc13903a9306e26790a496eb10845b2c3b107f92d8626789a9ac2223d63cb86b491e30c2ca95441f8762107a441c35b08991f8e24385712382105c3d7963524c91ed63bc87bc8f3f0ec420e931a85a319d418a86da8317166c806417f86d21f420b2cb610ae631ba004c17f02ca021c21282d1031600242ea8fec86ff102c1bf946c8e27134499284f882cb05fc0c58009222205940bf81630222109424584d1265913ae268932b297910960bf818b00120b4433d849709d61c4c212808929c210cc88b8351244e235c5a9471389d605fc24b818b0cf65454b0d84eb02fe125ca8a800916c913ae0c585d505a1062e004879f18961c4c3cf82d1001205fc3da818b0bda10ac2f684031aee125c62b8c51268231320c5c18b09d51ed60c5879f05a200248b88c4e8f3f0b44004817f03161e7c24b84e12a2a1c4c3da8c8916ce35dc8b885ed05c6324464584030856198c34e8c870f261fec95e47b585a205fc24b87132a2a00240c5879f0f6a220c3f185ed080610ac5f18bdd26822f623f1c48b0fc5230e1b4848091071ed40bf82d1092e1c4c24595150012062c3cf91710fc72dac65182e32b311ed6168817f0012062c6bb8bda8e270b4400484e10e263fa45ea479f892e13848d08c2d185235dc8b88fe90bda30d46178c27080610ac9a08c2a878b15dc1718686831700245e2817f092e0b4427a8713078a121c00495150f6a062c6488c2916ce29ac331857705c61344730418b899a121c004817f09ea1c4c1688139092e54541e287b50fc6062c331841109f21eb4858879f05c6059c9748a128f3f121c27c87af0f4e1eb485884e10d0e4e842bb86370f3e284a0c5c487099a104427c87af0f4e1eb48588a7716e605c42bb818b08ca220a3f1c17f0012230c4628b510aee220c7f6835f06c23fdcb418c2a8f6b125c09c848709e219d4a5c848106be1f8c44188f518522d9c53582e302e2134427d8b750f5e0c243da910f082e322a441c4870822133427c87b50f5d1f8e350849709c20dc42b8857711022db493093468f6b1e0c24b931f07051e7e974844e8e2713ac004817f0e2602245ea47138e2600245eb471382fe058c08884cd090e00249968a348e1b0b8c752467da23a17da31cc47125c913ae0048bda878b424c0bf437d8be229b20c5c6870d020a8c0c0417f86fa062c9e6817e83171f8c0b2848f025a0b440bf817100120f142758c61185a328c17281150cc64714389870d0e1e327480090b10872062c06780fd016205f2275c12d09d631f46168ca3222e0b9408a8663110513ae9bc8c271186231484a8b5302221ed47ea43c58fc604b40bf800905a2196c88b89a92b6a00240b287e309a205c409687150f5640040c580cf0f5a42c4247817f09d623c41e28d291d723a9420b867d1d621e7c21083610c7123c621c962a8fc71f8c004816518c22f6a3f1c7e300122f123f1c00905a205943f18bdb0cea1a8438a91c70f620c243e786dd0bde23c42b884170c3523c61488c1b17b91f8e0bf800905a219ec3f18bd50866425488b94e70cb6238c5a98d9e91c7004401181288fc70b44350817f02ca002460f85cf283a23c2394c4132a351c4e24782e5022a422c8e2417fa83205fa31cd257193510960048bd4870b0bfcac8437d8012) (ReplayFast.packedGroup 6 0x125434945918cd2127c2c88692ae373c4410f8f04ae3306cc19d53618cd259f49b086d6ad1319a4b44949e9f933f24969571789ae547a9b4c021004a05ec9b4510182e24402b8ad441284a0792b89c1ad0fa914260da8508ae2310d483d570f82e204b4880570d8e6606f2b85c17121fd48d6220907a975713843509234974f10ec83d4ba39746102c5d54ba3974e101c5d157098a7e187c2f243d187a249cab83c54325a15c1624b844aae07014c0384e7b80824d126f5c02b0782400a6f4ce7b1bd6093c6f44e7b84aa094473d57019bde3a641288e949f8b021c7e256ff836a00229c9c2dd2725480e0b884d124055bf68068450adf70c3c36556f9861a518a9a7c49f0cda4d3ab7bc53d069a4d269a481bca84b0134a1256f5a51a1202b79c66d09464934827868eade319d416b56ef82ea1caab76c49702d15bae04380f6add31a8c95f56e783664bdab72c30f238d4dae9b59104adc706e47f244b1825a05c41878fc2878f1c7c391878d0fe61ad435884b1078d5b8617590e4adbf06b419a555f89ae0454aaf56dd82225b62b6dc2eb25864e62b6cc6551cc15b5e2ce96c2adab19a483656d3836248020f9c17103e55b46800933ead9f0604b66c7192162436c3d686c708b213eab65c1b521815b262518fcaad8f19548ab519f8f8e0ba48cf56c58a824ec42d145bb8b760eea753c31d1d4d58760ba913686a70d4c26284bf08664254b2c804f020e539c062961d231d0d4e26284bf08660d4c06483dcad87127c1d355958a9e5652a0fc1cb038e0b3a801c535283d1f0e39f87452006143c3e14e3d9c7a38dc1bc8d9a9b2b00bc6ca56c18a7e178a177c29705dd5afe099811b21e55af66fb8267171d402ea4e89048f37402c2db879aa1cb439438a56bb822a18ec962565f826a0672b26c30b158d528e27894a29cfb04dc87c4ded9bda39f2748c5152cbd37b674882531bd9017e1c7805f06dd2e4e29d964c97232e4c5c889892d7306d4a0c56b7860a3deab5ac30f02e21a6486a96ad88d242aa5c8cb9314425abc5c796ad172a126ca0c81af157e2e44b5b8b8b2d6a2e325c8c4cb09aa140421b8b90ad6f0c2ca8f56b58cda195434756b38cda426ab57c1b928315ab6a0c81b92d5a5abc5cc8b8d2d63050433a86950632131c354956900c60692b57d683171d5ab65c782eb21522afab55c49d036a5452b54d5231eca1b522aec55d27620e5424a85a6a0fb168c2d0866d20f95a9e24a84e12d0d519e06e9466ad4b3dec77a82091e2d5a8e7d0867f1f3948be11082151d7d39a6734922f1ef14e8618a86752742429ab50d49f0a824ef23abc4a3269d0bbe177875703b1497e3c790db24be1194362569f8cda0b4ab4ec13905a55a6e20a84fca16704448595699891e286ab4bc48508225a565a3942b8f2e50aa3b2c69f02ea0c443b25693894604e433684ed26fa06dca3d8509293e491c159839b0a824ec416a82330b454db608a936ca16b42d49b156918d3605b294fc487253d4c9e22c9326858749c4088827d0c6e0b0a197c2e9065d5a3e03381fead1b135c8c5568bab9e462ab44d0bb0d4e4bca95cc2db022d1d9e34d8766a47f121c91f83f09b571dac6d587ed21b6116495c56878d821a34347855d24255a1633182eb21a947de8fb91930f555a0e1759176ad031744298437f890a0d841bf567f880e50aca8287aaa7df3a9c9f78e9ea08f411c3e1567d8cd21b6ab3dd56308a6113c1ec849325a13db62b0902c9de7390c75482a31d3d142624e85089dbb09342f3452b8a56080403284808753156410383a89cc709646ae46298c52393c779829d1db918a63148e63053639c2314c2a505323db20ecc62904fd00de29d82a5006e07626a7c02f1a9e01c2b38c0990e8e034c382874a8e9b1d0c3a681f5000a090ab37c14107da131c0d2566d835e4f52b32c5ff22d24d72b29c43d2a37126428054db862e248aa5ac17703395286290828c8f23135c34c914122561e42a1bc1b729414a8621594b486cf04dc0d380d90339013e04484a109be0d4484a8433009e0e8408e8367018a4a829f2cead286e3a72733ce67053e0a647b34e679cda0a4c733420b8416087478652919dea39cc14c8f6ea51f374c1bc8f94a387041c0bd488b82e24a4427e485b836602248d396530396071c42d93e5238602c4067888b0afa058ca8d94db02560444b32928f10815996008801f00325442445c1b32ca64f54456485b8112594cb2a81b327aa216c4455655838a071c11b488b838a071c292851d110e16843d4485b8112546cb2981b3011207140e385250a3a12842be8163046e11f408885a1074e1ea4201885b11161c4c41a56538942594c91693cf113d353e6a781bcaca706cc04491a72ca653d409b9172a97b135426b8cc2a15b121c856528f82e24a3ca5e5653811206cc080843d01ee033c2be951b025604e45639653179d1c4e2438712aca72f2c5199635890e4a4a6adc1711ab558ae0d994c2ac5306cc04481629fd306bc7f45625968a09a45c954818a6a0de403a9481069544960d481350cd24492b11c03f2c3f15140f5561ba5ee021c81c8236ac27584c7af86131eb9584e30b86151f5154ce24b81232a6558163178288ab2b0aecaca55ff80a657c60158070abcf14d40df834b0ef21cf2053c0a70495455e24b9156abbf06c4a0c55d98e12))))) (q (q (q (ReplayFast.packedGroup 6 0xf946ed4943844e085478648f782ea05cc4194869881e24844a196f910b205cca828b4708aa50aa410c343104223f466d88f729c223cc242840b108e21a426784f90f5a2364858868921d121a60d3886911b204e4037900a99b723f426783ad108e05cc6eb8cdb034e557443487ab20024ce423088d9267e34c4a524dd78d3623f422a978e99b7128c66d88692ede236266dc3ad099e55743d5933919b6529446c4937af0606d486b4821a8ea240a21dd4ff2f05044e1a1811308765e2ca3a8828903319a4afa443b926e543c875811311565e2c40c849b08762084406c4db086e140221dc6ad0a52146c1de85e3061605d4bb9812b0026006c21d974b0882207c406808f080a5bbc85582271bad5e2eb5c8936af0b528c4704937822624dc411979711c1543e49b81132a1e5e1427994a511c15e160d59418adf31a7c34d8942aa1f5e0c4114fc5834e3f12875c9370226004c0128021003621c440484ed294a544249bc8ab2f0a5e548758343126e543a8fbc30d0cc924de45597852f2a43ac2518327068a24dc81a8669293a528c09590c920021eacbc695f72f1524de18588ab2f0a5e5487591f7081e245e48b8936a1d71a6c26796f92f320c2c0ba90eb2f2e23babccc013004a008400d95112f2f346ca5256f9a93a04ac33484cf2f2e5be43d690cb21ea18dc8e956f9899e51b427e96f910d55e5e267869b219244ac393579582262052bc2c1132f0a405440a578f880e54143d59336af0b044c455978f102a1a6c27984a3026a36c4bca97850f555e5625184f3026a36c434d97950e325e1686d9784af2b13cca5284a32f22133ca3684f3026a36c43308343220a13f408884032f2a0c34b3490c6af2b52c448a579180260094010801b0f955e3e27981132ec220a4a5288eaaf1b1344bc9578b915651b448984fd2df3100ca585015826a527248bc8ab0816100c48b9387122524de1a19475126d10ee21d938690ef137424d91e6822721dc08988aa906f10fc9c346658d3e17c43644113828e044c1858665238e5e3cbc197868ccb044c87e872d10020c2c00980250042006c42c869f0d921f2c2f888532f2642a4bc682e72e9620da089c83f202a05cc81a869f2f225e1c24496f90e2a134416e87ad216244140c181130cc940d61a19475128519963db87750f56436c3b08173061a0bcc17a86c90d8e0cb404a85ad0cca094481a578786865e52a87c013004a008400d94752a1d40560a390152f1620ca80ac4f32f2240540a0977aa02b004c012802100361f2c1a184d72f0e23844778111061a405486857858cc219b4477830d0d8d21de0a397852f2e20ccbb088772f175e2c3d687152f0621c2bc5c3432162432cbc5579786860c2cbc797912f26471cbcad47512615e4e1a1947510ad5e460a39782af1f051cbc1978d82ea0c2c89b90fd0e4e432c858834310a25e2e89c92710222405631b9014af1301b46e4411785ce045abc3c013004a008400d88e126d61f2abc2c669092a13c46d8834328ea051c1938013004a42740948303089a12f475581990dad5e0e1a18013004a408ca7597818caa04a2bbfc1712efb440c8e257738cda5dcabbdc4950cda36c2bbcc4952edd5dde24a865508a15dd632a8e50aea313647354ee78d424da2728c4972ea10a667058e51052a0a64773577389da126c6d85623846a588abb8c1ad22bd5dbe336976d89e605046d8576b8982120290dc48524354e460b884d106760c249c8921caed3123c172970eaecf508cb0f554989c2112a98bc5d32a913f5626e85009f83012415a81e497270a845c94e6589a239942348fd49c1b1c5408a93169c0718bcb0290092ad600947e04df59c1a37d41278e02aecb198484d5179824a45e286ec69f254e4374a175763822a2efabb0c34328e95d7eb08845925112d865b083132bbe2f2a8e8c1ad1d5546f68e891bc96c35d7c189899316c22eccbb0936d14655d861898b612ec22f3cbaf972917a12d8618981ad16c2457c5e84b6186265d7c4c98489062e2f4c34f8b60aec35d7c1898993062e2f4c34f8309254e1ffc885871514655d7e0d6813521ce0c4c44f889d1fed5d7610d8f0ca70b08dc9c2823e9f8b04d47e2575b8ae2286a99ac6a126695d6624d91fca82f0d8420685f1282e4acab74c2091e8d191e32396e8aeaf1a7caed4eb38ae23acabaac66305be4c2aba5c66d2e954c0e3369302aea700340f65751824a1142ba7c1252db15d3627d845b21915d2e24d9302ae931954838574782e242aaba2c4090d32422c2f8925f0fd15d0e31b9156a7874f0c5a3482d861a20b2ba0d3c30d694a5e0d79296ae7f0c64ab4573d82920602284c42b0a114ee6a1193b8ae77539c00691c2ae7313d45c85737838e071411c552fa06654bab9ac01111c6562221ad07b20e253ac2a1804b24e60e4421a85a2ae63165cb9850a182e24c4c850818cae6719b424057318c9a1a32b97c2d51a1708cc6854e8d82720acc16a4e799d1a088c73c55a182725682b96c66b0afe1a4ab95c2b728814d569aa8626ae531384a3a864d22761a3484c83430a86012c47184770cd6199ca7390250a614126351904927915c9e29086772e4b0a341695723835a0cea6e3c06d1b8d451624a864d22895c860d9833ca00700bc80152f183664bc295ec3152ad217ec95e571f803600940a28db0ae3b) (ReplayFast.packedGroup 6 0x4322413c4d102e61f1c3d690b1030204441a18493089a11442708637233622e2412c113023253a445744cb834e04d48b943e58232228c08988ab06860f94495902329d6044431b84cb12762154410c4d72272207e39187f321e9132e4a184d923ad0f9624983e5099624ec47e891b080e583499b46c7a1962d1a265c34310aa1344270844d0222441438c90b121b61eb447488f3127e13ec34f830d08b21b1a1f2c82709260d0c009802507ca044426584e10c0b24e422544cb891224ec2679611241621521f2c4930686113422888550996138431b87152a9e24ea08cc11311560d0c08c83e51042138441286051256243c2078485103e209c8e087ad216221542689411220a241c468481f890a0d0c24b8855089a1344088920b238118164558113114604641f28821104a13841a1881f092e468422586370c0a121c2078849118215c446d88f32bb22452460c6830d020b7c33188d511e62302424c013004a008400d87d70fc2436c88583f10f8e216447987ca8c0b207c089811907ca568ca24860511e6238240fc8a302320f9441088af1156044c4128487081e13fc4558113104a103c3d690b1102e0444424881f1009212627082eb0fc6212440fc4d12209205e3d784e10686114c31b865b102e0bac93287af225e1e9c27096db118e212240bc4e10686114c32d881f102e0b7c91148c7822a231a412c4e10686243449a89290916102c466882509fe1eb4858885309a2504488288cf120f044494248cd8686125c429844d02e61f1c26890b28c0b14a42918929115624cc30285f11f5d20861f28119114622c408988ab104224ac487893b081e2412410c1132b460d0c410890709be23f446689092892208c1758f809213135c3e3919b0f5a18dc858920508a523364668828920f05cc08995a31156110c48c8d811f5251242b88913120e1a6cbc748218226568c41084df10a2516448484431f51208641081131cd62012410c1132b462082466c2eb12621f8c48948c785d623343f188c690430bac4558851109251642058fa90fc6137c22143e582260464ad188a311560d0c00980251042245c1f288b51286408ca75812905760ae41488cef28b220141758f7699df33bc698c2eb1ef533be0b9834329ba20a47788f771f2635d426b80390a7a0ba449b9401069d336e2b88f8092870d0c0098025204653ac49cc65b025124de34d84e7075a4f0a48bc935122e0f961f29750922f209417583430026009481194eb02520ae47bd4821823222c408988b50a52046429186050226568c45188ab0dce20842f889172d0653747d74917836a5bfc759886a904321ecad496ff105d1b9e0d7941888bf22d4004886287d3209c41484d7068620bc414830d0cc6572c8634119a46a22944518113115622bc2428917107e05cc22f88bd090a55743d5878f07d2033c98385ef0232208444f41198c2222d443184852aba1eb485884cd02e6060c88280312c8a1edc3ba87ab20020c2cb2090fd2c02432419682e9025e09d4373811888bf55743d590db0d3e0c34363845f2cfd245e45588af0816241445485290a5a148c28d85d510bd241634d84cf11ea506a47ec4df1cd523ce1a28497294523160d793cc90fb408c9dd94ea906f13d40dd4821863259ba40ec6b3219648821f2c4f109ba1a848d9936882270f9449b88ab104221f4089882f126621640b9881d24b250443d688d5216206041a181112eed2076205840f122a20dc49c411382260f940098025103a4274094487f862e5c8a40ec66909e20d0c24a844d097a1b5c9ec83152e3d0a6614c8e0b052e0a6c72641139042044c48283e50226207449b88fd1156211c43e887f11e6127c41b87150f5a42c486588c51206508497a48c5868644e4851927090ff0d0c2059259282251d424a87ad118a240c858865510fd23de3d5955c904320844319779113d21fe34484509043208449b88af062205d42449137243a400439687ab100222ac332891709fd208640a83e5926e044c455882107ca21f447b88892e3222c418481b3002600940108523003652b446e88db0f961214205887f025604d4a8888efa5f24cfa43fd4ad11b61214291801b040221fc25180130a365274477869f128607ac6968db10cc24e2a4a1c3432ee9242e2d186909113128c9e78889179923de49b88ae91bb128c33690e92b423a348a4488989464c1423f92f090fb23dc42884d72f0d0f9643e88f707c921f6444893710fa24ca1f2c3e50f564444455488987ca1eac49b85290a4618444558113104206cc25186c30be2181444488f709ee4b8c1d688dd02725dbc8b9886b23f6212246ec8db29c22372444c8e10c2206cc25185230a3604e4a5293cf22e622242d1890b0aea36121f2c937094622ac86d83e510fa24cc33288e106225dbc438487d926e128c1a2978487cb22ac43e83e511ef133cbc6487da1b6128c3328311113e5dbc43143e5926e1844455811310420f94a70887d0c22128c29188ef279e5bca43ec1b309460d1401085230a36006c9de94e3224a528ca6c85a30d42021c97b833d057203849c2830704be03da1f2c9370a4618444558113104206cc2518343068a008400d976110d24494a4e94a3213a23dca6c84bd0d2e52a47ec833b067a1b4c18380e1040603dc12f964907ca21f410589431dd10f962738cef1b3a)) (q (ReplayFast.packedGroup 6 0x1334201883f113e22bc4528db10f5a42c41a19105022251d440b88b4913f069c09a81a30632227a494c8b9115e044c1a383451252218c06e911b07f62294201842128365834454492991a2228c45888af02260d1c1a28f11114a105c7e388a908420fec41f80cf061624a27e3c8b1115e22e478888a5082e5834a0d4f1182260d1c7e348d1915e044c1a38f1110c623447e3c427254a52c40678815902a12240969293107d234678888630a4614a44578113068e0d144688607117a0fe421094b71151234645788a51162105c788886302260d1c1a288d108420fec41f80cf111604b4785c81511e6227a468c8a511a222c445788a92a021eb48658f0b11713c460898347068a146c06e840107f6382c21094db28ed3c2eb1b88ae9b570c3c6d54f05ac9a2f12778c02f2bcd3b9e017948091171344445493f807224fa772c4d7211520de0c488369d8300e4b7b4ebd82725bc275dc1b32dd53ace33a96a89d1f19a4b504e8d84aa55b21a7c53d069d39ae12c9040972708845c94e658b625c226cac06b1b29393626894bc83831ab40e04e0ba9be044a6edc0dd265535ae1318d6a815b02b4aee4dd789be42da6e4d36502253706a57811288d713a42354dbbaa2a592222ec4e708b936d624b92e4878b122c1e24db3891e4b5a6d8c485238120ae045940a88af115c4154da189be59621a7c039069d226e44d83151765226e33496a129c6226c44c93609b0b4e9c1018065206536061198d109aeb19ac2b0949e9ab719ac2c3971c99df3a9474c822719de33946d04cef9d323a941078e8e91df13444774ba7826a51947ef4a7f85f62f0a4a1d72b2df924fe29e93e7037924ee18e8b61064924e602383d928064d12086c10d1fb9220e26f8882845b24e449d822d0452089c6da493b927236cc782822b1e2124e649c893b0422084c6e4493b927236ec10c8f469273083c10b82151b81088e11189391dca083c10b8ed2844724ecb8d821b04463c2a49dcebd1d7608a47604939840e0834b7449359f62142ca6749338dfe1bda498c1412b3924a62688d5a9243021c973491f836a58b248dc027026e3fda134c269233d246609c849725e1245eaae8fd72c8924562389262922715cc135861c8f271e4c3fd9416921f112c15d844c921b0abc158845292130d0c00980250252569c22848f7822a5502475c171031d23a6269974491c3136c0d78fe491ab205445894ad114922ae0448fda90531214983878f11ed209e2ba91da904b0d0c0098025092a137c22597810bc7137ca5443e58d3223d208cd25d0f59044e08988b5107e22ac08c8825090e05cc26888e1081e13e43d587ad21b642c4474882707ca20548c584d10686060408884e1119e114c32d88d487cb22ac41283e511c2209c28d85291052178a46dc2ed1cc920a62688487081e13e43d690b102e623ac414818109be1344243840f09f21ebc3c188db122615c490d81490fc523ae268848710d359d427c48279156209447084d1090e103c27c87ab21b623a408988eb104e23f44344827904a1344455848711c2103c27c87ad216223cc24b84d102e6209a483c4a106860d141cf83a1011a5692475c1190226008400d81b311d61284a70808910b648b4a2596eb25c20382475c8eb02320f9441284f50886138c48388cf89e2233a483c8251156134424388e1081e13e43d590db11d222f2475c11911562094470840f03663ac2474c69f258123861f288b091a7408ca7588cd8222144e31b882087cb0f9428988ae90a324cc8ca88508a27144c08c88ab107e234c46688d189e22342466c5d5102a134424388cd1242101caae94110f56235480082fb11c2474443d48e1a6ce4d8a466c5d511521a7c0b984872cfe34a40d688cc91a7234cb18882891a7234c38a48db82224252469c7ad09a2238446988da91c342c40b98343068e10e40c180b109be0f7246dc4d10f5a432c9e5891e91a713443d690b102e6060c26887ad2162462c46d88d30f5605cc05a8b9705f22384a8296f92a9623aa470c4d10f5a42c48c588db11a602d45cb82f91af1236e86584d12795234627088cfa9b63b9a463c4930c0b13841a18013004a18142264513907e209408c88ab0a26231c466c8bd23f6218a463c119113e230618997228a27214c28983172e31214e0d9965c8a2752b400980250042006ca8888db08161c4c08884970a2520961f288ae884b1f9445e43e9862e511a1f2d6af02330f9408c88a3022620941f48493084a5e440b987c709a21eb4858882783020444289c343089a11442708637233623aa212c3e9174e23821f4d4ad07d2124c27a83710a26201417588270cea5db40dd84251065209e2438343068a21641868a7f087e451a289c34302e61f1c26887ab0f5a1ebc91f900121621e9c0c081110a260bac85488632eda1984b3486848a2720bc27886751b625db409590c910110fa62898ba707d219d4411849305d65db4854887087d30fa4499968310450fa621f8343068a12648b283a107d201acb418fc72cda21ea289c851100a126417590a9106606bc289482587ca046445188ab002600941a28021003620944138853081e1f2c46088050942528caec88589183004c01288ab114604641f28825104e008400d8853081e1f2c243834509fe57643d58859200213c433a90fd1066050482848498256) (q (ReplayFast.packedGroup 6 0x19a435386a9097a13c447184951fb2426432885310d264ec49b081991e41194e33486a709e2128c34486d321d60a24701815523a6527ca4e93b10a8244840e286529c071a9c36990eb051219a435486a1097a4ef4a4f85412b0a0d0c94881c520811a263448e6f1c063e341518f729c071a9c35484f109463dcc14f82951dd63da40e2854f0512380ca5281390ad214c2344c4a30d4e1aa4278958f02b605547b48f73293a0a5c1498f8d1dd60714aca854f1b0e14c42b4823c8907120c2a6902b0d124434195876d21622904b4689a0a21b1a2481582dd13411a26815854d09061a84193830314823dec34b84d7221a1acc3f887210d4e1a8425e868921454436151829721ff44e49c49690a0571a841938303205543ae2789347294a39a2844c63b23021fc43f790890f4e4b127bcc63b1041219e18589628a9b0c9c2a686a12c111536433867506121a8419383030d4e15347bc8141168255ac16981f91f9a563c0128f1122413f7635384bd2ac617da7edc49120ed018eab48141098e069433a86a900c53de619390eb0376124419390eb037612f418488672ad215347bc86750d4213c428091e708563f6c9978565090204f4a064fdb86124d4cab44f798d5212f4ba5849b2ad214046ad93d28a9b43ac43383090d420c9c18186a70d523f6c7bc81cb1f9a563c00e800f004a042c2a68fbf04960394abd910d1bee28822a6c67506120c9c35386a9037641c48118fe70a9a14c42b295689ef343ac43383090d420c9c1818fdd03763de481186e125213f7626381411fba06927edc30b0d4e3f6c87f91112b1e3de619390eb0376219c33a83090d421a9c25e88e309223de4bc186b69ef30c9c18182d3027a503431b8f7905b60b7c16e8984a2230c9c35083031ce543fe0d78309098e219c0a081a521d6120c350832706061a9c35480a701ca3f747e6958f001e397488690ff26da58927eec6751fb93f6e87581151fb6258a87fd57b221a37dc4c44fdb8612131c4338141034a19d43538fdb2ad543ae433867506121a8435384bd216e428c353830910ce19d485b813916821a8419383030d5213c425194a52ad605a42b485310ca2435e3489623107d431e3538675216e04e427884a32ad605a42b480871a2142de09c90b3ab1e0b4a851c49720ed219e43386a1064e0c0c24186a7179e0b7c31d8f79a8263de2433c6690d420c9c18186a705121aa425e849510ce112c1a1889d0d224eb4820cd870dc1219e241830b10ce18dc519899302e640ce9bf92709fb300940098343025252a2433c89d1fb240544334fd98ca2125433483092242593409a976b0aca59f278fc8e325213bc626b8697097a42c48658181242e1aca738c6e10a9e5612368c0492c3d120e78f8ef11ce21a84193830315ae0c2c7ec86a1090655a45e844838d422b5c1858171084a22dc19386a70d521b4418d902b182239a46c389a30d260b7408a848321fd40ae16f8f7aa0171a4ca4f849b03753f663698f8e9e3f1a8419383030d4248445a54ef18d420c9c18186a70d52131c7628ef10cea050418c81a5014e037407281131fb23c7cabd800f051a3f7616c8fdba95655a278fc6750d4e1aa478f4fd984ce37dc5cb4fc78a9648a278fcb4105ae0b4c0fc958f0a623c462a58547107d3c2e3b6832c9de31a845e84ec58d42582a738c6a1148539a635386a909e204e4251924d0b225a246c393b12de5393ea9782d69beb0c3ca6692889bdb1a7c1868de98656435499387729b93096c3e24d63a05609d25acc1e9001a054a5abc21324a92c5e10995e324a924a62b381ff120f005430648d58472088c59c48d1845e344245ec19b03751ed63da857891731bcc3aa8270916b14dc10685570af122c629f86250b4522be1bc8ef0915316c4304467f8cfe2d62452c55929aa1da42fa48a38e821c14069489f88222c5a445c2e716b1218e250808d219d217e18d95d1064120fe7348d631c9e0a8473848178b62181a40ac37126891b161ba893e89ff46fc27f452d9bea14b476782511d8914b612a82531e3d14a66f48dec884b0644089842d0322372445e8113068a0d1c1fc85ef102a22bc29484251172133c29688b5090e4ecc95a452d8322372445e842511721a6440a88af0a52044c1a3834507f6037443183f90bde033c9c388a528361eac86d86c508d2222c41f442586861094a3a88b4884b205445781910baa22a42668113068e0d141fd80dd10c63724212452982260d1c1a283fb01ba218c0c880cf102a22bc30885290a5a148c28d881710be17544548411114a23549c3812d116a58d441f481782260d1c1a283fb01ba218c0c88dc9117a0fe42f780cf102a22bc34c8817116a4e1c4528485107e4ed494987ab08d2505240bc815115e06446e488bd02260d1c1a283f90bde121c95a87ff22164ed441f419183222056089845f885641ea0c8c8b102260d1c29483450a4622bc46888a308be181c70588bd07f2033c06e842710c622940c88b5688bf22bc0898817019e037443188150226205c06e8863019e22bc46888a3125222c41a38345107e05c4bb088b508be1f1cb1a80ed0f561ebc3d8846907f2241c80087a70f9e17bc452818f082e15c48aa83290c39205e78588b111a2228c4578929102e218c0898347254a2294b1f8db0902f22bc0898347254a0d141fd84211152) (ReplayFast.packedGroup 6 0x53a2c8c10b07d2053c0d986d30b2212f4a1b84d70d2e2eec74c8eb70c2e23d427e4591862a2f32153c497054e589a194c4d709fa0a9e77887ac829f1c2c0a782a7094619a435083030216018c35386a9097a4d342c88c4f11b21c4c29889032ed60ca45ae91a91aea1d74b5249038cd2157c1b2868b189218dc480c48524491d76aca8e708b2313c4a5285911cd21b4c85342a7829e19a435084bd054e126c28087130eba12f48f348ff83f20b5a385c14f093612f428086690d421c2c91a875d886e419a153c2a707d2042c0318bdb26da2652282cef127bd0a9e0318bb4839b0034958414f87d2042c26b80630d2e141447f814f039a23d448141cd822a27248c689cc829f018c08583e90a0a23fc0b984d7030242c43d68903029e327c9b689cc829f0fa408584d702e6060438e912f0eba1a841818063098e18ec8cd89c9029e5da4172812b160a0a9c62787d506325cfc0d281cd297e0394b5e48ff8d421a9c25e90a3092e563c25e86970d421a9c031810b07d20c0c28289c3297204e433a817309ae13c48518111030242c43d6890314de23fc63786371202112a637c10b07d21a8426b8173097a1a9c8518111103f207c0c04a6f89ae05cc25e86a10d4e428c088818121621eb44818a118e461fcc8c14901920215a49d685512241270e0b984d7214604440c090b10f5a240c627918d18a5240e61896271859141625e91b50a09240609c89008a0b1a841f4810b02e6135c03186a7097a141483d8fdb0222060439187f3168e10dc6144505a46a1a8418183e9021605cc03184bd092214042828423138628445ef4505897a1a84031810b07d21244280850506061a5c21b890294231f6c38e912f0f4e5aea4e1c9cd1386272c31d857126663e82481c4d7035e240c4b489c5139a271c31d83ad1af24cea481c17309ae1f6c38c87230fe628444818c972ed22c0a508cc6f1919240e2738173075a35e43714901a146563c16a4713892a1c2e2a0946e87d328cc480831507d20cea21dc6a7062a04e4853958f02cd0fa6518843b1206240408583e90e260c54385471394c64f1c530470b8cea10ec35083e9097a1a9c08146b7aa3207fa1f4c4bd0e161adc1f4934710811ade25e89010d4e538c38584a30d520c5419988411b0e2844bb38d5f2d4910ee21d89488b2319a435384f105121b3c734443b80c610ec3898a310d420c0c085859114de122442388450cd2051c35386a9097a489431b84950d22112ca078d870dc24eaa2c8c847108a19a435386a9097a3f9424d85910a021a4c5348d87142603d41708dc6887728cc6be8713147a0c54a0f843b0d6d35f608584890e26489431b8cab8cd242622aec55d0b451c4e48187131479240eb57890180c628d2389ca310216290431d869721791ace26397128cbf3c848a443e98d4e59f4a718e8f1af9042e3508a43098e042c32f83e90d65197e350865f00c6042c5f086a1097a50dc603465f8d42197c56b45418a861504225465f8216197c35386a1097a1c4c481967d120219d40814901920659f4350890121621eb4484d3b5090e31ca480d67d0d4e1a8425e890092071a8418a8bd092034c4c08890a28e2705c426884e50216197c03186a70d42130c34b84bd1202240c62a8909061239a465590a302224c4c38990a10e32100c23090010dc623ac1f080cf07fa3262484c6a100c6315408586a7097a431c65596172145042e6d0810b1211368635086b32d5e301a484c6a113451b3e26384bd092a4264349855b2021197e36786a10cbe268a385c343293a0554a5446cf8da65c6403186a10cbe273c3698c55218e1a8435386d318aa1b3c25e81028cbf197c350810b180d197e25e8491028e1c2c35086a71fb6588432f43558a2a12f4a06844b002e04141aa933c8cbf12f4350931f12121b3c353865f224250342b281052ed51c2e0a386b3097a3f6435088b726be2f42359c0630d422f82344cda1222e032c94e414f85ca053a085c10b0ca71344725454d83664e52085c6a11781018e350810b00c62f02259c4b303010ca66c3949e80c7018c0858bb280c7018c194810b177d040e85b90a280c71534085869700c6135c5dd88f50f8d018e081831900c5040e081854d821628c2081c32902162efc26b854d02161a5c32990b10ec6432cb4886b30d12051c88293970063040c018870b03b11a26344896505d64394aeb8ae28d130c9c0e095d70375194e0858653158a56a44c846538f5a1f1c1938ac52dfe2eea2a6c10b0a99120e0dd8eaa8653120c350832706063d4c1948f7a8a9b0c2c56244838d420c9c1818f8f1d8a042c33a83270d4e1aa425e86d3063243ac0dd849b0a0210ac089900b132222642418d8705ce2cea241c99121522b12085c6a1064e0c0c2a68ec50906194c33486a70d5213c434481cb05123f34012810b1f1e0c640dd900b1dd6126c9d885308d131a8419383030a9a3b1424186530cd21a247c68eeb063248227c6cf8d0d121a8419383030a9a3b1424186530cd21a9c35484f11cde238c24a90990a621a4c6ad93b10ac2565409e8129001a010c12582671bee5a9459c4f8d8d420c9c181854d1d8a120c3298025002604a473746898d420c9c181854d1d8a120c32986891cdd3da6334849b25b23c862a086929dd719a40dd900b0a824b62737cf6f1ef6380e14a8e728d13)))) (q (q (ReplayFast.packedGroup 6 0x35226ffcdff04a23b2272dc9c906663bdc7708f6705421af47b849c985fa0bec0a98245003a149c14689c9036607324e4ce671392394a67ac1b319ea0becb948a4099eb252417e82e51e6228823cdc2fd0d7e1af435d8e5b04aa093c81e824919ea1e6a81ece57054239627eec2fd1a9234dc7ee5039894618dc8a4502ba762169272fc5692762088a72dce5b0542397a805c12d28f93f96b3d873b8d7e1cea79ecf2504a63852791cd690f353b2e17e86bb0f361cec7914d499c023b641288eca8e771aec17e873a99f73cf467d82491a913cf617e879b0a5a1cee81e873b1e7a4182798c2fd1dd23d2c6b7824f1e623f7635f8fd98d761e6a7e6c15b007a04a268bc2a10546392468b8de30f3609447234f8d854a396c1278e569bcb0a7c72f8255049e37941248e589cef39dc736ce6d05420a8c7294e6d9cda0a947744f41a4a2091a79ec1ad23853af611890c29d4700fc0f24e758d3e0c4473a95db052a3df2745c5450b413a0e18a8ebc9cf33a0c73c8e8a9d073cf475182091d053cf610682171cfd245648a92009e5704b424488ee9de7059c09995129d5304447f04e9b824a058a721c5691a212dde5c1857116ed14467218511226a0acc77945118a22390e74f8e9b05260a5c14a8ea91d0256547214ef39d3e3a0414f8e4282fb1fc4390817c8a233cac7799009001e1442795c0492b1e14640f54143828649d2790c1730ecd24c69f48141034624c4b93902c9de3018cab84eeb8cd2018c36b4edf836602040b14ecd89be12542254df59bea1c9c762d0cb1dc937d60b88df49ce3133c5a384152621206603188189cd30d742284e4b8366021c7e3961a9b8f2f448d18bd29b430a24b02863123a535f634e87ee810b124c042843f1dbd35365b0833a9a572d84b914d29835e4302655c66d23a531be24a913098c7135c881939898b3436c885975e94df385c77082531e55284614982971e01204e19989228e773ed4846470b8e161cec7a082931dad1cee15082971d991c2e7a48ecf05363cf2381c175061657ca380cd870d191a2626b92868cbf53ac8ae90708b2306aca4545118562556213fc7030e021d6480d827f0a22090a1f4c537044a3ec2194c5151a99086610c8264854f18fc31a426580561cea12dc4950901053e11894aa8217152c130903882071974227406380c62264081806311c60fa44098115038a072c7338e5280c7099412d80630206053c25e82a70e16267408183e9021605cc26b86a70d4212f47ed811103021c8c3f9918313410a9e12d81031325099612d8063054e040c1f4810b02e61aa435084c30d2e13d4132865f092a2f341948415082e26e434489b684cb096c0318103029e042c25e870b04c9096e03183e902164db4081814f097a164412d870b9fb24d7a12dc10b07d2018c0b984d704b64dfc8c1425b82160fa40a780630b221c2c12d96af16511c2ebb4842526be5abc602459180c6042c1f484d70b22462c26b87230fe6460c5e7459187d2018c08584d7195618dc8c587232c1d096e0318103029e0fa408584bd09e20c5c966825b0b221c2a3f1c2e518091c2e9b686b389ae462c5088c0484cb4f1c4d0425b829e040c359899280c7040c4c8814f07d2042c031967703722eea04bc417255a1f8a031c70b054e040c0a783e9021605cc26b80630d421a5c18a86d3179a226c4c88a6f1d5634a475b8d2b060e185412686b51d6a1fa412d826519de1b8c74a8def012e5222537c4d706663dec7cf86171f321ad407a87f11ba61c84b9e489b9d320ccc7a941438d4e19d4ab582d10ace07fc00b81432e491b3e0b984d7245649c235bc49128191646334967d1fb21b3a153c14f10fe0a9a21dc6a70d5217dc9fe435588b65b42153c2a702060fa4085869706aa10ec2c8865f0d6e5da45e746b795f2557c57a465f937a46344dd4591897a492c0a7443b854e2eca1aac2a702060fa408584bd0cd21c4c7ec849517661a9c21d83552e2e0c24b3e932d0bed10ee33486a711361a4a1aad2fb0d4e204c85d42a7829e0c54a0f814f05a2370433a86a70d4212f42fb82a708e6197c83b814f05a21a9c6e085f70cea0a9c239865f027a17fc08186a1097a13c41aa81290a8254f401e823f029e0b443538675054e050c2fd831503fe55aa153c14f062a19d435390b3029e0b446e08fdc8207053c21d81030cea0c5409c8b411b821ada081c2a7020610ec2c8810a9137218485d45918d2e46346e08bcf0d4e538c44e90ba854f040c0a783e90216164401293a1054d164608583e9029e040c2c886b7054f226c15346b7829e10ec35084f10cea0c5409c82d127424af419d8ebd214e17ec2ff801702121adc0ff83372bde0c1ca9781df02c208fa153c173054e30822c8c023274222fa081c14f087612f435386a10b2229bc33a8315020529be537814e920754c49384591897a50dc35394e31b8242ec9a388de8877053c0d989030b22128c21d8a6f897a50dc5e5459182160fa40a78591120606cc25e94370d4e1a8424b843b214604447bc8c689207042c1f4814f120616424e4cee9052a3b82481c1b302e6135c353890313924ef4251863708763a9493882890fe23a743908295030127260b98697231a597447384970652105c20a89c398b2013c631490383662f3424b843a8ebb1054b4a4591829e06cc2c8870b8676) (q (ReplayFast.packedGroup 6 0x224e2c18237038e450a447c0d310e31c143aa486d8a1a17d2435cf35049e3d3a42ecf392b923d4a42cc345068e0fe4089483981e60cf21dad57f15e9070e0e183b4901f4e6c0f4441b8c6a14c21dac5c30489070e04e82fd067a06b419b81c9064a03866e08baa813b02742eb87c4813b070c04e81ad03721cec92285d70baa038400f8df7112e224c41c91fb10b9038604e873b0386175c20d81b9035a0cdc18491e3248a038430f8ff3047225e2070c5c30b9e175404e873b0386175c20d81b9035a0cdc184880f0c6a478c92280e10c4e03cc07a8df7047e2ce446a8d612a7e0b1c465865b057d038629886250b0615841da8df701de21540708ec710b23c0a070c86b1b4e48bc070486b849e3c1c42cc20901c121567718f2d049e3d0a407d4c11bee204220dc09d0e76106c31ac4e10d461914360441b8b9e10b404e873b066e0c240e181ad0372106c4088635101e224c41c91c710b918d62e7863520d223aa1dac113076a3e645d18bad175210445d248519e06093c783482f868a1b34089482383963c7c4474805a1ba2b5220dc5d50b861f146fb80e52982007c20d817f0a61007e00f8d6c8757555456841c3813a1cec1d583370612191c2e781c5035a06e492284e123c6196c2ea85d7284a07a40e181f92286044c463842d10a2208c404880523f620ba428c85110d621544198c9b10b12146495885110e121ae8e3886b10da10447cc41c38baa138432d89af055e1cec2e785d7284a07a483484c30c8e07140d68a7f1556070cabe91ee955707146ae86250c3e160c8a1801b00420d14a2d4a7f81de530411e858324250eae2eb83aa91933d0c72e82951e7d0eae0e2809d035a49b4a1885d50b9e4ea4aad9593001a003c009803f02f60eac07d8aab1ae218d42708e531c120fd42388473200e189c75e82d48dc709447114635898651cc90943ab8b9e027439d83370c4a08f416682c703f2450c90986450c6902768af809d067a0bf41d593a91192556a1d5c33d05fa457c47586e306760cf417e915f013a0c4c0af86bf0d7a1aec2ea85cf0b861f141d5911f05320b1c11b8d1d14fd0eae9fb80fd075610b431281cd23860eeca4795670895262600e800f01991b8e8af809d0dc603fc21c833d05fa03dc88f917106760c4c4c4815f0612491435e862505321a34163897984460382371c33d05fa26240af86e322be25e42ea8d1d0a52447c53fc6bf0d7617541d58fb5007603324bcc6bd06790a1680482d481c32d145a68b4912f2326c554409d867a0cec18982851a3e29fc1268ac129ae057c04e80e1002e04a412686bf0d7a1aec2ea92990755027604e81cd0d7e1af45cdc6bb07550a162e78a7f049a2e6c14285d525310a165cd8a7f067a057c06b80db085a13bc19d824d1582535c18981010d7e1af435d85d526d20a141d588e32b1e41cc8a1841b0cee5cbc31343ab8a5a09341d54b9b94fe0cf40af833b049a2b04a6b8b9f01c600f429686bf0d7a1aec1d5cb9b1a2e0eaa5cfc33b14fe0934a6b8ac1085a0cf40af810100861af45cf8e7f1f1a3cbc1278f48973f2e6c72082a31d0d2e6e1508de495830c4c19e82fb28622aac216854b26b250b40f64aab9a3e556a53fd4c3067a288e17d88ea93132ce47448e9904363a92142c52f0ce2009c142863491d72e2c51089890ca62e42465cb9b173e288c8fd8ac0919300fc07b46e39a42054ca6b80fd01ee0054006843f011d1b3621683fa87c310fc8dd43ab9bfe3b5a0afce5b05f62b1439d815f22e20bec5dd8ecf02e629fc17d84d1075623240c143ab89a20c440b9869f09d21c64858900121b61eb40c688eb08b6118423480cf09f21b8c366840307560f842f783fd1771232653f8ecf09a21f940af82fb016a175446488cb228a30da0afc2fb1cb629fc7678e6d1322510c0af8e751875057e17d8e6d1322057ca2182fb1775057e767817314fe1a7c72d873b05f613448fd8e9904d62aac97b833b02220c24b67415782be055a767c2fb146129fea1c8a7e9d97507ca3381131fbd3b26ace82d702124c2273ad1fb15c907960f28fc11dbd39b617d81472e520bec5df82fb1cb62b14aa88bc3248a2eca72dcb611cb5399e24384f89cb71cec19d4e5586260cea729c4e124da4ee4aa44e0989c2114a6b3cd671cae3cbc14e8f269acf359c72c82951e51359e15182971ca9145e12281530a2e5d4a6a9d26d1aa53566936887c9aa7138424b8cfba772112a39dc2fd05f61cec93686bd0d7e564c229479b9936252a39dc2fd05f61cec5c58cfb0f361afc35e8d53049e34dc7f24d5385fa1f1435e86bf1aaa3f9267dc79b05fa3f743e28cf5849e095470449c99e7a3b62409c5b10c3e41d23cdc79b0d7a1afc6b48ed91e4a094c7f28e148f371aec35f82fd1e451cee4e4873b0d7a3e1239dc73b19ea204c14f82fd172213445c6910523c61e6a409c9c905fa1cec72d8cf510260ccc78082b31ca604545cc89891cea06a455f49c985fa1cec72d8cf505f618dc73681112b1e44243388b9109a2441484c879ba1622e543d6942e8e7727243cd8cfb1aa614b46ac8ecf0e763e326a9ccfb0f360a8476c4cfb8f361af435f8f491dae359c7658de48f371af44e48e67049e1e6c7978d531bca1cec703479b9cce095412786bb0d7e0a941508cfb0f35399e35e8e671cee34dc39d4e679392) (ReplayFast.packedGroup 6 0x7149d493fb01f50a1609f80dd10220a140a0854f047208dc30f93fb0b861f422a7c0dd050a04fc1dd8811085a071c9fd95bb01f6031c124885d17150a1609f80dd02fe204414281c727f608fc30f87d106d6080a142c237117e4fea09fc0dd01fe06b444583bb102210b409f83e10a9e187c69f85f9050a17f45a7454f835a153a2fec83f10b251e47b1454f885a03741fe84c3280a47b418e43e182523f3402180fa850b0714314957a827f222c07f81ad01ba05fc9508611027e0a142ff861f101617e40ff8d11001655ec44b4285828203740bf842d09e646743e8862708de11ec1b5853f205620d4347417f8bfa05fa09fc3bb111603fc0d6854f01ba0504408842d2542184409f87d10d9a17fc30f84c5034a21542fc83e10e164d54315828487c31a341f0485583fe0b1c00581292af64a4209fc3bb111603fc2a780dd102210b41b5814108f653cc013836308de06b441a81ff0d1e0b540d1828d0a32149c2d2824b0c52215441f88d51f9a04fa314d431007e04fa2a7c88b01fe06b406e842d09e6153c5c785d30c5250141fe919d0fa2189c0cc84c308de11ec1b58369205647b4347883501ba0c74a024835a01253c2314cb8f0ba6175c95086110bfe17f430f86290bf207fc688800b03d6225a314c80b12fe284c5b5936d16e117e6111822d007e55ea2a7c3bb049a50c40a9885c87c3068c7bd42878396071431441a1882251a207fc0dd085a03fc0d041a3906a070a0d0c0dd034611f436684c3098a05042a781a1076212ec2fc84f3050d068e21680dd10220f842a785ff0776067426286cd08f6068ca79833d0639222e06e8811085a069c09a854f033a068ca3283e116c21314366847b0bfe53cc18e4881a522226207fc0ff007603f2435c81127f603fa42ccb5d05ba25f209fc0dd01f6031ca7a813f2b71214610482228e131c243e3483588ae0b7416d898490172d6c4bd8b51141e53445aa43bb87760c042eb83028e17220444688871016534441a45c388f653ca1ddc0dd102210b40d680ff01fa00ec1dd83e08a9f037421683fd0fa21314a1a43e181ba009c09f950327d90eeea33889c850f13241dd85ff1275070e22b89b1111630c204ec86b1ddd004e009809d2e4100e601c8f671dc20a847b8409d8026027417e85d50b86420c6da41bf84122ce204ec5d52e62004c0d9885b07c1004e2eb8012803b380c7b7401380260074511403994223ba414d8f84803b004c35e81bf0026057c01c82fb0386027400e82870baa447a143d1091be607ee29681fb0e150076009815f00720bec0e1809d050e007414c42878d7e2e6a0dfc0130072070c39d81bf0a5107ee14982971bfd06fe00985c30baa420c0e1815f05f6027488f8989050e359a00ec287003a003ca5d403980260bec93680390e7606fc01f80492ca2170c8418e08837f004c17d955a8073004c17d93a88027027400985d503f600e402285cf03d20cf407980ef008a189c066823d002a49ea01cc1bf00723b421b9c363127106fe0e1801303f602741b9854f1e6e00e4193861110b2369c0df8ebf10a203cc74048519a7e189a0dfc22b207606fa417d03b24a900e60e1809d002607ec1b9854f0b9e3cdc2ea882f049e00e41b892d11e660dd41bc8f3501e236e201cc09d002607ec1b9854f105e093c0e18f370c2200e421f862711d6087c29b88b50f761cfc92a8e3301c636e401688928073004c0e1809d03f60dcc2a78f37105e087c12785370b9e175430892d11e6600e446486271a7e214444988b51b721eec071873f24aa38ca464c0f31d2520be0fd88390386027400981fb06e6153c42c8dbd005a3cdc41785370b9e175430886271192224c475cd3f10a123261b8837b06f24b447ab489380aa155c9f1485981de0cf2417c20d044a21446878dbc8a9f2ce441788591ebe08341128f0d0a9e371242cc21f043a081c6ec854f1e3520be77f8ed90456084c6d78ec30a9f03c402e927b0c4d0dce04e801306e60cf20fdc013038602740fd8df7067a23541b98d3f1672189c07a822184423bfc6d7822b1db10dce11c823f00ba49ec68241fb83f6153c1b981ed007e027480f93bb038620bc46489911b7a39740a48f42905f1b8c5c643738cb607ee0fd80130baa0274417804d268a10fc04593f306e603ea417c09d1c12564c19b833d035a41a4350832490230d1c41741fb8b9e07a4005809d03f6004c2e781e9007e4034408822d167120460e186e31c2a3d346de8f071ea208661bc821880271894449833d035a071429f809d066e004c40893bb055e46f430f858310b2450c88e83249023004c19b8893067a06b40e2809d10223594a60858311d60b0430f91430c62498c19248eb838a170c32c48119022070c0f3c6e31ea5004e44981c50a7e079c0f68583002618d48a146e38dc63ce2408c893067a06b40e2853f2e7218d419b83091022175447581e70b06450a475c1c50a7e41a493b81272426160c0f44893838623ac6fb9739013a0cf419b81ad0612204431a82091672224c0748ce5064e226c308827b0e9e1d1471a8f390e8e1f0c30f8f1c92571f0c3a742099256088467282091e96081c789420984125d72495cee91db2089c1078daf19ca3b0a475c1c3067a5304077885d0c6a224c59c889784423ba476c82271b5d08861108dcb04363712110c2212695))) (q (ReplayFast.packedGroup 6 0x277c27e8fc5034e1eb4858878b21961a2cb238e968ad726747e28d611ada0cc43b68bf10d8e301a1f6c3ed17961c542448bcd0f5a2f44858878b2196132e5a884fe87db317c3298c188323125433484f30caa06440a083192ef62d042408b9f05a61a442b580671a0a0a0cb6a859322420dbc30083ec8323229c24a8e4d1dca132c7708190914f04d40d3812521e506460c88999114e3f2a265c4cb13393b9632a849517962f245e887150f5a432c3c590b1091213fc5e64ee1933e277e20a84fd0f5a42c43c590cb13461a2e35886370d161ad2470c3fb022513fe20a84ff0d17581c8d88349213d07de1738b5e833323840fb85d5033212544ef868b026a069c8738bd30cda5db438dd3471fed1a2e60484d10e361c5434589ef1cf3425446691168e371eb4865871b1cc218dc9b78e79022a26924efc4392db21954093974f0222445c41296b3064e0c7460488bb1d0e277c06e94089da331b475fc9c10ca630924efc4d113be27548828fd728d9309e4d281151785066675f8dd7092a370433484f3213a018c8e6960b1dd64bcc8f68641033217ec2fb8ee1184d07de0fb84a3026a069c75f86ad1cfa40d489d9465023a3b1c9a394f89d8f0c9c18e88bb1fbd3afe0d3974f2c1507de0fb8ec72276483c73e81111d7e2792763d13b022239f47438c089cfb1254906468b89a21c5427d848513a907de0fb89a503ee39f460484d10e2a1eb486596b30d1618dc736d36f022a43d4623468bad66125433684f30282120426f9117281a1a2c00b8177276239b41b741f789e607dc4ce8ed100c61a5424a8ec70c6e190477089bf120324044db4ee189be375c4128495212a0d4474088e30a620d4c94d4ec789be3b1c2274ed1adb21954763c111222e3afe268910521621eb427d8485132d3a4e08886371cc107de41281f71d26018c24a86950e2a1eb486590b109a23afc31b936f022a49c46114ebf89a2137c902844e9d7b1734a294e93904a07dc031869517953a06219917e83ef125433496d90caa044488b8e8102de05e40fb8bcb09a24dc20fbc4f302820c645a08b9f231e07dc6824e81822219a47408bcb1d0f13449b54e8189e6050418c8b9f034a0374a974e7d98da134438a87ad2162441408881152db2309273cd271188d39d690296d89cdb13cc06e842116aa2d942b28fea9cbb40942f24e5b810e2e92273c4e726193906a5a80fe9c6704446f94c1f8cda128c2cc8c1f0d2218bcac78df29c07022421f96c29be7021c3c24de583e65b944df4d71861e2b426b6cb5f05b630726b3c13509e64d0c73e802685831d8c86582c08587109401342c185820b0c0ed83049ac33f14adf42c182e61a7c18682c122093506336969c9a4f341416a4d1f81064e12160c1110581147634f851c82d704dc03c816a9a3b0bfc9754d1789c6445261dc7231875341624085692d1d1476aed827d183d146e25181a7026a3aacb0590f305724b848e9868d0cd6215428d851d2d9130ee3f98ee4986f1a3c82786929773168c1114bad980e267481c90c49753138c2f083010d812e96605826f16912d76858876316b92e8e2ef94c48b1f14542c7953891bb2d0416988dd047d2e7e33a831927e9066e0cd8100955b498c2e591688b170b6c556457f8d1a15fc2c590bb22424afa256c66902820c645a0973f095a17fc0894b9ba19a58425c5c7612d212dde1378aa896eb43ac9794b5da1960b0a443c4bf0339132e2518fc5034e40547e584cb0a3a14940e381c5110e168c73c434186160cb41a0876c896703745ba43e789660f9a5aac0dd22990bbe18581710302208487f8719216240043b690c906560cb4097826f05dd2d4631b86b095833da483342c3ad220b0c89c4aab85ba566a53fc4d7022a4222511c4dd0a0528460b98182941f1fa484548238ec6208a38bc4d72796465c3574285850a01b438b8786931304dc0b549858366539225bcd27096d25f617c866e92f73bc417c954a92f319a4a38906691d712ec26186c091bb0a049fd48c982e6591245fc0cf1d7519be1898336887710ec33745f98626507c2fc401d9ef639cc00e82a320123e82434c4cf10d1226609c84a3248e19b4874949f0d1e0accb97489389e64d1ca5296c8911b069c3eac7d5098e1a52413c76b104e1db2445c4bd09860f7242cc719216240043d6974c90ab0224a77483fa49a1664251972d11b90b06b2182c0906b1eac3d688278ec242c4411d0cb0061202e03192f28fa3069c92784c70dad1e262e296808e170b7c19846cd9db61996124885c87d7103c1f5462b8f5a4ed2314c2ed1ef517f606291ea895b490c7754357895a0d5a2fcc1ab093a4c747fe803d28f500c60b9969109ae49c489c9397239600c22e1d3d708d61db22a7c4cf095712241f2961088d7432c845441f82e61a6c8c243e189ba141a1ddcb77170d0ede1898fde859b122c23542cb85960b34a97435789564b3a1a7c5f10d32134c1d6925f0f121fa41ab428786221992142c48d00da209a0bfcd41182904fe9a4834e81ff10b406e88110776222c07f813f07c2153c142828727f605fc30f823e82ff037421680fb02fe204420f83fd280e12ec26183b7018e3c4429885eb0d8218bc948428783920a1c2e180ef1bee099c41145c3802210b4a1380fb0c3e166420f95af0bae0332142c42d01ba204409f82850a9f) (q (ReplayFast.packedGroup 6 0x2f44424c1f317a51dc624284171b6223bc3d6812b21624ba4490431d832203e434580810c3a13c43348771027205c426884951092216408889211a0a0b5c16a830904fa1fb4195831d17060b6c620431d82e2134418e8bbc90b3134442c9312909305c4268849510920c2c42c87ed065a4c4c7199646909305c42688139092a212408889211a0a0b5c16a830904fa1fb4901832b04de0c7459d484989a2051c17747718c3a2f3424a8bd10b261dc45d9889d17922cf402792b9136e2f1a3b8c4950b2622745e4804f178e36c43d587ad200242c498981111092248230ecb5115a60c9c5638ab3249a15bc9a381390cda12543b88c370c3a164c56b4ab3a49a04e433684951aea4ec42ad82d70982217a3b8ccab0c6e021c3c2934f02222b5c34487708c3b013c9558b2115be2acc58d826f257217c430e4b5d863e46ac7c7459389a2164a5a8cad313be2b5c09c866909e212545a88b771a0a0b5c16a830904fa0cb45c5876a96a3125404387850222144c65549df864e20624e9c123110526de8718db08ee31eb46d88aca8c3b1dc43b987cf221618746d8840f1622013c58d4081832203e4345808115a2051c4db89d3175a334a4e9c0810d1603e40c88ad1136e32ac31b90c5181126de0b88c6b09ae30745a88c6c8103300c603868b032203e45688bcb02720c9c1818669028e12545dd89b7022224840b495bf0102435caac90f6936f135c17746dd8dba268cb72812d2726311a36ec1f3134a04b48e393932c051a2e0c880f917c91646572865312e113fe3298ade86830c24a8f418385ba1234b8740f98caa146c1a0819101f25acc27f81830a0b26fcb728c7683075acc0f989c103e6134424a87150f5a1a2c8588c652dba4c4a07cc191068213fc07c8591134503e60c88341136e125432a913109fe19a419381bb09a203e40c1830b10b220d49cb9105276a13f40588111090a100c08084510732274a0c1c4d1092a277c17796dd133103e60b884d1091204b438a91c70a0a4a4c3d68309257e1b7406790b1283e4c4c0c181110162446422883430a86517c30080f90722110a4dbc4ff0caa2f442c88bcd136e445c7388998936f26dc18588351b6113fe56b865509fe25c4738896d222e5b644b5811126e636c227fcad30e2a1eb4865878b2162122424a865509fe134473a8acc86831954600851b180e267418590fd06821c9cae08b5d03b656fa28dd1a90a3530060c88ad097cb0c9c0dd960a976f1e145d4c1110c574c4c85090b108b618aa5adc4d702e22d46b5a90c51bea0a8c89f4591ac7e1c521c7c41521e1017e0d5813509b254cc2f68591093613cc3369773268e43a49238fe7023a359c1c7952f00be528416a4591824a1642493c5410d192496939868c922344ec088882291bf18dc41082950ecd229e73e8c088a37195409297752e9e4b9ca2f868c895b27bc3298c46863b0a8c3b341918dce06420cfc65523de150489841918322067c256913b0222208ca3a83430d8613cc193899d026a069c873851b11be0c745d34881975236d2411c30d09a21a7cb669104895b208c25684f3026a069c873851b064e0c0c0d386c3064e0c347534823914e12b64ce89a305831a64268830d106a5b34baf88230ff1067e0c882c109a21c543d690b1033e481489d419f85821c543d690cb033e12b441486370f920c3488382dd178115ae18482d6895b194c2a78c22833f5acc24a82c109a21c543d690b10caa11643db87750d86067c2b594d0833f0c9c18e8655092a12b484d81a5033e11ec06c80d501ba03a407681132caa4e14b6b8e75231e078c0f08e6888b312fc0b7966a85830b0422c913b02220c3444082d888b311645e5471ba27651d4025864d213647c4346866b0cce249c2e492c688b312548fe42c185821c6c61e869f061a116238dc30d0e3618dc3e487f30eea0cac440c2dd17751c6e38d88298cda426238dc30d183a1a7c22c42c1ad6631ac18682c103ee0cac762876c8583135c32a83272136198494487f921620b02363c66d092a41bc727456b822e2cf2256c47f213503fe8fc80fe85b32f9416c4459822a0b7416cd0d5065611a422c91ae83231b9c0c84199ac42409a0c8c19103321ab481a8c09227651d402582d9026a069c873871b1d8d0b6689d81111d0e26920ccc191033213cc256856b05b204d40d390e717a6146e9a394a51fed0b6624a8e4d1da219b460486c711022694414863705b20b741738b5a85b305042798d0509020d7c872830905b2503c25f81a5019e037428d48818cda16643488637134a20a638a87ad219639b22b5c1912d662f4a28dc7150f561e3c93f8c008997084478b44ad833239340c88495095a302428d86c70ad6132c621936d19ad1b1e61c865313b9164e20a859309f912b60c881991c9a125445396b3095a2fe4345c9c118ee2f3438a84150b271eb4858878b21961a2a2b5c9df13d512b660481919cfa06421f6c911105224920c8c327032212b46e0909d00c60c0cb0592f3034e12548e686410ca258142fb81c511c622020c8c1991c9a12540c883ed111a15ac2c98ee109961b1c3298c408d8f4db45de44cb8e2a1eb4865878b2162122426586531781164e4cc8bf726da2eda2b5cbf1133a301c0b98b470fe21c843ed8bba87db06640c883270606125472683ed0ad62f245e68495082a) (ReplayFast.packedGroup 6 0x180432288808ca300441bf849708c604e444681730322134439581110ee219443f6832d1cb605a23b8c30b15a91cae42c86508e3f04d40d3917886ff0dfc227c191089e1c543d5900121fa194238dc30b0e550e1632d83848ca3004456a437f83220dfc22780110ca62efa1bfc191002219441bf89a08ca306442c9c44f0e2a1eb486580112c5e304228ec0111825113e00889a086ff004432d84e109a21c543d690b1220a044481b8e09089e0d242378c0b09a21c543d690b1220a04443db87750022045c5f48b49070a2e5446486af17ea05245aa837f17f9118e0088bce871b0504b9f83190d2a0c8e26386a9034a03743048567173d06460088c0483075c9c688410d8cd2118c32a864102190206290958e8023020491a8010821b19a403195d2802302040c881830022147408681390cda126c193832105ae136427691d70a1254ba008c1910102060c191832700224df431b86550c9a19442c98c0f1dd6018c83d838d10bd164e0b8830f218a27a430e8c4085df436c6fa4011832202040c1832302e20bbc28e86550c9a004418789a30c3a2f02008c64d0caa0c9c60a80112c8e0c0c7a940118caa5e0c26c84ed1dd6018c008907b2ca6356c42f84372e6a5624b9d90108023003c008800d0caa13642768eeb00c6356c42f817b2021157626a977c8a3b02049be818285df0644040818306460bbc31b86550ca2431428e8c2709ae05c440f451d8d5a19b4031907b0daa0e3621b947685df02040c88183064641c4088817109ae060438c900121fa0bba086c6510c820432191c32315a5043633681391fce13b4a52934728c2136424d80630daa41ec92691cf0c0218241c6952f021a0b52282c4d71e410c8e191937d0c9a2b5a1f3c4d920f6594c38984370cbd0c8e33684d920f6594c389842b086e0c8c56c8acb159e1e4456643238d5a19b4833431d89b241c435b940f020a0b520c1c0812d72060a0f9c76b0eda1e3c85883e6830702040c881f306465ca45e689df17a205c40c1831d0c6e4314612903313810c7683894eb02220d2418e4183830618dc8628c2513820b740969101091a3f3c62e418389ae05c483891170222060461d8c251382060c62e432383ee020218ec17109ae060438f90b10e4630ec3c6876d0fe62704632811716c6581c20484130a0907de32a9071024e53ac24d907b101a24920f9c191158d02060c8808103e6193489d9475009607dc336923b264507de89d811103ee0c7473e877111da0b6218ec86505b351d41a1914483ef44ec088864d03ee468497f8e7d1ada0b64ae1831d18d907de16c9729064e06eca3a83430c221c6c9a081f72afe0c8a16cd475068621bc8a241f38102064416c81f30a3a164c89d4395872a157228ed13b1cfa04444118ad883e707cc4538ad10f160c9c73e95b10cda14723c5d13b11c651d41a1804b039a41cc32684e1092a503c73e866d064e07522c9c11110b10b660c8808103e62f2c16c913b0222164c3b8c30f0c55164e2688e7d227604445e68c25262642c43b687ad257213f46d88b63081e141662e87d318cd0b6673e82d8863b05c4b56930a83e75acc0f9909d063912e67dc912d24c10c768d082d9063a471c8fd89c0863b1ab4184830f1b8d0b664888afc83e75acc5e540f98c6e44a2040c191064e020407c831d05b212e428285930ee2307c2688dab03e60c3c1958bc105b62d2a3b8cbbb16b6301a2c9c2d901f20c9c2c98c1f09a204e40b884950ee21fb41958bc305b62d323b8c66d0612580c16b8b4d1a0a0b6c6b7459381f23022282c4b90322020418e82d901f2164c5e9878b08fe248408885048b27020425c831d0b261dc43c5c78b03e62f423c5cd6d2d6a301a3b8c4950b321a4431b90c517a1164e0c8808101f22f4a282c30f0c561984187817118d6135c89f928889730644040831d0a0a0b6456885930cda118c09c814701f2125419383030642307c3b88f7306120b5c5548d050972337ca1181ea8ee30b0457482db15751b7608984ef2ef5164e07c8ad88b17121427d4463892a1944231450583220c7404080f915ea06442828ad923562b5c2688adb0d32162c6f44505892a2b641868afb0b32434431b86910cc2416c8ad848515dd0b6607c859305b220a431b86dd02e21414862830f13c630f430ec12d05ba42aa282d5bd0c390b6607c8593105218dc16c877115ae306c3f8910b0a091dc6268897715d6383459b42d995c625bc596811505ba35c416c4593958e164c6f289c1025a4e4c612461d987e2794b8b8cd28b27570c63589bb2e2e307218ed6b30639141638a8962863b064404080f9063a0494ba797751c9a0d2428285930c3a1dc49ad8c768ee307cc62e8c65090a1044b0887ad0d171e2c86596068c3b2bec0a382c115f9164e044859725da380a282c0f90a0a2bd228dc6550a3514166358c6d096337d476287f8863b064404080f9063a12c4424850489632bec07c8afd0a9e259a18ec191010203e457a9765063907de0fb89ba863b31ac63689bb0d3212c207ccdc1213a03e45f293471956493432090ba81f30c9c84e88188103064407c868b0102187418e8593181a07cc6074593913a164c2688c15061e36ac1969647269e1dc45f545939956194431b924d268e04e424a832703e6164c5598bf910aa013c0b48bed022236c434487ac913b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c19381bb03224aec4b1438d8736167a004c0090c2226941c6899286471a54191973e80131a1404d8327031206ec00481908d0b1a14193872512ee20244b888070b26259a392c993246e269238ec0cb2ca11a1628089a30bef58c40c8455da042050446e823f24de439a280c09b133912de99a944487df0fbc304446586363e3a1e3c2e90e490b6e33e862683e706048f0878a826304c456c409bad72026a098c861221d026e098809b078e0d02098c13109b2594a098c13103e60b6c25b819085b704c41bf81f3013612440d790af178507ce098837f032215743f7813105d6045c91a809b0922136400882db266a1404a1d8819080610ac32f86370bee135438e86a1022a064424782eb2ba245f42f7830915561a141958b1108ca07ca38ec327063659347be45f7ab522c3a16dc1910aba1fbc098811505d60b6c247912f0bee47142b88b1885b7045c5fc84d5022a1c7416d81808abb1fbc09881150322045c91a881d0fda157240ec7ef026206442478117246a026c24884d90a0210ac3508bcd2ba245f42f7830915562c745898b2309aa1fd6b4593068abb064424782eb16622fe40b8855c8fdf026c24881af240104c64c887f50fde04c44b147ef8fea064408b92350136124400887ef134a4cd4a1d865f0c6e2064af4896a9033064416f8cda8feb264491a819105be1fd44cf8997035e17b420192a10922136434e879313351fd604d8491035e42bc4d247efa46a267a3f6c7f515a51a161958fef0d091f4e0d38ba68f1b15642fa478b9f7606420d1c32703451dc67e089428ecf467c0c84759855644221f4c02d07d10a9e33382a68e930ac4ab247198a6e3a32381d1ad03211a0e24b89d287a3011c1e845af8f8e0642008c67b00211476945912b0ff1139e32696a688d35bfc56b43bb8ae60eea04dc09b283111868bb8190875f425415c911686ff5a0c0c842db82e22b6213fc30d1829037e16f9614804f009c06f87e683b30f8c452409ba46a026a098c30f03220b7cbaa8fbb2e8e04443b7845b20e21e9c638409b836a026a097c2df15b5045e248880c8137026c08b813113d2276426b81af02e61a6cad9897108c24614800876129f60c2c13f90c9025e4de2098c1af03b2045e0d781170262268a13fc1912c0257a43b68637216248148384131822e026c1bf82912b661d84800869b02e6135c4b1899906161184a7d90c926f20b6c097d69105ea0ebc097813104fe034a1bfc19109ae219c8cc8990822f026c0d78191027e064417584e70e2e56a408b82eb15522afc56681db168e1fbc2fb856f0ae208fc0458aca822f0bac2b981170bee1dba04dc09b133e026c0d781d9832256a4569409b835e026c4d18191027f56a456b409b8a3a04fc04d8e79132d026e14884d7032215c424581730d3656cc800876112c60dfc18594fb219209b4b4882f50b5e026c234812f048620743a4875903b1118eb26832a827f04fc3418702827f064417583bd212a0d4488b8111057618dc15c84630d123dd4771876d0d5e04fa381c1912b522b2a341c19105d6135c2b885f70e3a1fbcada45f78f4e4e74ad586828a3b139c0c895ad0322139c73c851d0ae226440c8863b120514764b588f11355139e0c8844f096f56a4562446385d615cc9948116889f0644175863b14fe045425a868918c61f6496143c7a0f6196c1e794ea8323064423142ef824e220a16dc4d7016a0f1cb22419183220bbc462801105b62b521bfc30b2bae3c2a16dc2db03220bbc0088c1122662684aeb872721f90bbe0c8801105de304c1bf96b115a90dfe0088bf5032248d4185801105b630440c88ff12bae0dfc39393d113410bbe16d81910022113c6088ad509ae05c4862863720e204440c082ef0e31113e373819085b70644248880d03220b6c1a0c65b29d6586409384dd2ca64d1216dc2db096e113c00889a115aa304c5fa8bbf22fa13541a044b7889e004491b8c12889f0b6c0c884910022113c86c84b7134206440088c0b061a2b540b8921d20021dac94185e12e7112de0c888c5089f064416d8011096e0c344d08ad517ea05c490e84d50e4e42c42278180896f139c36184e9032213740088c0b17ea06bc6ed8fe909aa182c5fe8be90be245041d681730d3e12da273d1590321113e08896192ec626821bfd6ab17490b6e90c81908583164c33a94f2832306440088bcf089e04e41bf82c1034e519416d8dc10cea0c645a08fde85b7113c16081a7092e04e490a80111046304a160c01115aa00443b8844f09ce04e40a382c1024a22ac6088be9106a17da160c0110ee2113c24b84e7058219d42788173027213443818859022237cc693827d177e0a8c16d8767170d0b06008844f09a2051c160935b1825139e008837f064e139c6e088b30b25139e22791a1092e04e426884e726b61472273c4d100222b9c59a88231bda044416d8169010e2ae2160c01116660b0459a4461a002139c23090c88ca313bc33b88c28bef1214b08444f8022113c4d045cf8ca63112227c44f06fe18440c894d10a39164e33a92630d42173c5d592390bee4afcb33444f889e118c0c892370b250dfe1bf86510f16118c0c8851d00220c34268878d061a0cb46d58ad48f1b004424b8ba5010e2edc56a478b80220dfc2318497034e54545d28e988e571a84ae886750272125ca1d91a12466) (ReplayFast.packedGroup 6 0x4c74a0f8ffd112a0bf419a43c380be04fc160437f80be267409fd739078604fa1abc6630be20dfc1b083568787510c00491b315910dfe33184e90ae21e4c1b09324835700245ee413f92c6026c17e813e80bf09fc02f899d058206ac56843238cda04e4191969f1efa09f487f82a30a090c8e0b984d70666474c46f8f7a835706a472a405f8646017c0db81ab158906de0048bb480bf017c0d58ad7036e2b54a3d81111ef106de0db883f2d2506ae09c85f92ee65d4202fc009159200245f0805f02da06ac1b5c00917bd06ae0d58191061243b43af43238136577c4b1427f84fe2f2a160c00917b509fe13494ff1325064631d819084d300245e241b1801226d20c8c4d722d905b60048be2827f06c4755413180122b2204dc009132900460889037163100260c8809b0012051c193801103760f0a008c13f026205b4134827f246e00240c882eb00220c9cb5b427f8012064417585af0f6e1dd43578bcd04fe16bc3d690b10baa23245e4427f8b5e1eb486584d127962f42134c16d00222e3491b80110bee2e5a0b6c5af0f6e1dd43d690b1002200240c882eb064e05b413486af21ca0c24212827f02820b04a0f96b70c8e0b2c2e4914311922fca165c67711fd0b06004837f169909fe004837f17a505b6008800906fe2e62098c13f013604c45e59237013604c40b68bcb02820c6433a8173115a1094008800903220bac1938305180e1a6c38b918518062fc413f9625173e0b4c0fc82830f1109fe1758f4282db00445c8413f864e0044180816c8167124cafd8fb88023064409f801105fe026c0048147064e02cc0dd82eb1d3d04fe13f80090322123c1759641027e02cc562413f827e09fe04d8bbb01660644004848f100e0c2c55540b3802202cc17f816d832234c4004413f8ca60022059c011016648dc0b6813f001206363298bc282db02cc0089237026104fe1bf8008802306340088191027e0022008c0b3028206340b6801105820c24191827e85830644b70800882db06340c88009027e02cc0b68011031a064400482eb04fe43920c6c5f700230634098801100120644ad4809b15a202cc04d81912e7e0c640a086950faa131c35481a501ba03a430485670ab6300ca8b87dc83e7081c77a418d826202cc0048191013656a4568816d8cea5cfc18c81410bfe2d0408985d3087504c6004837f0a0102ce004837f0e4a194c5e98bb3026202cc5e841318bee1c92059c6a105fe41a2018c1df0b1d0046004809b1776113c6034009801202cc8d08131002216bc3d690b109a200248828111025e00442d787ab0f5a432c85887610e122f44b2680308263002405991a1002216bc3d5816d0f5a432c858876103220634174813116950636008816d0322121cb20416d802216bc3d690b109a24414088800902da04bc004816d0272063418480110b5e1eac86d819107e21c2456c867505ae346c24b8d04831b00240b680110b5e1eb485884d1220a04440c884870e12518c174812f155105b63848ac682630c2c01840b3802216bc3d68131016642c42688009240a04ba098c011026205b459d8191090e0ba4b20416d826200442d787b70eea58040c8413182da1c24562870916ee00442d787ad21961eac86d81910e060c242128ad307e231840988ad682db00440c885af0f6e1dd43858767167504be24b8df2816700442d787ad21621eac80084d10e120024193812f031a05b482c91fb220a43240598c25022204ac043816908e257da0c6c0110b5e1eac3d690cb21621d84384816d20b200c4611416d80221c24b268702825f00442d787b70eea0644384812f08c502ce2d787b70eea0644381832b05d22d3a008c0090166021c0088725010304e43bb40118322004416f86848023002400880810fa102ce0c880b305d2026c5a240b388c20042040c081061e05c40c8866326161d6c08891c881030c3c25881710322026c496892f187a5d1cbaa875b08b6044431b84970166446466140118012202439287d10a020634160809b23422eec04d81390cea53cc47984971be6048c185811d0222528c27091a1010e13c40b8819105be05b4ae0801126024aac1b585e129ea07cc3c580fb09aa1dbc2018cc10d3a32c2008c09b06160444a798171002202045a98bf109aa07ca040d52f05aa02047fd416d827219d4a7988f3092e37cc185811109e205c4193832d0ed61db43b090b1030246c426a872b01360c2ca79816d04fa0b4c16a82cb16a62fc2160c00902720c9c6e082c0831b164c04d95bf02e20644185832d0ed640040c6845b2b7e2d141e38c028b27026c6e08327115a164a404c80901361c943e88c07001204e440880870eed20460c8809b06162d1417488270655202628087250fa2026c603867500c6026c0c88bbb25ba54aa403c09b15a11f4604d8ad10e131f4440387090321201e3e886c3001204d40d390e70fde026c4568ff68fdf044c06e88111c151f763ee8b448fdb5194b3c47d180121fb43f7888d0b5e1eb485884d10012441408881910f5e1e9c24381a7240e2f1c97b8b3d05d215dca318687061219843e847ef8fda00245e988070fde0c2421288bb0fa5201e0d3921e8fdf1c0c5e145418a8216823f6c0090e4a2234280472581362f2a342c09b1775140604d8c0887d7446480b439b8be20faa004c19100121c2428040098012)) (q (ReplayFast.packedGroup 6 0xc441868b0083a306e475541b19472290c4a489f5148a4b4c9c08b46830b464c507417d8b8240fa0b7d01919d104fe15b82b5135d04de2df86aa80bf002426a84d7191d010e021812b00be04dc5dd4043825604fc0a3805f049a045473981cd02de010caad866482df093471195931dea094c0b7413d9ef60a4c7b74025804a04f4b578bba827b0094095805f001204dc6164025825635ec09f814700be093408a8e73030a009409e8edb223e010c26f8dd729ce3972012c05f027e04ac09b8f53004a05f42808cce82fb0454739824d0d3205f4ac98ef4830b017c09f814702560454739824d0c2204f477a8edb03a2447c1de84df08720f641e68f991d563e54a2b833f1ba504f61269592804b04f402f813f025604547398137049a3344669826b0c7606b47d080252776010c76d416f82a63ce209ec05f027e04ac08a8e73026e35ec12680091942328c26b92b70d32327c09e93ff0fe2564c2f487211dea137c6eb85e51cba16dc0b78f3904a6061209ec009027a12549818c4e827b2dac1708f7a826f09346ac849109b241eca0c880d088203cc09e4025828e238c094802509ae0edc2898c69091e0dfa095c05f026e04ac0af81b6826f04dc095873b036250648f1813f0fc63a920d8c05f027e04dc0d8814702565ca4289873b1d4905f626b825502fa1ad213fc2111d8509ae6688b2d2ed2334a095c12b00bd06c6248812b0e76480209bc13700bd05b6126815f060d04fe09f8bbb02da04fc02f824d036206cc14e84a304d609fc92393cf1d4655345a2426b836205b414e84a30366017c126889904d6392c0438d750c723614b8c426b827e06c414e816d0366017c12683071132004c0f28b5f039e2f341358ed8853b05b40d881b3067a05b40d8829d123205b40d8829d0a9a017c1268307002604fc0f285a705e6333465a8b7f0aea073c1358ed285e747fc5a2429d827e31a402f816d049a0c1c0d8829d1aa60934b73910903660cec04386391c9608fc01c8561088a361214ec24d03ca598477481cf16bd0a5e66f8d04827b093409e4287892e49b49dc9704836304fc4ce416d858204feb5796b9013504f66fb9621202504de1268300826303147fb8133026e17f2095c24d060d017e02f812b027a04c45dd84b1027e2ecc8f18bc0827f55445df4131827e04ac09896af028e05b4b948c0682db017c0958131027a5abc08a818907561f8c0d8413f80be04ac098813d2d5e05c4b8b87db2ed21c8c3f987c90c6e301424a91492afd04f609896af181104c602f812b02da04c41608009176a04fc00483e7027a2f820d8c12d02e21fdcb8584a723e904f60a3813f09b2126c0b897170fb60c2439187f3027a1f2209fc009176a0454188812d02e200243fb84a71f86198c5ef413d8c6e1adca07813d2d3d04c602f812b001205b46278009026204fc0d88111022a44ec61941b182e2002462a84dd252a21dcb29842b179a312421b8c4d189613548a095cf030104fe0048c171a4a5c5a098c12d001204c4ae38c308263002408a831d18a6123c692970a82572e44095829d0262017c0d8813f181206241d591e3180e0a1c75490e8850f0c8c5dd413f80be04c40958c09135a04fc28289e2836304ac098805f13760a1c0d88f7b1b423dbc60e82970c9a3e820d8c1b118d90a1e02f8131053a31b417e81b08413082459e41b198d655fc1438c1c825704ac5c84191816222fa095c29d0262017c0d88bbb05e604ac17e849703210bce60482f3199e14161888286878b5674b9381fe85e73024331812b092e06cc42d93cf22f604448c98fe10fae32dc1e28b80832306cc9e785108257307424b819105fa31a46368f7b05c62d7c92b812b25e10646634957f18da30740c88c6a836327944f0869f02e20c44aa387f90ec60bcc4d6819113c606c426a85e113ad02a60549486853b04c416042879fc2464cbab87e9053a1f22098c05f0a0a5abc09883e702da026c26e800922665bfc64681b522e2475c28485931902325c8a09163050d06c6aa387fb0f4e1fe4858817124ae472c8828295258504c609896cb0361164eb7f8ca482630024098450580be14142c994ff0962268a2c9c05f0a0a53fc4d2450582da0f1c258d1932b6504c64da96ff18a5017e02f813109621414568805f026212c42828b9117960c4c2c7c2fd066d144e1728c688a0b141424896d3158914160a397292e72141424896d315a9141617e850185ca3dea258c05f026212c416043e78cda19341f344e997ba17c45ec44b180121b9c58684dd028e002491a8b072ca641ecb948aff086e10ac5848b010e522c0a18ec14705ca3eda098c1312d5e0c745dd4463862606b4498445b8222398218ec1312d5e301c18e805f02625abc22d44618016077468f445b9796125408a851322910c7602f81312d5e0c721bfd39f0fd50c763598c068263017c1bf82c1063a04c2227c10528190c760db831d078f00245f0431d89b20f1c7f4866d0936002418e92a117b10c760a0811509da051c1ef952f104218dc18e43c782da136494b88c503563fa400483c718f24a8463d834f88120d3a1e3d2a100123134004879118950dfe02f81b706fe002461a8caf195a0f0e31d81150d121f6438792c486ff00245ef92b717c104fe8f189ba80bf017c09f837f07862b440d48135092e1384a998bcb0626) (q (ReplayFast.packedGroup 6 0x1aac2db86e28bef1a141b8824d0eee20420c5c257069a3d4c07d85f703161606a6b86e283170d347cc8f530bee42147cf86171ba600dc12b8e230d0a1604515818b1f2917de6e9803704ae388c1a68f990d0a00ac2a581c5049a09642fb85811e721bdc7ca80950e8a0d0c6748f9f0c3e156ca3b86351f711a1680b8f9507820ddc53c434d9ba63d4c12b8e23005600dc3428371069a3e74115843f28ba079c3c44709889239ca357c7c50dc50d361b88e230c4a0e44a2e8f951e72079c04a80b70df61bdc3bd874528fe14341a646859ba63d4c12b8e23005600dc2a590171f2a16ac7ce928f0a6a1d6c37d85f70fb63e7c332c6150e1117de1268259016e025479c45ab9c4606c427a862528ba110c79c81e7012a02dc37b874519d23e7c82683f3040a08c42fb4257806e3d4c6e9825704c601149d48d6b1e72512c94c8e350b561a147cc8665074624e41b2841b0b6216cc31390692add106e2a581c5083617aa355ca27080e28a2332d08504623e7c78b86170b5a0f8c3b445ab9ba61a143578f98806f3d4c6e98ef5043a00dc1b886651c463b6c2d587771f2a1cdca4887d1294d19966e980371ea619941b88ef5043a00b43558f950f6652540e987d18a763e8422487d48f671cdc37987b2806f374c7a98ef5043a1f447cc88071c463b6c07d80371f3a0dec38c87770e6d00de76d8e231ea63bd410e81b1006e29e43bb841510231d5413a40378a7e087401681b10822102c20b83771096213450b80c1144e2a145448f950df61bf42e385d701ba160c2cc915d0e661d54b328a8d13fe2a2c739803704f62a3c267950c900f1f447cc8dd30d5f1abc51b47d19ba63d4c77a802d036213d43e88e231db620447ce88070e3120460d884f50fa23b6c7118dd31ea63bd410e802d0a7e201c0de81d31f2a45743eace73053e3dea3e8cdd31ea63bd410e86b301ce3e5471a80530fa23e7494787d5049a353a3e8c0530d663e547a98ef5043a18943e88443049a09741ef81bd1e721cbc04c8d4690130e4480b470b8c461c2a3c4c7f90f1238d2403c7370dfa200682a8e350ff303b475547f7844e3dea3f5c619105d1d1e9d7872f0e8a1d1c3f1c0e31c691f762d886268fb3374c7ca928f0fb11f6e31092da8fb300bc29a970327c2348a355c21d1a9e014c35547d59dea14dc6e980531ea608740168f95251e5c0c6a786f510ba1e9469190911f3d1f4677a8f530a7e18941e885e725b63e542db8f9f0a7a3ce442e8d2f292d1f26a6b8e348f1b08a47bd474d8aae15e43d2874c8ed333cc3b4878c8f675c0c355478b84ea1d4c3a787bf0e8a090c286850f0af11dde01586fd0eed1e2601590552baa5c0a3bbc6f319da02da381ce231f321db412681e71aba51747ce86270e064abc0498e348edb0f0401a875f0182143429a86f71f3a1d14731876ba8fe3ce23b3c7190ec71cdc37e90550bfd1d7e01a83c126a203023adc22b0f7e1bc469180712e063e7c02a8e3522463c5a2c0c3710a96071401a83491f320e8c1e080c10df61bdc3bd87450696143429c8fa128fe3ce42db945d04b217ac2c0859b11221964a2a45ab9c463d4c01a8ef51db608740de8d4f0e6e00142d5405781262d5c02b88a28e3700d434a871b0df61bdc3bd87450eb63e7429a837506951d6e30f8e631f3e1cae79c809519d11ca677a81bd04363dea392c095006a1c6c38186f71f3a1d143858ce91f3d1c6e34a80c08e2f03d4755470f845e3382385c55b046a1eca0c3ce2300563d4c77a8edb043a14f40c380c08e1308ac69d8f390b6e0de429a8d230f7a1f0439886f30e3257fc77a8e3504b241aa381c375078214d4a4c46b7849a0fa2359c54925a11abe1bd83771f3a5c1c7ca46ab9c6a03947554695878239ec7ca468981de3aaa342c0f31d5517fe0758e348bf309246b5885c8bef38d43e18f168b5f03d47cc459386565bec3b5451387e63f8a028c05101a51446a418f168a0b241c93d41b1836228f40d78eaa86fb0df453b44b7aa0e296225aca3507df0c34522437fa51e3e7218ecd3d1489029e2df80a6836306c491a8a3c861729cc4a7955114ed0bd6ad48948856b34ec79c41d183a228f20d8c1b1056a0c7424184dd2ca60fbc25b8b5d07ce119418585052b520bd454e4323896a221217aceab025a05d487e95a906fe1c9c3968aa50ec6200434f82f506461b22282c95b12b2254c4af89510e52104c4aa842b1f3111964a28a0b140e1194186869f05d65a6225bc3ef09ba594ca93864d266a3e7423284b712b256a454e44b7896256a452044b19d42256a232ca05140e15c44fe43ef89ba594c4a789fb07de29dc5e2955107ce29ca1f7d5270c9a29a453884b714e50dfe0ba871a864709b48fb86171f3203b407a8e351ba6014cb38431d836228f418e84dd2dc50c7618e82b513ea25241918a44867f2a742f88a92864704b492b8a40863b06c49228a3285e716dc2e0907f04950ad617982b513ea0c847c7830b861628d215ac2f303621a8451e849d1faa0c74ae894a30aca0ad218ecf0508c90bce0d89443147906c60d896b914790ad62d883ee84d723a454941b1856a06c451e8a3f04d617a41268d7b14820bcc25e84c70d52409cb60854b0a923e7477a8f950ae615c476042f3aae228ca15ac9f5146a28e44a48a43053b2d1c9c090fc84d719a4560425397f2) (ReplayFast.packedGroup 6 0x8bc78b80011f2a0f6435740018aae186429a83750001015e7a980911f3202e47ce8619016e015c0158037077a02fc711813d1e72025405e86fd0eaa1e3413a413d8a9600fc12c92af03d238d41178510817f3d4c30c83bd07b235ac7ca8205045e14d41ba8f170aae00062bc87bb0f7a1cfc3bc81f500020d2a05cc0b700ae02447cc802b1aba08d41268263209a388c1b883990eda3e5205bc6cd1dea3d4c05b8f9d043e02447cc8037077a02e205bcef50d9a3d4c01b802b00ae02dc78b8207077a02fc79c813d1c4600cc06086fb0dee1ccc3a28fb10a1a53da09ecf53016e3c5c10383d91f2a06f439787c30fc502fe02b802b1ea600dc1de82491c4600cc06086fb0e660fdca5f8e35016e3c5c1038934816f156c6c0405781223e640158f531f3e185c05b824d0d9a00fc2a581e9040a08bc78b80571e72079c2d6818680af152c01f81e9045e3c5c6ae8f9d0492388ca6b8e3507c6015a05bc0911f323d4c7cf8617005600dc1de80b7027a3e740a78f390b5a02fc1ec8d6b1f2a081411783750a6a1d3478b414f81223e7c05b813d0c4e3e647a9861704b228aa09ec02b006e0ef47318d5d1e72098c05fc5ad1c4651fc04a81d90e9502de0488f991ea600dc1de8ef5016e3e7410f80b9827a388c1ec86c51f2902de77a80911f323d4c7cf8617017238d405b83a91e2d02e60488f991ea63e7c30b802b006e0ef405c8f17040e02fc71183d904923e543a38f38817f00cc6b180c0817307bc015409180563d4c01b83bd079e0f547ca8e23006a0d3401f854b012209343718d5d03d23e741178f17017e3e7c9578e35012602e45ab40bf80560d342a5803f012209340f4822f1e2e081401b83d51c460f3c7ca8035077a02fc71a809329aa02e6af180b8817f0244126803707aa16047a94091869a00ac01b83d51c460f3c7ca80351ea60ef40488f9f029e3e740b78f39012a02fc37d83f70e1e3c5c5ab85fe82df00ac1a680911f3e053c7ce854b007e00dc1ea8e23079e3e5401a8f5304b203ac0f48e35045e415458b8f1681230d342a5802b007e00dc1ea8e23079e3e5401a8f53077a05bc79c85b71cc609647ce81e90c2a08141238091290905be04a816f017d0d3601b83d5079e3e547a98edb069a00dc1ea8edb1c460f3c7ca8035100107be1198f6c83b31bf405e418783b21f8a0a7c39d0e1504f6019913d0e3102de685802b9ea600dc1de8dd3016e04f412681ef1f3206c471186e30b6e053c7ce822b06f600ac8358e34805700ac04995ff2baa02e20a7cdd3006e3d4c05b813d049a07bc7cc81b10dc6053c78b818708363e7a0c3c0370362388c01583bd030d06c61de83d91ad63e54102837703623e7430c90031dce1df43e0857b1ef65a8c0a493bb1ce507be1268037077a0f3c1ea8f951c461b8c01785b703de3e7c31092af1c6a014c04980b90df61bdc3bd86ff20063e742ad80d304af0f7c30441ef806e0f5471183cf1f2a00bc1de86651f3a053c78b818799e61cf437c80b90122054a0a7c561046256440a9413d816e374c7a98037077a04f47cc81ef1c4600ac06086fb0dfa1efc3788755029e3e74115837b0c3215ec13d8d3100e9053e01b80b71ea6374c09e81ef1c4600ac1de80c10df60fdc37b874504ae107479c947f0a1e061c30f855b0b62053c118904d1fa6182220ec037016e3d4c6e9813d03de388c01583bd01821bdc3a2825704b2106e95780fa84af388c7cf872b04b2535c07d41ef9ba604f47cc8037077a0f641318d6b1f2a0ddc0d883a3144906c6017820504623c5c02a80710dda1bbc39f87790696142c0fa413d806e0ef41e783d51f2a388c01780c10df61bdc1fb877b0e8a400c7ce81b11e2e01541088cf31f3e04f479c947f0a1e07d20d8c62507aa388c1e78f95038a0ef42b082311162421c1b8841d0696044c286853928fe3e8479c85b70c8651520c3cf1704221cd209ec6230ab6144c71a8053027a3c5c10881ee827b156c2a2924904623f4c2d140b79ba63d4c01b83bd1dea00b410e80b71c463b6c0c38f9501820f3c2a486fb0dee1bf47cc873307ee1d143aa8719292a529c7ce850b0a1a14ec7d0813d1a323e7c732876b255e401471a94cf1e2d04f61e78f9906863d4c05b8edb1dea0874ac08d191f3e156c5d1862f027902de7a98ef5043a00b41de83d507b23e647ca853d06ee24fc1a5824d10ba1dfc37a97030f9100de01b80b70a9600fc2d581b1011607a20d8c0b704ae106c2d583711c463d4c0d88f9d1f32186412682591e7202543c6878a8b57095c711841b1f3206c47ce80b7006e405c34a8f9506ea29e220dc717006d06c605b80371cc63574a2f8f39049a098c7ca8e2303623e6438183710e361c920d8c0b7006e35741318e2328be3e5401a839d0b5502de7a980371af63bd40d88f9904ae388c76d803308363e541a1945f0a9239ec0208f9d09260dc41c585370c321c6410f94930e6e1ce47cf86fd0f4a16c482a80b7116a15e471a80911e2e154c0e392fd0a6219c4ac3441b9dea00cc1e080c1069b1bec399872884af1a2401b41b19dea3d4c01b80f11c463b6c01981b1073a1d9c7ce41b19dea00dc0788e2300663b6c7a98e7b1f2a1d8c394418b805a339c1f440379ba606c47a9803704ae388c1a68f990d0a062c7ce83a3045618641a18493219e0e9c1b285f70836)))) (q (q (ReplayFast.packedGroup 6 0x26413c874f0dfe034c1ef86c51fe50146102861f048e3e7a01bcf530042374c00080511f3a08ac1b98037019e52ac19e8f9f0c2a2df40d681b3156e260c0968489252500de1b98f531ba601447ce822b004200040048e3506ba3e7c30a87d904f215243a98733038e14cc01b83cf01f5071e7a98f39038e34ec6b58e2286bb3d4c029822b000200242b389291e7202641ae8f53000200242a58d6b1152190c1ef83bc86e73d4c6e980511f3a008400083730a0a3e7c29c8f9906f618542aa822b001209e46018be70ea61d3c1d187bf0f46348c28685f5080e0d445f945398ff20dca282c695066d0dce7a98dd300a23e741158001001238d41b98f9f0aaa18543ec82790ea61d3c3df87a30a0a3e641bd83e310da348a282cf5304560004004861504f21d4c3998549079e1414299c5b728ba179c35b8ef48a0b3d4c00080091e720264a4488390dc50dce7a98dd31c6a01447ce80210b62159c28286091f3218641bd8be701f60dcc1d145058ace16c47a980531f3a08ac00080090c12181c1ef8265049202fc221ce23049a0fce04983bd911e09c2132cf530002002479c809901a61bfc3a782710dc6099442e435d90ba3bd481483e880a33d4c6e987f700423d4c6e980511f3e0d747cc8617077a0ad67a9833d01ca388c7fa82b4877b3d4c7cf8f990c2e14fc2b08e3507c6091c5bd8fd10b450d761ae83f31c690d760288f9f0a7e15847a980010012091c2d186fb0de61d54138824d0c860f546b585e70b6e071a123cf53000200241188ef51ef60cdc0e3824920ae388c76d8f6f04e20a4c68141c79ea600040048f3910ba5322028c5611ea600040048d7b0b62071c11883371026182434a831507be38d428282031e72217404c827110e201420e3c53f06ba071a010c0210c223c5c6e9800100123d4c10882470a723e7a123cf171ba600847a982471f3a155c108861100aa0004004882f1c6a18bc0fa424784220004004861f0c4a3e7c3258f9881cf034c04ac3df088500860108f171ba600040048f5304220ef41238f9f0ab233cc32587431f321e943558f9d0c2a025407385330a924a3c69146ab9ea6084402a8001001214fc0fa80e781ce190a123cf1700420ef46e98f53048e3e742ab862f04220154000800903eb41140fa462f849a4abc42e862f0dc5091e7a9821100aa0004004853f048e41347cc8371036222e42fcd5f100e2388c0168d6b1de90ef66e98f53042200040048e350bf23e7429f83bd1f3e33cc32587410e7e3e64379874f0df609c42d1824d06520f54321c1e70c863b6a2fccf531ba60844000800916ae1d0439f86f30e9e09c42fc83f7849a374c7118edb2bfe403494743bd8b6238d47a98dd30a7e5134826855b005e18247e9836307f651dc32688ea805f0dc4108800100120e4437d8f950dda1bbc379802f0e7e1de43aa94cf04e2142c126834b077a4212010c021040a374c78b800100123d4c7e386ab1f32192c7cf81b11ea6081402a8001001209c43a9874f07ee1d140fa850f067a3fd479c94f701ca388a0d8cf53049a4abc96d885d03621b8a355c02107e703b419e42478b620fcc96a4057877a0f3c02b40219c6a081478b8dd3000200247a98fc7048e3e643258f9f0b621fac7ce855b0c1200842cf8fd306c6179c1fd824d0b8209c44958f38804300040048dd31e2e08147a9864b1f3e1fac7ce855b0b6208dcb2a80210a26098c0d886aa8c97185c29c42479c6a3c5c7a98dd31f8e08140008009048e192c37b8f9f19e61d0439f86f30e9e09c412686fb2b8a0ca41ea87c50a251bee1b883912e0600bc7ca46f78b62156c2cf84270c11192e78b8f53084a091c6e98205000200242c382372caa0cf437b8f9f19e61cfc3a78271049a192c07985128c9716dc32546f7840a16c4010851304cb0f5435542479e2e3d4c6e982051f3a08ec3178e230a260994a2e83cf251d00862db8259048e0084325c64b1cd5144e00080091e721b8c28946958b62159c303831525f90d361a686948deb0964a6b452b8b6242020e3cd3900361584843853f0b46127c0e385b1299644b429546c589e2188430f856710fe0cdcaa586d32a72080c11786c50016005400b80fb03b6418a362c22f275203ea32cc54b27521964298464b8bfe192c38046858d0a213a357cca500122a72355cc7d2751196632c90488d2b3e5c6e783791f211a261288e1e8d0b002447d4347827652d21a2c345068e2382332c0091925190e12c8b588c83096429f859916b118be11e8d6a8c47083c1098f768bff18fc82445f78a8e4dd22d5c5dd1559160632592a28ac708c42b145798ea61ccca4b45638a8a14f66af835d8ac23424033835c8a7709341234539a07633ca289c7c3208506ae0d58a3e80b7016c87c4511807e556220ec65b0dc1106e5ed83a9801228f21aec06520f90d361a68f9306f637321a6c37506ee374213ac45703460b844e64273aa461b620f7c16102b212020ecc6412131061e2ad85630d2505be1268244829f1514817413d89e65bd2060d28d034902fe75987b8817b02f400180c0817311bc238856d26b902de1c8907a812b09cc679409186e20d7202bc8af1f2900de2aa8dd3077a0f541ec8f991f2a4a3c30985350f6a400a015c62f2b1d000601b83bd1ea600ac0488f99016e00fc2a580b91f3a015c12681e9040a) (q (ReplayFast.packedGroup 6 0x45c331811314d627ec534894f14e229b40fac12d0599044e06f821081a3025437380d120f6506424884d9080610ac220843d036a044c52b8aa115060fcc6be95248227045c27a811300ae09dc123850a81a311a40684095812a29020eac91f0a1209ac3574095ad5e0754373811720f61364215843d08820254535824514e229b4a848a68812b46d404a41d58dce07548d0846883ab1b9c06882ff2e72075418589fa83ab07544af95a91415075626e965303aa45c495d846483ab07d48f3847108e65a0c0ea40d181a229d22acc11505ca5c2a2aac2fb154514f683d96190cb6049ca758e291c3249cc7134539a876197a299d5e9149507564a2895f0eca09f40ea894c812b02540734513952a002464c450f994e002454f437d96160024504424586fa29c2108c009048a084204ac6990012143c04a89448a1f0c3cb42805681a303444ae42478312091a286c009053a28e2285c00913fe23a45004505801228c2274caff001227f2254cc2905ca3232221c9d1139e27141a789c6883335dc7db43f7940a55444ac43f394ae0b944af43e3aaa228221e8caa50622281a1dec4e917c50dce1b98c5686f70c4456443739a4a2bb21aec48b2eb50bd6a75823f046e0e442b08ffe85a700241368a20856b0c9c15a96ff03610ad600482f5036109ee15582d284f317c44aa4247801227d41238a3084ef00245288959048e2812132c5f114bd074e0048a4503a60874950800911d228ea12bc3490d15091e18785c309521872122c66307e21fec3d39155146d089600483ee843b002451c41f5801206bc0fa82eb2d0642a45054211801245dc55041f5801225644af826d1059074e0048a3e838f002485484648297052c5b341138cc6010c524894f022629aa0d8c00913e9044e31d8db309a64e92073c009148902560048699012a5a12068c2eb00122a9c504812d2a5102fe3ef8aae8177002452040998012290a04ac30f13e901d60048a3280af00244a440518012283201bc009146d00be016822506f635441f44001805e3d4c0108dd30002002401b8f9d04562cfa01bc02f0a7e00dc6bd853c806f374c7a98f17042200840008009167e00be02880371f323d4c7ce8619004200040048dd306f631fc1d18c9d005e015c64a840706a2322a02bcf991ea63e7430c800100120dec63f80dd10c62c1c41b8eaa80a300bc102805104623dec7fa8ef51ea6374c000800910ba40a401681bd03a62e4c7ca829f0e123e82028c53f006e3e6401782051ea600846e9800100123c5c02a864b1f3e06c45c7805700a23ce202bc0550002002413881f50ea61d3c285850f0e661d14a4b94f71dea098c71140378ff200be7a980211ba60004004802f1f3a00dc7cc861906f6327463f80fb07460f6449c8c8b06c6550a01bc02f1f3a3d4c6e98e3500a608140108001001200dc7cf86150fb2155464e82790a920f3c3a9874f0e661bfc3d185331e7216b404c85f323f6034201bc0371ea6374c71a8053040a00040048057230e492412480bf07be110a02bc5670b62014c102825704c900de0178f9d1ea6374c71a8053040a00040048f171f8e20bc3f585570c2a3e640fa8f9f049a015c96d402f9c6a08147a980211ba60004004802f1f3e00dc11880751f32185c5ee407580ea16dc29f809507aa09742f340959dea00b47a98053000200247118edb012609c41f987530ea20f7c37886f90df6340405d40379ea638d47cf8dd300a600040048f1729aa192c2ac87411f3207d43798705049a1bec3e28f390a2602641ea80e6805f374c71a8053040a00840178f17046200dc03a824901f501d677a8f530002002479c885d296609c42868578806f3d4c0008009006e492412483df1c463b6c1f940379dea3d4c00080092d7a21741e882711f2a5c343a9402f8b623d4c6e98e3500a608140178345006e014412240378ab616c47a9800100123ce42898037049a217473281c50cb100de0fa850f296500be7a9855b0b6214fc6e98053040a00bc2cf803703920144732908509c60f541e785811a2e044a028c0010012093412e825903ea09c47118ef50a1630ac3a940379ea60814289826507aa0252010c0211ba600040048f53006e18440288075043a08ac77a8f9d1ad6158430f86251c463e7c7cc81c71c6a1bd479c86e30b5a3434a3f41c79ad6152c308800900a6024c1f180d30e0e1bfc3ce874f04ee1b8c05a8641083205261b885a480eb014401b802100ea38d419e94ab1eda03b4313407580a200dc3088f531ba6000400480751f3e071c13c87530e9e1ccc37886ff02923e743ec9227048e3bd401683e92e060ef41fb424784b240320a4c0530a7e18947cc83e30bf2034c1b8837701263e5471183d925a101d6029861100020024310861f1f323e741bd835d0bf1014603a8f9f00a2081401b8611056901d60288205006e18447a98dd300020024310861f1f323e741bd8f7b047e0cf437a80e51c461b8c13d87530f7e1dec378857b1bd601d4b518f9502921c22028c205006e18447a980211ba600040048e3500a23e741238f9f0c4e1f641e782790ea61ccc37883731dea00b438c97031c460ef61b886b286e70f3c21f9016848f38d47a980511f3a08143088001001218847cc837b048e3ce41248e232bfe0d76379875504f1091e71a8f5300a6081430880010012) (ReplayFast.packedGroup 6 0x297c88580dd1fa6075a1b5d67713250d0603b851b14ce59dc4e0433f82e61a6c2449185244a0c2c7498cc6863f0444185d3732c2107de57691fb14b102fe05f8077061607dc18b8bcd090e1a6c267875d04ca58dc3f487f121b6442caa392b309ee2bc457985ef0f3e2bba18bcaf923f6298a0fbc2f903ee121cae68a6683ef2a945d8967703ee27b2185c077017e0dcc62b929f18a50aae0dd8eac817f02fc695871f13690aa609a81a922f109de243875d1922121c34d814b05b509ce17691a4817f59dc5194077817e09dc03b40bf817e146c139428389122522139c077001209cc521805700121224b0887ab200243f44fa427380ee0c9c18280770012290c05f807704e64b2c15682831b820b42141c141173e19a427882cd25960aa418c92cb0506507c3348009064e10940d5855d1ce2361c2e68a3884e701d403b40bf80ee00241398a4080ef0aac03b851b017d0bd60e493770fcd02fe05f82aa85b7133c5cd42d18cea15fc8d494f2859b125468242aba13a0aaa15bc06d14d10ad632a8c6e855709cc5ef40bfa13a02fa142c425224109de04a83a884e709dc04a8273075109de04a867b00ee2f6c139c2732c760262139c67b00ee58ec5f0426ba22e2542132c4cf2c6e103c9d142479d4a3a64677821184523ad20fbcbcd02e61a6c8c284d72c6e1fc488584f711ce270a0ebc4f714b501de05f82f909e206cc429849700ee562c59e877110a1052e26f9742817f02fc4a480bf148602fc04a814b152e071eb1b84cf0f2e4fe20a5c69b01a2037e267811681a3025451e40bf85f202fc5cb8b952c620be45c840bf81a202fc4d140d1817e02544ce9631134102fe05f80d101be052c0e38dc105f20cec1848f2b2722100c058810101fa535c29481c5056e0aa42a58d5d05b5052e05f80df1b82034419981ad029621d421d81d70ba22c7a0ebc17310ea122426888c9122e42c459387ad03ae227c929414b817e037c06883331b82052c2e888b70875052e0b8848917a22fdc168891717fd037e0a580df038f0cec18b8ad68297037c068926b0675037e17c833302962f4426f84f10cea037c36b84c71cb9052e17c85e881bf137c0a540bfacee107c05f809501be071c18a81d3812a2f2a0e3cdc10ba222b421d40bf883e02fc26b80df038e02c49cb87230fe64f2a0e3c3af038e37bc0e9889b04a2372474a41d385f2074c9f282ad1d225714b1941c78d360be419993ff0fe21c8489c8111022a17942d886a90db1052e1ac865d0896114c1559574827f3f5c464411791ea589a08ac4df2c79037e04a8bf081a3025460340bf980a0256b57809501be04fa04ac13f09ba46d409f84dd017e02540688009022e594c83d9419085606bc0e38419182e052c26a8c53001226d424781152efe2bb20e3c063001245f4ae883090bde06dc0e384d50136547c27487f51605071e00489c5191a2c0424784a92b35052e0048c4a827f0c0c068c095213a02fc1b5811709b2034491a80bf0cf6506483d840309b2045c09f8491042205c4004805f036a594c21580f5038e169c0a5824703ee57f444b8d89126e2da20fbc67b0b4e272c63f8b6d2cc607da123c50f139e320c2898b71091e04b41768284829727140a58c78842348d405f8009022e136409f86e7236a2c1c26c941920f619ec4b4965301ea13a40e38571155e169c0fbc2ed2f1107d61268304817f5abc0fa80bf01bf39f404a40bf946a025491a81f509ba594c99a91b5017e045c06f811303ed037eb58917d061227d451f8a4109ba594c8da80df06561dbc83d84912876197c20186370d3a14ca0fbcbcd14b6336c53141f5817e0c0a0eac9f518a2252205fd419022e0d0405f40d1aca603420d8c26d035502fe0fb81b5037206c40ea8189017e28d415a829d12b507565518a752b5225720e9cf6504e506c6a0c81af037206c44fd40d18922196c29c4095a83206e406884f50256025432a81d30936045c26c892723dd074e04a907b29d60e4434640d1812a03440e983e714cd074e04a80d1252a10ac24d8d292d9613748f39653022e074c535894f13f629a41228a6d260e1e6439692d283a7025406892950856126c69496cb09ba479c0e983e702260c340ea90d28227044c4a641d593f25bec1328bcc83a7025406890c1252a03cc694975905fe0c7c25b973909ba13b47128f5504a23f6479d40d1948a28d40ea81d3012a07d40da80d083eb06d49ea891f093613b49268cab02725aacb6241d3923e045c0e9809883ab07544a681d50dce045c532850d13f1075604a96b30605044e16e8a4681a30c34af640bf822e28e204ad6af012a0dac27a8095008602fc17f973905f6045c08980b520f6506407981170a7902feb5780bf09ea02540218009022e41eca0c84d9027e10f422080f5112e071c5b940bfad5e13d404a804301a25ae4004811720f6506426c813f087a11040d780f5112e071c05f897e838f3ef417a411380122f5a068c663012a002408b8c8f20f6506421e8441085606bc0da8c83194e110c28981f506f9025608b809501a22a9408984dd236a256c529907b2832110421581af067e281c0e396af14e5071e16e830f0b25044e54596af1546134c5298aa514e607544ad85c3283206bc50340d1ad5e025437380d109ba46d4b29907b246a10ac0898a7707e6071c4af4113a46a))) (q (ReplayFast.packedGroup 6 0x15c18341f780ae0c020f2c0570605075e1ec86b283ab1a8c15341d3812a549a0dfc0571af506c648d8128803b0a4400e419fa1723bca0c2c05703c9050e18a8142830312540cf4151893651c208bce071bfd02ce26c8fda8133191c0594097882a17844ee408580ae474203bc33900af025402b807705f6106a02bc0772342021403a809700ee015c0428009246e370404c8949148256a44fa405780ee46840428009022e054402b87ab0f6e436c3ba83f103020caa02bc487010a002427d84a700ae5a14522405780ae02120a8c151017602120c0c2eb12bd054603b80852d66025c00486ad2f2621048a24117844a021204bc097010a0024519807705f6054417f8085022e0024b5981d5017505460a8867500ee0bec17f808502820c648d1827b017640dc08b800903021dcc88581ab1b6228da0c0c009170a0cc20a8c07705f60bfc04281170012054452096b300e9054600483ef065a592c5224117801206c41698a2a810b01dc04282fb1469026603b82fb0c9e19a416895f6810b021404bd1a100ed0216042807705f60bfc5c789950e2a1eb485888c900ee0bec2ea8bd6810b01dc17d81ab013205cc268807705f602144ca87150f5a42c40c0811109c2196c70483490f5e2f7c20b912f0f06025c98a409982e6134403b82fb132a1c543d690b10302044481b8bd4810b01dc17d84d102e6265438a87ad216247540c04077810a025460380770132021460a4099822e02640428d42827f06cc41f8121864a5c6204cc085024231541548098824302145f082530131045e0048085148502660428099022e02145e84117810a5acc0908be1010a045c33189a32a5a2b5a08bc08505f22e5c08b89a314861c5409f8bf6822f0c4ca0f84df022e10941a04121810a304205fc48f05da0542042c085012a01dc60480bf0241045e09382ef06b655d41568452817f02fc15480770366487c192833a817f045c05f808500ee02541d58095180a4a2c3ff899d216a2b4208bc0851182074a05fc0bf010a034205fc117017e06fc0904117822e052e26b8184824302140a54117812a021412683051a562b42042c11700ee039c03b808517c6045e26781f700120c349ad8121022e4a7c50341178242045c267826503ed045ea308116824304840fb8009099e075a090c11703ee04d40d388932d7e43cc09084a325c204d400490e700f21f2a0fbc085099e07dc19f935b13f50cfe04281f700ee0cfc08b808503ee211c42296c883ef0214037836b03ee2c241bd929e83ef045c1b5808528c207da1b5c71f022f045c1b5807701cd0dae03b8117010a2f8a19fca73096a4a7a08bc4cf022e0c3418bc1152115045e04284cf09562652042c08505f201dc18b81ad022d06fe17c96b3037d045e04282f900ee045c18bcb99099e4d6c55f4117817e021418b82f90d36133c08b8b94862f395417c81bf8caa125497f868d0ee206fa042c24d060a02140d98316866707f44284317862e01dc19d8d4d06490c5e90f8084859709343e282c1939233d46a442b98ace189a0d4c1a91a990216267869b010a12244d4408580ee26941268085060904563f48c590fe1021626780851a560dac34d806f02e60454244918505b60c2c578863708b658c418b411580de259a042c085099e4d6c15c89f4810b02fc0d682c1010a133c08a42c1810a0ae6b59806f2c622b52042c0852d661a6c06f8a40810b021426783e50e29021687784c5062643b4a0f8425068202144cb969713320cfc21c965a822b4d6c4fa40bf812a02fc603811500ee025405f8c0882ff2c140048a02822b045405f809502fd071e57a93d1137505fe51e84d727961fa48c98ad08297025420d4115817e034404a80bf1a560b0205fc0bf022a0f1c5214115817e01dc08a817f0296336466b8125038d052e0a580bf1a85071e0d996e72c520eec8db417f8a3604520a5c2a9022b02fc60680bf00ee305405f8115029605fc2aa83e312b905fe8fd8ad6822b01dc0a580bf05f22e5c279817f154e33644f784d102e61f1c3d687af035a42c43d38783119206046658111075e045465f8711082e15c45c48c7724ce3ac475a814106260b2c238838c82ff290c34f807713461c543d590db17a23044959946702fd052e05f96b317a102fe0a581ab06e6052c0e380bf0572094c34c84cf26b6045c59742b986660ae21b9c0bf038e052cb598699099e12ac267811713cd0d060d683b686670ccc65582ad1a810ae687482b919550cfe18980c91d95052e05f96b3038e133c0a5800903af48fc520414b817e075c13b814a84a706a490f414b83ae071c34c80bf099e01dc9ad833f1612121c94f90bd0eba052c129433f8d322f7c94f90bd06125d0c0d390ec83af071c0eb8699099e045c4d041d78a9e071e0e380bf00ee2a840eb833f28c227aa19fc077038e2a840eb800919520be419f8bae83af01dc0e3963119a9071e03b80e7038e5acc05f41c7817e01dc0e381d7060a09de0d9921e83af071c17c82771959071e34d84cf038e045c4f640bf817e01dc073854f03ae133c9ad800913f2210442196c91299075e0eb84cf04cb4d6c00489f883af0c3434d800914c65a1438f894c817f02fc1a081d70a36133cb1b87f1221609941b5d35b13f109968fd871512cd075e5e6851b099e0dac4a684892c6e1d7413287f114ba) (q (ReplayFast.packedGroup 6 0xc1e244865318861d7461c4297a3f61a6c2689461060e08264f58e7113b90486011834104120a5c19683590242259a1acc3410ca62b6a196c49506824e348a4863724e21fc48858715065a0cce0d9883e865b25b41bd896a852f13d402b86552d66096e97f80211ef61a3459e8ce5066e3c5c107889a841308241a08ad304b60a5c329818f06820cb4242875d15990cb61a0838c852f0d0456f8ae50eba12142448adb15ba15344b2425bad6608261a08ac6831f0d044b68e7112e105169e38bb2827f04349de4131862a3baa011c023026205140d9813f1d56176412941658366479209fc487276a1ebc3c187a70f5a42c424b80f923f619ec2688165027e063c5e68c5b0ae2105c882811124cd063e0d993cf052e2e243868c4682cb06cc24393b50f5e1e0c3d387ab200219ec26f9157024a063c90f8e9b0c6e42540b28bcd00d61a0462d8417229504fe88b95af009d04c609f8653026205148fd8bc1065a2f420a2c131075d04fe4d18131ac76008e1a0813f0262008c0a280632ae22f3a0a2c4f500ae3aac01080ef058a388c2ec83591741008e334909d1b82018c987957100461a0c9de94e3283a55641044023901617ec3348dd709e2137c19980190046238c0a2909506de096a199c80b092a0434a07867c852f13c409c8e830cea4f3c6824131827e04c46088e790d3613445f4848511ea4ed2098d09d1dd6018cab88669052e538c85f93bd0682137c278936906124bcc6eb813105a306cc42a8ba902c504c631b86831bae137c1a081eb10ea06cc42a804f202204c48d3903102f6029475d41eb868213449388af70fe2442c27b8aef0eae2cf40f58332852f4274775830900c655c414b91c71346471c73c862b0222398431b8900852f4274031957106820ea41db413f852e04fc168849707de336449e804f197a121407cd22501f20c2a1f7c297027e0b4447e8683068247ec5998873009e10e40d98b15090a2be48bd8131023a03f49808b25081621a2168c297027e0b4466c967713d90b4614b813f057b0d048fd8b332cee25ca09fc341027e0b4420c83f113de471c3298309057a311a168c341027e47ec1a082d1076e5acc57d42d186820b441d4c3f312cd0b4624a834109a24e348a4863724e21fc488587150b1625aa14bc29705a2336466a8e79088632f2168c29723f60ea214bc341052e107c22584df2d8e375c22d8941009e0fbc168445b89be5b1c6eb8e7907de39e423281111cc218dc22d922488cb0c2c22dc48518b90fbe0d983ef22f60c245d4444b96622cdc43c804f1632110e242841710d1107e14b8c1507e339e41f989d5090a0fc220cc341166e0fcc4bb4297a3f60a5a1f7c1b3092a19b409c93cf1a8245ec08482b32e4e242a14bcdd7092a137c1a083ef2d8e1a0c20c887515f6013c3368139279e0a5c55d44198682107c0d98418883f153456344198d06137cb638dd7092a0d0420c8bcd111219b409c8297156d10661a084d1092a106424284f7082e1eb43d790cb0f0643d431b8ecd06922b1c33692312639106634184df2d8e375c24a8aef0cda04e49e78ab1052f07ac66f82971cbe2ee21f7c34115ae0d0426883ef072a39e41f9896b0dbe13da1f9c48907e30c2c749922487df0d0432a96d9222e04441858485091225aa08cc1190e290f9e27d87ab23262be21f1c3e315890f964c687e5131d0f8e8fd8bc285a347ec63b419199761f9465f418f836605c4b7382d102220c242758191031d0ef6aca851102c50eee4df918b18450ede1a089750ca62ba20b2c16518e50ebe1a08ad687530d0456a418d831a26ca1cac3410b210e362a68aca86fb0d044b140d39266034a1bdc41128350dce09a931886b7105420788f9009e321a1a0c341010a04d40d390e70352002446c88d71fed0d0604281a9026a00241a08497023a0d6c18c867529722d043e9435b892e1fbc45094f8868302140d3917a867f072c0e2827a82cf50cc74e415780f2125c7fb81670a4a14bc1b7867902ad002e0058017036106a60d4808484d319ac92041818c6e426209dc141062613cc24a866d260603fe16682d68137595c8c14099885a026423e813b01fd026606e90e71c8102160428099013600243298bb4813700244ca8099813202144608653176502664608992810b0214134833f246e0cfc04c85d706b502660c0833f001202141ad809b114213843f780570cb617842ee87150f621f3c4758647028213cc0048fb92b1a02648f7846f068232a46568c8511ca186c2f794ed06050d06268800917be0d0486e81f90ad506060428269067e0d6c2eb84f3028219b4a3a82b503020dae2a18394867f021419f9677078d0c7e242831e86b70cfc0048085171e015c26887150f5a42c4508835981621f140f34341967e2f543888bde8303193c837866d29e61384a3a86dd056a06041ac8587242618f219fc08501350aa635082a8867320ec0f34331884a463a196c2c518290caeb518f7a860f23d438a43058d361472181c611077909d61028274860302547ce42ff80ae513a17dc0951ef50be61a294088227002408942ef934e10620b6c05702d904ae02b812a816f02dc80b42d3893e3a02168c05706690b1602b954a857f015ca4d42bd80ae0cda156d1a11aa5076633381d88553015c83442a780ae0b1213dc057057d099602b82bc84a7) (ReplayFast.packedGroup 6 0x299400d802304fd04fe0118a328037006c0908095180e0fbc00dc12100ae3bc400d40d181a2048200dc01b0242015c0318095027e19a477593d906120744530818124e21fa480081c683a3008c14b413f8242015c04a8bcb00460eba04dc8511a1e225a00dc12100ae018c0d9801b25e6128c74794e3030e215404d9031266225e204dc4a304c236ea00dc85310b606cc090805701365b9c043959f027e097c06193850036002a04dc85b0242015c04a85a7167a026c18f8f4b1f02084c11583f28137048402b80231482026c22a413f90b606cc02b8063010e3aec31c86d525fa3fec85f823c82434744141833d0372301c1418121067a06e40e881b3027e2b44726831486774b4c2358726862b0eac4ce93d10e4e432c2358b47198904fe090813f0cd217dc8334283804607460e8814514860cdc18a8309067a06cc14b4121827e0cf409082832d6650f2141c023067a06e451e81450242427409f4121827e0cf40d98825050606e40908a3d028b05146714283892a032cac0866900c6076434990bf1745052e141961082430484021413f867610d409f96af0046333c594814b19a104fe22d8435067604fc4c283370612008c1ac845d060a0dba22ed557165510d6520843508b706e4a72813e886b10d419d813f1536280c54c89850fbe255a21ac33b027e0cdc184898514860f0e94f895f2c3a282a19dd54b027e0f0c5e5813f0786008c19d43c38372539219dca41147a58ec5214297929a58744fc413f866e0c2419e81b9036604fc19d829714a60ede4fb8a4f0f36295a19dc13f067a06e47788455183904fe19e81b9027e0edc14b833a876f04fc19e81b91de20f0c634413f827e0a5c19b8309067a06e40d983b7154e282454c8c9b12b90ede19b8309067a06e40d9863b08b60edc54d955108690ede94f83b688b7282c9c18a02827f0cf40dc81b31de20f0c4dd813f14c111560118a468787008c183409b94ca2f3452d84cf013504fe1e1813f16551146b02914f0511112e27095b68887491460944358086255a20fc4970dc2508caac97048833491452242ffa29e0bfa139c48f04e5102e172916a87e73c4c6878dca87e308a46ec431f863e31a21f7c023148505f60be824a87db0a24b0286310d1d01fe03f898887d7257c2449224877f54ec63043bd876e2a920b2ca67148228c4b1387af129a1e9c0b243bb892a4c0a1dbd3c714ad0ebe1838a4687531a34116851104450e5632a909b0d1a19ac21a438f92920bb4520438dae2e2ad21b7c02318110cd6095833486b3279418289e286ab128c1de868d0d1e588c31c433b952e2a8c5038cf715490cb6171916a860b135c182431f85c6307209ed2130aca04f2185c5cb09710c1e5308a63278e2992168c9472aa227c215ec6630ae61a1cacb87e1055f442ca1485e113fd0a5e011804284ff27e4267935b14cd09a65308a63090e4f6c13493c514c909a652b89f72b32292a12bc49509c21934a3a913b0c6a181412b425b85fa1ab4bc9849509c21934a3a913b0c6a095e360940d11c6012c7dc84c10bc24d1408282688417290c51893c7148107ae26284bf04c60f720cfc3fb07fa0da4847418f80964d120c6c18f031a082c13f419189ea010a0c7c18d1b5e081c6db418d9b8a082c76c41658cc636ca0a2c4cf148504febb48c0681ff19b407f4119891204b491e93f880df0abc1f58450804701bc1d7806f17a201bc01181451de213440c687e51996121c08c813f02ca153485881910f5a43820c6c1451de201bc09f91fb19b1051608c80572e410466037813f02320514778890909a2096c3d64145a3f612b208cc06f17a2046403782c509a21f9460a411980de04fc639813f00de0b1415e8cd880df58ec0378341027e2b52037c119031e04fc011806f028a2f3c037c06f090e0c2c08881b322f501be037869b02e23bc466491851762216c0d98cbd063e45ea08cc18d031e04fc0a28171184204644de418d80de063c09f8ef1033e4f1c0c6419f8b9e27b20c7c023031e015c0928497036658a40cf833b202e0c24728863704ad063e02b81710046134427a84e50d36063c75580211af203d40778f991c4607ac4dc83bf2e8107ae26887150f564ce41df8bc8831f0b14037813f2cee58c44f6413f8682063c56b818f0242427403192f30bde19a401181eb1b824c3c14b813f21be0fb448e429782424274031818f1dd60c24ab884d12c9e4cfc393825ba1620eea0f5c18f02424274775830900c655c401181eb29c63a3c85f82d083d7471c268964f13d2276c1c7933e831f0484011909d00c655c4334834104b6063c9de94e31d1e18dc85f81eb1b82218409f41eb83d6048c76f418f84b61a6c84e806325e617bcab886690682063c987829712ce05cc1a084d10ca61c549f58ae108ba1eaa14bc34109fe25b20c7c3950682063c73884fe84b742747758309092a4dec12bd271244a0d543f442478d6218dc088825708a108261a093b6824308248fd8121182908261d781218242008c10482970c22096c44481b3048e2cf212dd1fb09ea3afc02b865504b50a5e0118121041247ec6328e71179908268fd869b02e6125426884e504124e348a4863724e21b3c91287f108aa121488587a119660efc27e4209a3f60a5c183820906b239c42a681b3065a32e21acc54d036632cc196c31f21d1))))) (q (q (q (ReplayFast.packedGroup 6 0x4402b8031035a21fc03b81208063001c0098023000e004c5218011012e5acc0184097812e001c0098023141205d45518011013625ec5538663062206a413b895c8137025c00380130046299204bc0070026008c018897b012e059404d8ceb253d026e003801312f6008c5224097806209dc00840318036001c00980230022015c19b8309052d006e4c2801180365abc5dd801100365abc0038013180d0046008800710fe006c00980250301004600d80112d5e001c018813f012e0eec1da809b14c1025e09f803100365abc0a181d12d5e2a5c04b8a030622102a0a1ca9b165a5da4668413f80365abc4bd8bca806300c4b57801b133900c6008803100365abc021891914c1006e0038013004628c400380130046290c00d800700220eec09f8011000e006c2cc80131ab6008c13f81ad067a0984a9c413f8022001c00d85992e6e4bfc086cdc10219006e00380130046006c0a1816b1182001c009813e82d74f1c0b24143800e004c01196af12f60c1a00dc0070026008c00881b3010e18e4982885b2caa1c74018801b02862a8c5408a8d10ae121c33184cd08224fc41b98a088287004448c8007002600440d980870c724c1438e885b004600c44218143002206cc043965506e627e20a1c01b0d32133c18881428063001c00881b3010e18e4b2a871d2dce13c46e0885300c60cf436a803108c21d6433e8447088a04740b584af28d60fd20a1ca6314b6297424393db2a6d026eb8b8af48023050cb57817312f600440218a4e8023001c0b996af028625ec46083ab0136004c0088b8113020e3450c4011828605cc4bd8043000e00440b9938d12f6026c0a196af12ae280c54d8a7d05c204b4246806d1f910606b578a3c82e7050c0abd6af1795050e0038013004634ac00380131486001c0088a330cda06040a1809b02ae20c4419849503b25cb498b4157899e4d6c1f54143800e00444058143167a34fc30f83a88137001c00881b306aa20fc04d8b3c802305cc0ab801103a3001c009802482e7055cb5781431795055e00880070026008a008d6af0021026609c8ec9059d00460088a3c812f2a5c247848b12ae216c53e40118132118c00380130022025c52183bd02ca03440ab416592b60f44b0e8a0682af0efc1db4099800e004c008809702ca290a008c143167a00440b98f7a812f001c00981b310b6074404c8139092e45ec0b5811d078a0c242ec809681a333ac522409983a2216c0d98007092e02649d380d10649026624b885b0366001c0098843041213cc04c813525c2425c0ab4209967a004413441d1ae4225ec59e817384c2026a068c099026a1fbc97090e702ad025e00d869f14824a9c3ff910b012e2954525837b1499025e34f8097077e287204bc48705c60cb450d85771501006e5538a57154a2a0c54784cf23061e5c1bd4011948e0b8c53140078036001c0e88096800f006c008800701a23012090c93b2dbd0346003801b0022048406882fd181205cc8e88ad082e755444ce4121863e025e00d8121248a025c00380428243034404b80070086006c008800729b60a0c60e4097800e006c51e80118372530a003c00700360bf4008866f23c62b5400d80070022025c8fd91e30885025e04b801b23c6004204bc007148100460038097003600441a084d1024246840b981d107ce4d6c244897283a3196c19f84e105fa51d424a85dd06865a1a0b9c2a918ea0aa432d833f05fa1ab481a85dd09cd04861a082fd2c560cdc12b83091362471c5734011857a006c008977113f10046008801b0bc24d6c2668a5c8023025c00d801102420c7cbb88a0a8243295ca6d89f68023006c00880d1063e257c2c7830926c640043d595350bc22a3a008c09700360344008830912964d8c80087ab2a6a178452640119246295a003c12109a2001c0e890dc800f006c17e809704124914337812101a20f8c32d833f000e13843e387ab0ec2074412d8b3110f625dc0b98011157a560c0ed83851a3a463c13e80c304ce090417b869705e5096e0e881210036082492280d104b5074600d82fd26cd004626888db0e220042090c335062a006c17e82090cde121c0908a0525520abc3ff4121866a0c54090801b090e326c0e88958866b0c5400d82fd041219bc6754315803610641044121803646840904209862a0cd45e9820909a2437219ac31501a2006c17e91d114ce27e41888c9b12990c5618a831f8552006a18ac09717650af604b8a46824328c404bc0d10242025c329837c812f025c8fd8120812f0484068801b29860d0427a82fd0506194c4f58021012e16ba141c2fd0c6a138414884f1248a1a842f088cf08a239bc47181cd23863ee42d594870c0616ea12fc4d111ee27acaf0898684b7471c4d241a9825a352c7e141218522006c068825b1482006c17e8a330cde06a406883f7090e06a4331801b05fa28cc33780d10242097c17291532aa227f212fc94509625792090c4870352006c17e8a330cde1b0c068825f05ca231c1418831057a27c45a9812113fd0a0e1888c9a84bf121c17e866f128a07468c987ab285217844a941a981a2006c17e8a33248a257c2808aa48243133467140d1ac56006e0d4801b024204ac06881a983a223040d441d18036008c0a241c796c20cd20d4c1d1038e06a451941c7838e074600d8121012a04ac53041c78046) (ReplayFast.packedGroup 6 0x60e212860082db10949094163884a45ba0afc42522d104be21287e6824310942e44117884a3ee2083c4250a61002e00581b3000e02640b6833c80170a4424b800b0366021cb2a95150241002e0d98eab0346002c8d0812f020e045c00382ad0306004435e91a122ce442401c4117a48a2cf2083ca0d001706cc19e81a9040a06cc0038099030a5c64098815f0d7a002c44c854d0b4e088c1638038801706cc0d48205000e061409886bd02c6042c35d809902be37242ed80570016041c29082010446168425183ed03a9041e2128079000e026408b82890bfa4184083829882c7081423c81631a6a45cc2d341a98026068e00382532e41063e094804b2a91060e148804282e70dc42d1416b826207920b2c45703462dba0abcd6f1a6e0a846c741439dfa0a847d640319d4a00c474441178a5a045c0a182a305423ecc0b281571c9105967d9828b1cae396400782a12ab6391a0b1c46d08ee1a3a0abc2511bc50516003809902be094a085c0070bd202640af86bd2792015c085828d2b1e003caad8e768217001c04c85e902be1af435f810b0071050e0fd8a6e8217042c4d7413f812a43ea08bc1171c263b5a03cc079001220f203cc079114104ee0e481c52b0237dc04c4079827601e4003809902be07140e586bd007104ee03c8131800e094a03cc007013207240e2885c803306dc518400b803201e40058162825f125c09380070132057c729885c824f001c3e241218366001cb738087001604849c295452125002e21280150015048611e90a5046d03fe00381e7013103462eb8098815b128c83c949e813709749344099971a28840048b8f00222e42001c675027253cc001407380e601dc2048665152101de6448009150d01ce207835b082a00245424027881e10545f740038cea498c47984972946000c92280270b6218241b18497287614c431a864503ee17846da4027a48a2eac2eb81f68037584c7b08faf0c323eaa001c0030cee04e424b91a109c2006c2b481f90ac2107c69a86bd0d22009a028c051167d009e6b78d8f1a6e362c150867e8037000c33b81390a42468416a958f0d7a459a001c6770a42147c00d8139092e468400182ad004e0b5403995fb2762120446a836d1e821494291849709c237dc0eb9705089a1ae408e915080e704e424b80271a5a01cc59c8087046d01ce67e82491a65009e6bd856880470d0420d4003827219dc8d084e10006107c0fc802705aa0acc0974003804617842eb86770a4a148c00d8139092e051c27080032bf612048ba836d023a53d2001c25d049a154c69b8d691aaa00a46c685ad00ee15846a2820703e2411c39e87411a2a1cc480d86f301c606f41218cf11afe000c002934506e201ca03bcd8d08ea4b246c5821f1685008e2f082670046009e2f08139092e13848b39705031e57ec26086c08047006c27086b91af6125c09c8651015a19dc29285232bf61204264917506da02ac8c4401b89c204e401340118022491400d88c10046478c48c80770e760cdc184809b01a101de008801b00ee246419e816d00ae13840038e990132145c74a82510d7a042cb3d8dee81a326948e38ad8813713448fd88048133001c7228099039a054a011c011248a2914011801b1232230404d89f480ef23040038011248a288455f91fb1731008e00891e31481006e00d81ad062601dc498401b8022491400d80130046478c0688a41090e0b4433180ff0ae633ac67192a916f213343ff82730d02254c88586371b6209aa07fca052a5a2562068c01b0832004204dd5511291006e00d8011248a001c26891e30046034459c809b0c522e52068c01b09ea001c0108eab01de0ce4366409b87ca2582011c4970022468400384e1050e04e400d800709ea1b3407f8b3880370044922801b23c6015c0038023201a510450a8e0880473b3c39d800700462ce451789f3145a0c4492b82e316f21d94961829b1cfd008e767873b1d4a3a240e78293143e1d944f8401b8022004c003805700221384b8a91e30e764914011801b0596348404cce891d32093c74a401b89a213d44658b390036026c0688e7f0f5a0a949b74023800e015c00884e12e2a478c39d917b0222008c184862b0a9a169c2d48f811ebe3bfc10d8aa88047004439d8497263a45ec08e813900ae060c04c40118046004208cc0f501d20d149fd40d19672026c06887af0f4e0462008c01114850466243935704bd03461a0898d20162b0a018c2a11d71009e24b80308023046402b866f02320b14008802704ee059406883c282331ab40118011041503fe0108d7b1c865a92037c2b100dd026e38a87c71319025e9368cfa803754fc4c58b9c8023004409d80270cda004484c86372d6612549818ef1271a0ccc00d84cf05b61a644af8a0b14ae287c54182e100da046200dc489090a2542008c0110262009c00d4031824657e2013c6ad0045006e51f801b148a133c84587f1221613dc2a68a3680372914267908b0fe2442c9fc8948802312543368655056a0cfc00884f306260504bb7969f05ae1204140806701fe158c36382a7024e009a008c6ad004642740a240078062001c00996af180e004404d96b3000e004cb5780110062026c4bd809712fa135c1d5801b024204fc182833b165104feb5784d7165a4d8cb39872682430d644f0409b8062055a04bc1810063)) (q (ReplayFast.packedGroup 6 0x55ec09e412185be048209bc633026d051603c81b082870c740d5413d83ce096a09cd3b120bd00961488024825f1b4c313412b8ac20ae2094c2e905ce256a08cc119038504860048a62823f002416f82dd12b50466148827502c9033e15380fa8193059c752408f86e2023a04acef906f236b2039c3750a6a1d7a018c007006203440f2403d99ce3ec2018c16b04c2008c02b8095000e1af41288e770072055cac791090a4219c484c803d027200c424095491b6a0324919838700e6033a018ce7702ba00c201ec0230d7a00e473b810900ae063c0948493007a571444b823f00a1044e1e983c8819f050c7bf40c981a206aa05cc11d05850216004895e80d3432c20a82468047051402b8018802f044c52c400b802e002c011842101ba0ec45aa93ed06d2067c303812f0b72137c17040238016005c305400b8016231400b81ab004600241a08ca300d204ac7cf40698bde17c42598c928047005c0d580230bde12cc18e404f8a960932011ca45010a005c0058069038a013c01181411465013e4628a3d0d32231425a86c90ffe442c0f2817702f206ac26784f71b3e013c0e58950809f058c0004023835602e406481a706ce067487380dd0c16013c0118fab01d60822064c1ab01921eac0a540c98d32436c3648309034a033c06e839b147502e64628a3c810b2314034800b03da290a034c8c504a2002c0fb8069002e01be14c803f000101a600b81ab00d209b402b8f5280d301a4005841a80d3002c1a08a770d3e01a40058017038a0944151828700de032414c406f8682345c08f947514e501a6005834114ee1a7c128800b06820214539806909c6005c0e280b903c2078c08f842101ba2d941d88b5527da11bc23d806f07720462037cb5508de0ec488d842127da0714062806f0401047e2438a770356091453692b3081e1ff43ff8795221613e425281b329fa29a208cc13d05c102e61418a13017235ac68b40b994ee06ac1228a6d2566103c3fe87cf1225021602b84e30016005c0e2864f036e0b14360894f02421a942a581f10506284c15e82d3056e374a034c29704a1002e00b80690c1606b4005818903560604042831d1d6d01ee1ee854b0766095a034c1ad002e108406e83b116aa4fb40cf8347025e0b6c23e88868047105c2078a7a802f09dc2ea8017035a01a200bc8c50046005a034c439023e01ec0e2806903d1005e5218439038a047c00b84b5148a04640d780b9147904be0628179015d046607e80691ad502e6267831680d310e407e80c500d101ee022803f01f501a61a3886a802f02e406480c5023e10e40e284f30a960f6c0f483cd00d217ec0ec828505c2132400b819710d501a60e281e9037a10e408c80690346189a034c11f08720714170801700f601a4977886a823310e4118862681730a5c21c81c5023e03f407d828d007e152c0f48299045e022c03d8119032e02bc16184df01720f2c198890d24f902e60e282c305c201bc36980b8823301ec7df812f0232064c057411f89be047a0f6c0090682328208fc11f03da003c0f4c54b03d209da0f6c11f038a03641008277050e015c06a82ba823f07b424a80d504ee054c2ea8439023e4ea414c803f03e9047e2ea80d501b207140f082c305360b8c1ec811f08a50b8e06a805704ee0aee0a981e685370aec3a4927c83db035413b81530a96036421c829b05c20f34171803f03da015c0f342e381b20a6c06a82770b8a14ec21c85d505c60b841e681f485c7035413b85c50a7610e42ea83db03eb04040d681f503cd0b8627993dd05b70714161820105c10a6e13b854b08720b8c0f6805705360b6c0f342e3898612f402282e1809a0f72037c1c5066201bc93e42db87b20f6c4874253ac4209aa10dc6670cd6045a0d5c1ab04a600445e6409984360262126c24d20950b5e12693be8483090404c42d59d7a026204bc24d012d07ae0f5809885a3383c04c4007800e0262167c24d1d210b1612685fe857b09346ab4207840e0262159c24d101d007e126801e855f093419442ad849a21f2154c24d222507460e88098854f0934a6b42a5849a4b6a151c24d24d90a6e126952285330934aad4297849a1f120d4c1a901310a361268d5c851709346b24289849a4aba143c24d28610a0e126900c8503173404c427f8b960262130c2610131098e131809883bb077404c41ed849a07b212ec25d0131096612c809883b7076c04c41e9849a07a20a9c24d02a509f62e3809884ef176404c4273849a17a2135c24d0bd5033612680cc84d3177c04c42678bba02620efc1df0131097e2e9809884b7099c04c4257849a17920fbc24d03ed030e0618098818f031c04c42518bc2026210dc6a30d72094209fd07b09b2124404a913b0c9a51d431a8257027e012c35283cf268a086c8f44117822e026212bc5490cae53aa065c0cb0131094eb578c0284a3177410d41fb83f61a42121c5611d15071e009810a8303060409596af04865abc57a81ad038d090e3378ad084831094225421b884a0c2a09ec4250279082e21282f48173109405c40c1884a0302104c4250fd9081e21285aa840310942fe41fb884a44b20f8c4250e010766212843a836310940d841d1884a4c5a0e7c42527f507362129300839710941a941bd884a4a320dbc4252d9106ce2128b5283531094ac641a3884a54620c2c4250b29) (q (ReplayFast.packedGroup 6 0xbf401b843f050606b21bdcfcf006d0a0e0058e05051507c6141837703e10b0626e800084d71f741354253897a16cc0b682528513079c0678289000210dca2e82ca85130b041448229887e08a401b81ad202e0bf2144c0fb0512189a160c53f0b6e0a9c07d86251dba10dc00042a38162185c0bb4229879e18941144243a64200da114c43105ae00da085c10b04b1089e11383f0841b155c1069064842f087420882e684270b0415141fb8452085c12141e5848a079410981fa86e708bc125837504f50bf617e82d680170e8c005436f887e00da1b6d6230da205a21b1c363006d04c6098806e86cf126401b435baa3600da188c40308260c4219ec33d001228020c0c1d30a8e45840c086e48673254c0048338843b0874199400b801600da003c00729a5070e00381c28373001c0dc411f800e047a090c00702410d6600383c6830f001c0c34119800e04620bfc00702fd005e003801686ab001c3424077800e01da155c00705550bbe00382ee8607001c1814353800e22f202fc00700bd0d3600384b48377001c0dd4345800e206a1a1c00716010cfe00389c6867b001c581433b800e324a19cc00713890cde00389b4866b001c4e84321800e0c82199c00717ad0cbe0038bda865b001c4ca432b800e2b2213ac007186907ce0038be283db07cc13a824f03d90ca67d183771f490c9e3d4823b8476014218bc317006d0886110805082df17141ec816f03cd0c960038bd8863f022401b4215842a089c784431d874600da18dc1e71cd60b2a18bceb51d620dd4757408d811a00da05dc0bb04150c563058faa86270ec4188d31b006d0c2e1118050860f477402843058ae2103412642ff83b608fa03ac0750245038603c80e08417001c5ef400f800e003a0d8c20b001a06c201bc037000e2f52143c0b103c60f041434051800e014217ec62500450bde11781f306ee09ea091c0070245008e143802306ee02c2086c079092a19a4086868e85b7001c16d42f5800e2f12178c00717c10b9e003841a81cf001c015883705ca001c0d580e7065e0142172c08700010b8e0038a34839307140e481ca85c30c6c003d6af000d0b7614b81e68017002c1a642db8016120a0d1c00b0345064e00581928133002c04c42d780160dfa09dc00b02750b5600582d68483002c12042d380160b52168c00b05fd0b1e00582d0858b002c19542c18016188a15dc00b11d5079e00581e6803b002c00e414b8016052a04ec00b0139038600580e08573002c9f742b780163882152c00b1e6d04f6005813c8547002c78a42a180161b0214fc00b1f150a6e0058e1a8533002c70e429380163e1a143c00b1f290a0e0058f3284f7002c7a6427980163bb213ac00b1b4d09960058f6a84c3002c6b9425b80163e22126c00b1f2d092e0058f50848f002c7cd424580163dda121c00b1e0d08be0058f4e844b002c70f420980163bba100c00b1b9d07ee0058f0e83ef002c74b41f580163a7a0f9c00b1b7907c60058f3483db002c6dc41e580163d0a0f1c00b1c45055e0058f9c80df002c78b4021801638d2003c007052e002c0f1806f000e079c42e8d6b07aa0cf407280211ea638d47ce8f99045e055a0f1c00b000e07940f1885c83cb002c00382491db6078e146802082af002c193815683c30ec47f641cb8016217412841c7801635ea0e1c22505e104a6004812882f3002c16381788003002c00041bd8732517cb6c85a6835b002c366417b80161b3413b415782ae3c5a0bbc00b1f3d05ae0a2800b0996008a0a2c00b1ea504c600581f31ea5044e5fd840917e1042e00c97111cd503fe0058f7a8193002ca1f409780161384a439567037e025c69940b180163e6202bc00b10b900c600593ad02ed00ae0058eaa8047002c6e9401386e24572007c0ff1419002e01881f70046372402b816b0e76004c08581311a0e03dc08082c10d76044c14c80a5001e05eca6d800a804702c40d680ef0056070c01d802300ae030c0a28109019106b60e180b1004603bc722402b805607da058c1c30162386401180571c020a7c1498de71c2e04247e68dee805702c46e480570046001c0988e19035a3804150829f052638a46f3802b14dd06b6003803f037904c60988057275104c603783db07b204c40118e77035a00e2098c6bd026102c60e180b11b920b0401841c3807e00c40dec057053100f6019803c8373002c0dd404389ea049c02141b789b6141a0d9c5b704ad06c6125860d278106b602b970520b9048e5ed8341146902e609180b8823f047c53982e5129d04860908a58834b08c412140ab81563fe204cc0990d81068e179825a833f00146a7419d80ce0194b99958a832f0f541394187933e271c20489c4830316c40af4179a5220994008415182be1b52093c49b024e20344bc849b101a4b6403c81270cd2054497a863f054a061c08b4127824e19a486f4127ae2219a426c87130cbe01e408640ff947e09bc51a406f82f2065c0c0812701fe04c40dc80070e76004c037813c81ff0604093805701fd065e0c0812701fd064e79a86891e9d06060c080ef02f305e419e418182f206020c7c27912bd0606b57802082f3071c0b541678a3e14540b3417784f600420b3c49502c500662db854b04d500460088bbb0a0a5abc5da4011803200445d94165899a5a6a0b1c07903f5055e10987ea8297) (ReplayFast.packedGroup 6 0x10dc0b08159008a03bc085840d00ad042e00f80c90216064a0b0c04708be027a0acc04702b2025c0f9844102c207ec2158403092242bc09141f3808e056421b821c82c3011c0ac843700120ccc02381590882100c04b842b0356135c023809f02460eb41b081270176122c2b887810692234a0acc5ed008d051e21481aa8247027c1d681ab008e00240f980410f2207ec8608099017504360e494ea81f3072481140e186f6011a034c6e7008f051c004832f065a011c199849700d201f40fd406981f2121c24280bb03923b3446685e2808f051c004832d02460cac1978047080610542088407063e06ac0eb809f06c600dc0c3820b01c21f1a023c00902460cac19784d1028e0cb427e87ad2162011c028849726260444043878505e9011e004832f09a2048c27e832b028e0cb4023806b00d203860d587ad21961eac004919303e60bd408680e10102082c1788c61002101a6004832f024601a2023c009028e0cb414c8eb1040a0984100815902c2390c023429980120cbc26884fd0f5e1e0c03c829903560dbc2168485013e486c2bb80bb05b258e4178429980120cbc268812309fa01a63d690b10f56051c196832b2626125c034919303f607cc00182f4828f0b9c1a0814705b50a5e2a582bc851b04e401b42598a9606cc12c428b879e0242144c55b02e50a0e1ec813c84ff04040458083012108460ce81aa83ef0a34022405b80b6023a0fac1f7042207d213dc363034a073a13cc187035509ce0bb824e819b033413b41f983f200e401b405780ae0d6a0c1c18307f109ae1d8824084cf430407a9294849b0d9c126425786c606941ff425586de0c72129c4a30f0909461b181f8849f04e40fc424d812e140a120c36307f501ee03e807a847b007c18d40258d5a009200cc01904b106ce00f81b2827f0b6409f404f803e013a11cc01f0551045e00f81168453007c12b4227803e09ca10dc01f059d084e00f827e81a3007c068420f803e099a103c3710b4d00de1d3803683f30e7c01b41cf874200da0e6c391006d072e1c9803683930d4401b41a9886600da0d2c427006d06762cd8036830f165c01b408b811600da0c2c589006d05de2c2803682c70e6401b4153873a00da0a7c397006d052e249803682730d9401b4129893e00da08ec3370012253208cc33f00122552042c0850669038e1a28009100500a60149278818b10341ab40c385aa0b4a05cc01f040d029602080a481533fa401b40a58c1605da04dc59d006d02661b085710dd102260ce81fe80ff1364ba1863b002101f600f825080af10bc01b4027803e090200ec027202e007420e8551038a007c02b4027803a154480b81c5003e009c37080578b120902013c01f03b6405c2498051003a202427081c5013202dc15d80d1034a053c0d5931b004e011e7ae8f7f041e3c6200ec01d202e124c2a884e1038a00e400f8047048201f415080d10982015c0ed81ab017601442b98f81044e3d7a02bd01709261b8411e80570ad101f680b8551038a007c1208493008e007401c841d0cb608f40fc856705de03447c181aa808f007c326821b0d21010602381aa803b00e480b80412342124c0b48133003a0042020c04102aa11248d0855109c2107c80b8493038a007c03e8391185e090415084c10ad101f60e28551003e01f406882630082055408e804d202e00e40d580fb039a009c6c1801f092604e4120407d836a01068d084e1083e405c249807f038a02e422491a109c2107c80b80390afa11e4020807d01ee0294054407d8c7241b405d81c50d4a1a8c0c296328083071405c801f018500e601c80891cf500e673d8039037e0e2c00f84e10082517c03c82bf00fa06a482882c9028501f632d82d0807339ec270804100721934045811901fd00e6249940f0072004202bc44f135d010600f825904c6034413f9017092601042a884e1291a0714a2f808b00fa10740a589af0662058c0d580510b1a02ec2b9824d048a02ec1768129030d007e00f82dd01de011201dc29904f2095413d401f845200ec0628153007608a42ed80c5008a038c00f81cb1ad6084c0e78347279a0b6a01dc229008a03c401d809b00ae152c6b5808b051a523c18b401f8392007a114c2972e01084e04382bc83f70d6452141f1884600da0f2c1e503f6084c12541ed9bf637745ab8df083af128401b4197865237520b7c23f044105b62af855b07fd050e11c830a819b05bc44540a385c21b6a037cd9d1c720de471f4021816201bc010814502ae1864a41409f947600241924097887a00da023c14300120c0a022c289008a011c1ec81d70a92124c00f80cd0136027c05180970452065c23a83650712094ca43826a812f09cc157816d012d065e144804503ae124c114882b12720a2c0d64113874a00da022c283008a0002013c0270225027619d8009152101161418289008a065c005853f03da09cc0d983db013a594c01b41ed808a0a0c14481ed055e09240e541ed832e4a5414182c10016594cae24197808a0a0c0d5828901e60f5421e819721820abc01b80bb2b8a15c412482a4808b13b41418289038a01142a581ed07aa065c15780cd058205b47da41ed851235ac14181ab001607b42c4855b006e0a8c17b41ed80160a0c0f68499093657120f6c283101a3f54139409d85ee07b404e81f106ee093c13c42838512)))) (q (q (ReplayFast.packedGroup 6 0x9dc04d84db06ce04341ee84c5076200a4027824e821b006c13b801705060434027924902850436065801b002e0b1c135409b8036032c13b809b04d60d8c06e82db01b2005c163409b8036013c04d808b063a005c67c82828137006c02781ab001e014408680171152026c8ef80ba821b032c027813d2492088a085c2e7081e027a027c55b1151006e00d817b0036032c2e285d103ce0a9c02e82b28037032c0d5810b0036032c10d88a9009e16c4135813d01ae14ea085c53f036607dc09e40cd845e09b400940cb819603340224105828a055c30c80b081ff0a5c0d640d983ae0c7c0e740cd81de00aa012c40d004902de2ad823502e502b602782ca8077032401d8375056d026e0948272811f06cc0f340898c4e06aa040c627019901b67d38f550c2e3e9202ec08b01f50136026805d039a072c00b822080bb01340e58017039a08fa026c017005603cc026800d2aee04f2026c5490515005e2a8804d002e01740368437012101b602e8097002d017683d801680b70614146401780b60174370806d046a03fc0088017021612548f9406d80ba01b40658551010210e40004081838a040407d81b906a60764000406d80b61b8402e804d0aa20714048814b011601b4000819d0c4e00dc146826304fa0d8c07d827f0c1e0d4c0ec406d86de000202ec06d04ee020402e8000810344cc036c06d016e01b402d86e10aa20134048849701021124044868d0175022602d86e10aa2013424b809100da020422482c481030234008878502d211fc349810505f501b602d86e10aa20134048808d00da02ec04d868d089202b2036c05b003a07ec00893c705cd007603e801c80bb016c04386e080b7017402d8551009a0244036816301020272036c05d00b6154402680910296076c0df831f0102562c116805080bb004c02d805d0aa2013404881db00da06ac028826f028901b60c382b5013901760ed812d00a1016e0e4805b2e22076c02e8395040d017602d9711035601b40ed805d0caa01442ba810d04890176044805b03b6013403680cb086e014407d808f00ba0792044c05b2e2206ac0ed804d00a215d4248806d037e04840078f47045a04340b3808880b701b40ed804d038a00ac02881bb00b603a40ca80d901aa0cc41618125021e4464030812f0459016e0e4806d03b6014402d8495017604342bb8f81025f11cc238804d03b606fc0f4836a80b715440e4806d005606e40ed805100b619a433980bb021a05242bb824480b701340ed81c900da00ac0dd8051019606fc02d812f02820272097cd0501f608b421c836a825b043407f4125ab2a0ac493e406d8392137c02691570c6e076c092974f234201b409681bf069201440fd80bb0aee04dc097813f03d206f209fc1f500a104be2bb848b00d607bc1af83810f061ebc09741378916198434087e1221604beb1382e680db076cb8881ab00a20dec2ba974f00d904b6899800103b601340f44123a97e03ea090c059011d047e07a802a8223075c1b381ba80871a840938042819b006c0d540a1842a36fa01ec12f007a130425e84c702fa028406685bf01a200643168030807b04bc06881368013002401e410d80120e3a085c009023d04160048120801f002400741038012063a039c00900e5005e004801681f300240c540e180120d3205ec0090f9502d600490548167002405e409d801228ca041c009129101fe0048a4480d3002454d405f801227d2023c5490451009620b809c80270b8c004c04700d213d400981fb001202ec09380248013011c004801303f6017c08688cd01f1017e02380090922136cb108069002619ec02380092e2207ec24884db09da017ca2893b10a424cbc0598111020a503403f882080bf004c02380092e2206ac2b881fb00d219ec008863b048e240c80e8265052a2082021d0bf28a100960128010802701f4004c009066601a4008804700f2004c09f80bb0922002402f8043035e020c0c08fd50612025c196832b09161562041c04700d20642021c0430026011c26c84910bda42bc12684030856048a02fd6b9008d004e02384d9092201a427681fb00be004c10e80430356020c05d80112a4a1fc40cc95730e421162041c069008e13d40048127013e00941a78274808748d402340138106011c21484d9092201a402195732c4241c400994ea8107011c21481fb09b21244034807909da13d40f8836300220094ab09621033213140c1406d840e0c02034c04700d2025c83d406981c205840238159036a01a4004806d003e011402f806b01de03d40418343067205c4096848d09221364893938f0222408c0818090810702d4202822480db011c041806d0aea02fe91a81aa80db05640b08083008e06d4004832d00d20cac09680e10666101405f80bb00da12348ed87872e921bac8c840bf80da12342bb91b9017d020e028816106c203840238159036a01a4004807906560cb4199812d091a13541d684050216020c26c849103b658843c0834929d6192432a823705fe15840e8945081071364248848d00d6020c1c187872c421bac048814c8217011c02881db02b2496c07a907a81c3011c0f9812701765c440d5816101c2103408580cb086e0a44004822f044a0c14103820503b609c4681820883e7011c0b0971101c206ac206843707be182c0208faa8217011cb8881ab09b6) (q (ReplayFast.packedGroup 6 0x164076832722463a12017c03b016616dc01780391eb100be010825d00b200ec018840301f652fc7088ed51b8603e4002802e8167008412e803b00b214d41ba8e151db200cc1e0834b201e02ca01cc0390a92011205fcced0011010e1b381f106c602b2003c043000d026604c8006816f0334003401b800e006c06540afaa16001a020c041000d02b600d81f88157030c00340a78182001a01cc01b0071029618880068147042c003409b815a001a007c00f000d02460818006811f059400340018002001a044c35d000d01f6062800680f7026c0034077811e001a03ace71000d01ce3c9800680db006c03a800680d7186c00340699b62001a033c69d000d0196003801b00d9018e8ec800680bb001c00d94c680b3001c00d806280af0164003404f8c2a001a023c26f000d011600d9053000d00fe2048006807b104c003403b8c32001a018c613000d00a620a8006804b15d400340238ae2001a010c01b014a001a00cc48700d60c7c04381a1082201443d782e90aee1e0c8a590ac800f001c0154017863e0b6a00ac01b1029003600d821c800f001c02280ef0596006c003804501de03d400c80e9007e152c14b805d001a0244156400d8036085a003c0bf005200340038015002e01440b580ef003603d4143821c802f001c00b804f042202ec245802106aa028cb1c81fa804300ec03d4017800e1464290852f002e008402781db0176004417393c7004e07ea010c00d00a205ac02885270a5e1464003805700421a9c0a840218036001c05180f5002601a4058821704f1005e003800d0a32005400b813100a1005e00d80a303f6009402782110176122cb1c8077015e03bc14340158036013400b945f00e60634063805101220842006c007002a00940064015800e158400a81ff00ce344402880f3004200c40a48543004500c60a581cf002e225a010c1c70ac207fc03281fd0cda0b3200ac01b000e00a41088233004a00340638091004500362b0800d205a344407d400d846208cc03940078042011c07a80ef01d204ec09e9577005200540068031007a029c1018cdd010e001c03e8ff301c2051c17c82aa807b03540234031808e03d40444007807a415c00381790156111c018404782de008600b80b701ea03a40e280470a4223440104073858e03ea023c01b019203d4077813d014601ec00b81fb008e03840398321043a01fc0d784d321160454173406983f61a6c05d82e922ee037c05f8068808f011c04440c98052032406785bd020e159c06ac0e901ea0082068c1af05cd033e00d80c901d203d42e083fd014607ec34d821d013e004c26983ad0d6a1fa43f894fb2216017c0d781a705ce367c04140c99fea092407d804d016f0b5c05b40198036007c0c980190191010e3088042807b00f40d540cd8c2205ca065c61119fd0106308804081871844a2840c18c22081a05bc255035502be17e81aa815b1844073400f8c22003a053c12b035502963088226814703440d540018c22000204dc6110a81023e308902e80fb07640d5407b83a206aa03ac6112d8101b6308957880c71844a2e40598c22492202bc61f0355013e2cc81aa808f17ec0d5403b8b0606aa014c25f0355009631281aa8037006c21b81a9080601f40fd890505cd006e83d803b0052032c023801b009e1524012808f16ca035c00b80c2809f011c014803b019602b400b8074807700a4023801b00b20a04027803b00ae182c409860703c20dcc06e800f03860aac043819680af011c014803b009e06ac02b81c300d900ee02780290196011c26d803b07ba070c1d8860b00823e9a027c0cb1116013c09e806309da136c1794063809e01641348029008e006c03182db00ea0204012928106d20b940b940758a56204c0a14063808e00a402b860b102e03740f04057808e00a400d802501ba2d92012c1ab008200947d5404f8196016413480470052006c02b88130642013c11a800f02e63d842af92810081016606582dc805300a4023c0cb05ba09da014c047007600a418c80748053032c023802909e204ec11e828104d2005c1eb815f027a0b1c0618fbf002a02ac0d880630d4e050414782be807706bc0db40298196222c09d8029027a16dc00d803b04d2057c36b80cb003600a409e803b1116011c27883190346136c03a4029819606ac023801b04b20164027807b01d203740db80290196011c02780e9036e026a03dc0470632032c07e81af00e90166065807b04b2011c09d80a3007e0164052407b897e01ec0f540a5815e030202cc05901d203549f482c28147011c0658101008a06bc04d407385360a7c12d80730525011e05280a2807716dc12c8239008e00ea052c0cb2e2209dc16d81e7019e021c07f40a38036032c0d5823d20f6026c16d80a30102048c043800f060d028e16d80cb013604ec134828102be006c05180871fea03ea051c20705122dd4051409b819609a4140813b003604f400b888b02a2015c05b800080af04140d54029804a033200dc09b07ae015c00d809b002e0a0c01480cb04d20a0409d80a509e2057c08680a7050a03ec02e8139063e058c0a7848105b615b40a08d0e821b0294065801b005209a4140813b02a1029600d8029062609dc052409b80520c4c00d80cb04ee06ac13482810276222c1bd81510082042c18a404f833603ea014c01b0196) (ReplayFast.packedGroup 5 0x22c00f82db03ae036401a805b0a86009603c8026800b001400ec00d002f00f405840058312001400b8000801700a41734007807a3d72002c00903f61374121800d007a3ac400481b503f6002c107813d000a002400981fb252a02ec0c4808305d600740038d1300fe0c8c044401d801a00f47d4400b8012002c00e81fa801700340c4800b006e00240fd802d0201002e01d90230015003e02880a70049002e0c481bb00160d8c06c400b831206ec01d800f004a0144043800a804b0034009803d008e00947ad400f831206ec2a2800f01d2021c0b680b6801f003401e8189037604ec07d80d701b600fc02880a7001e094c027403f8042077416181332dd900ee004813b031213bc024802103f600ec01f907b0376056c0aa815d01f6035c06d82c30212046c02281df00164ec405581d5022d0116028836d001e0094125403f801200ec0fd8189022209ec12880e9002e022c2a2825704ce01da01dc009001a07ec0c481011d6200f4016c01706ce288a004c00d0026002401d805f005a004c004803b00be070405d812706420ae2016c1b5053a020a004c6ad005a002429f806d00ba16d4058800d005200fc0528bfa805b00243568053008a16dc032800101e2054c09e8235016d0026006802d0d1a18dcaf587f12216002202ac0db2aa5014e00685f70059013e07480ed00c202847a2403b80760344015403b80ea003201cc08f001900de01e8eb0806b075c0468037009a044a00dc01b1d6100ce0fd90c1017500c60e983e1122a18dc20185ef00c500be34f8088805b0b9c2698029017658347334009811e0b9a002c021006214dc0a2821f000a002412e81e28013024c0044005800a00bc07a80eb1c550016010802f009a15bc01a806f004209740a2804f0062087c017804d006a00e429b81a500ae00b46c88d9900660024002820c805b14dc1f4802d0e6e1bcc05f807100aa377a01cc56f1b3638dc71e8de1033e03e201ac1450062087c02780590ade00e40768eb6805f00bc010825d01f615bca5f8080805f00bc01a8e3a8063016401780311df900d60748eb0806300c407a80591d1100c60a2804f0042097402c856f0062009401a804d012a00e401d805707be36bc1bc8d951bf238bc05a809300a6034a01dc56f064d00e6891823a806b0514027802104ba0164017803480630514027802104ba01640178031006b03eca5f8efa80630514027802104ba01642b7804d034a00c401c80571b4a00ec6cb8da91b26368c01a8b17016900ee2b78d950076377471682191c5d00eeb8186ed0dde1cfc37c80b503d900e60278ef91b5a38c46fe803504565c0caea80b48063))) (q (ReplayFast.packedGroup 4 0xd2009c0a3002600e43d5818900fe070c02086ca802700b401c87ab0f1e00948d192f5061217bc04f817508ce00aa008c007010600840168005009a004400994750175004e01a82e6802300b4001c0030139001e003849d08be0062003c011000e004c2158019036a002404f807d00fd00660168011003a001c0488119004e026408e91e30175004e016801d000e13740028503252a06d405d80850232009c0574011805a137412681b50105001e016800706ce025c7ea4007805a13748da80e304261a8410781510bde049c05d81d3003a01ac3e684910cb6001c0084009801200ca006c00d0032004a01ac09b002500b600481fa80574b7c0064029aa3a004a013c3ad00190096266800c803f0bac009401d807a003200bc029001900561868012801f0c3c0094005801a005c002400b801207ec27084972342004400380bb28ea44ec0258014800f0034009803d05be019a002c00d000e090425d80050152002c0584005800a017a003c00501ba017a002c009000a00740fd8007001e007c26e836700860934072816d00f5007e004801d000e003c1b181fb000a062416d81d701b200ac056854301ca01dc12b400780120034009801d00a2011c0fd8189252a0b6c00384a306c60364056854302ee009200ed07b0012062400e836303f6) (q (ReplayFast.packedGroup 3 0x3ca90400b804200b40058000800f00b40008021000e002e05d9295009a51d2003c023003a001c03f400988be0002003c003000200b400f81d30c6e018c03c85ef017100160028001005a000c05481af0012007c011803100fe00140008003035e002400f80a9002a00ba002c00109ba00b2000c2e7002e000408f80b08007020c00196b9000e002c1738021005a04d40d38011000a03749a1804d2cbe0d1c2629475004201a43d887cf004a007405d800d01ee031c00985ef00d5004e02a8401017a11bc98e4011803a069c00d400b800e05fc034800b0f5d001e18f80008007001c008808305ce00b400980bb0006) (ReplayFast.packedGroup 1 0xc0168001000a3f52001c003012e0002002c14b000700240028003000e002c011866300521f5c3d38073067a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35627 : (runProg 6 (evenMask 217) (s35627,get4 s35627 0) p35627).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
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
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h27 h29 h30 h64 h72 h78 h87 h88 h92 h93 h106 h118 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s35627 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3886,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z986,(R Z5066 u78 78),Z986,Z986⟩,⟨Z2048,(R (R Z5571 u23 23) u87 87),Z2048,Z2048⟩,⟨Z2827,(R (R Z6945 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z178 72),Z4274,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨Z1283,(R Z5163 u78 78),Z1283,Z1283⟩,⟨(R u107 (R Z2241 u105 105) 107),Z5758,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R Z3073 u64 64),(R (R Z7298 u16 16) u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),Z4582,(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5269,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R Z2482 u128 128),Z6084,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3384,(R (R Z7488 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4947,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1861,Z5410,Z1861,Z1861⟩,⟨Z2660,(R (R Z6669 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3653,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4092,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1003,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1003,Z1003⟩,⟨(R u72 Z2079 72),(R Z5595 u27 27),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R u118 Z2869 118),(R Z7004 u30 30),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4382 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1322,(R Z5189 u78 78),Z1322,Z1322⟩,⟨(R u107 Z2277 107),Z5781,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3134 109),(R (R Z7354 u16 16) u92 92),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z499,Z4648,Z499,Z499⟩,⟨(R (R Z1622 u87 87) u93 93),Z5291,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2512 113),(R (R Z6248 u16 16) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3456,(R (R Z7569 u30 30) u88 88),Z3456,Z3456⟩⟩,⟨⟨Z774,(R (R Z4976 u23 23) u87 87),Z774,Z774⟩,⟨Z1885,(R Z5451 u27 27),Z1885,Z1885⟩,⟨Z2676,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2676,Z2676⟩,⟨Z3719,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4142 u27 27) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1042,Z1042⟩,⟨(R u72 Z2095 72),Z5648,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨(R u106 Z2975 106),(R Z7173 u16 16),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z273 u8 8),(R Z4424 u27 27),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨(R Z1356 u92 92),Z5209,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2320 109),Z5828,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3207 u128 128),Z7406,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4730,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5331 u23 23) u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2550 113),Z6380,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3505,(R Z7641 u88 88),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5001 u27 27),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1956,(R (R Z5519 u23 23) u87 87),Z1956,Z1956⟩,⟨(R u113 Z2726 113),(R Z6824 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4198 u23 23) u87 87),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u118 Z1139 118),(R (R Z5133 u27 27) u78 78),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u43 Z2218 43),(R Z5683 u27 27),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2999,(R Z7238 u92 92),Z2999,Z2999⟩⟩,⟨⟨(R Z352 u87 87),(R Z4496 u27 27),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1427,Z5240,Z1427,Z1427⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5980,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3322,(R (R Z7443 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z609,Z4922,Z609,Z609⟩,⟨(R u43 Z1789 43),(R Z5361 u27 27),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2605 113),(R Z6472 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3589,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3589,Z3589⟩⟩,⟨⟨Z923,Z5048,Z923,Z923⟩,⟨Z2000,(R (R Z5549 u23 23) u87 87),Z2000,Z2000⟩,⟨(R u118 Z2780 118),Z6898,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4056,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z991,(R Z5071 u78 78),Z991,Z991⟩,⟨Z2052,(R (R Z5580 u23 23) u87 87),Z2052,Z2052⟩,⟨(R Z2836 u87 87),(R (R Z6970 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z185 72),Z4296,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1302 u93 93),(R Z5168 u78 78),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u43 Z2249 43),Z5763,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3078 u64 64),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),Z4596,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1572,Z5274,Z1572,Z1572⟩,⟨(R Z2486 u128 128),(R Z6108 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3417,(R Z7506 u88 88),Z3417,Z3417⟩⟩,⟨⟨Z724,(R (R Z4952 u23 23) u87 87),Z724,Z724⟩,⟨Z1866,Z5417,Z1866,Z1866⟩,⟨Z2664,(R (R Z6685 u64 64) u128 128),Z2664,Z2664⟩,⟨Z3671,(R Z7770 u30 30),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,Z4116,Z35,Z35⟩,⟨Z1007,(R Z5095 u78 78),Z1007,Z1007⟩,⟨Z2083,Z5609,Z2083,Z2083⟩,⟨(R u49 Z2902 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4392 u23 23) u87 87),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1338,(R (R Z5194 u23 23) u87 87),Z1338,Z1338⟩,⟨(R u45 Z2301 45),Z5785,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3145 109),(R (R Z7368 u16 16) u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z506 u78 78),Z4696,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1630,Z5304,Z1630,Z1630⟩,⟨(R u113 Z2516 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3463,Z7586,Z3463,Z3463⟩⟩,⟨⟨Z809,Z4981,Z809,Z809⟩,⟨Z1889,Z5481,Z1889,Z1889⟩,⟨Z2680,Z6786,Z2680,Z2680⟩,⟨Z3756,(R (R Z7836 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4156 u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1093 u93 93),(R Z5117 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u106 Z2201 106),(R Z5663 u27 27),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R u106 Z2982 106),(R Z7190 u88 88),(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨(R u72 Z286 72),Z4438,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1400,(R (R Z5225 u23 23) u87 87),Z1400,Z1400⟩,⟨(R u109 (R Z2328 u105 105) 109),Z5836,(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R Z3235 u64 64),Z7421,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z579,(R (R (R Z4907 u23 23) u78 78) u87 87),Z579,Z579⟩,⟨Z1731,(R (R Z5337 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6412 u92 92),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,⟨Z3521,(R (R Z7650 u88 88) u92 92),Z3521,Z3521⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5016,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u118 Z1972 118),(R (R (R Z5524 u23 23) u27 27) u87 87),(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u118 Z2768 118),(R Z6843 u92 92),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3825⟩⟩,⟨⟨⟨Z139,Z4216,Z139,Z139⟩,⟨Z1212,(R Z5148 u78 78),Z1212,Z1212⟩,⟨(R u43 Z2224 43),(R Z5699 u27 27),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3031 107),(R (R Z7248 u30 30) u92 92),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u72 Z384 72),(R Z4504 u27 27),(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1431,Z5245,Z1431,Z1431⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6008,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3337,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R Z615 u92 92),Z4927,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1827 107),Z5375,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2616 113),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3613,(R Z7697 u30 30),Z3613,Z3613⟩⟩,⟨⟨Z932,Z5052,Z932,Z932⟩,⟨Z2018,(R (R Z5556 u23 23) u87 87),Z2018,Z2018⟩,⟨(R u118 Z2784 118),(R Z6917 u16 16),(R u118 Z2784 118),(R u118 Z2784 118)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4064,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z995,(R (R Z5076 u27 27) u78 78),Z995,Z995⟩,⟨Z2060,(R (R Z5584 u23 23) u87 87),Z2060,Z2060⟩,⟨Z2840,(R Z6979 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z194,Z4340,Z194,Z194⟩,⟨Z1307,(R Z5173 u78 78),Z1307,Z1307⟩,⟨(R u107 (R u106 Z2269 106) 107),Z5767,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R Z3102 u92 92),(R (R Z7320 u16 16) u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z459,Z4614,Z459,Z459⟩,⟨(R u29 Z1588 29),Z5278,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u49 Z2499 49),Z6148,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3434,(R Z7526 u92 92),Z3434,Z3434⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4966 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1875,(R (R Z5423 u23 23) u87 87),Z1875,Z1875⟩,⟨Z2668,Z6713,Z2668,Z2668⟩,⟨Z3682,(R Z7776 u30 30),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4122 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1019,(R (R (R Z5102 u23 23) u78 78) u87 87),Z1019,Z1019⟩,⟨Z2087,Z5614,Z2087,Z2087⟩,⟨(R u113 Z2934 113),Z7079,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z247,(R (R Z4408 u23 23) u87 87),Z247,Z247⟩,⟨Z1342,Z5199,Z1342,Z1342⟩,⟨(R u45 Z2309 45),Z5791,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R (R Z3180 u30 30) u54 54) u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R (R Z3180 u30 30) u54 54) u64 64),(R (R (R Z3180 u30 30) u54 54) u64 64)⟩⟩,⟨⟨(R u43 Z530 43),Z4704,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5309,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2521 113),(R Z6312 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3489,(R (R (R Z7596 u64 64) u92 92) u128 128),Z3489,Z3489⟩⟩,⟨⟨Z813,Z4988,Z813,Z813⟩,⟨(R u109 Z1918 109),Z5507,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6794 u88 88),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3761⟩⟩,⟨⟨⟨Z88,(R Z4172 u78 78),Z88,Z88⟩,⟨Z1098,(R Z5123 u78 78),Z1098,Z1098⟩,⟨(R u106 (R Z2205 u105 105) 106),(R Z5668 u27 27),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨(R u106 Z2986 106),Z7200,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z4460,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1408 u92 92),(R (R Z5230 u23 23) u87 87),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2333 45),Z5867,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3250,(R (R Z7425 u30 30) u88 88),Z3250,Z3250⟩⟩,⟨⟨(R Z590 u16 16),(R Z4912 u78 78),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u106 Z1768 106),Z5342,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2558 113),Z6432,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3546,(R (R Z7655 u30 30) u88 88),Z3546,Z3546⟩⟩,⟨⟨Z901,Z5020,Z901,Z901⟩,⟨Z1982,(R (R (R Z5530 u23 23) u27 27) u87 87),Z1982,Z1982⟩,⟨(R u118 Z2772 118),(R Z6851 u30 30),(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3830⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4236,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z5153 u78 78),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨(R u107 Z2229 107),(R Z5704 u27 27),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3041 107),(R Z7263 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u72 Z392 72),Z4554,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R u29 Z1477 29),(R Z5250 u27 27),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z6028 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3353,(R Z7456 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u45 Z622 45),Z4933,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1837,Z5380,Z1837,Z1837⟩,⟨Z2645,(R Z6576 u30 30),Z2645,Z2645⟩,⟨Z3617,(R (R Z7732 u64 64) u128 128),Z3617,Z3617⟩⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R Z5057 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2029,(R (R Z5561 u23 23) u87 87),Z2029,Z2029⟩,⟨Z2795,Z6932,Z2795,Z2795⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4076 u27 27),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z999,(R Z5083 u78 78),Z999,Z999⟩,⟨(R Z2072 u8 8),(R Z5590 u27 27),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2859,(R (R (R Z7000 u64 64) u92 92) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4370 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1315,(R Z5185 u78 78),Z1315,Z1315⟩,⟨(R u107 Z2273 107),Z5772,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u45 Z3108 45),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z483 u42 42),Z4636,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1617,Z5284,Z1617,Z1617⟩,⟨(R u113 Z2508 113),Z6184,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3451,(R (R Z7556 u64 64) u128 128),Z3451,Z3451⟩⟩,⟨⟨Z756,(R (R Z4971 u23 23) u87 87),Z756,Z756⟩,⟨Z1879,(R (R Z5430 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2672,Z6734,Z2672,Z2672⟩,⟨Z3688,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R (R Z5107 u23 23) u78 78) u87 87),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u72 Z2091 72),Z5631,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2950,(R (R Z7157 u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨(R Z269 u8 8),(R (R Z4416 u23 23) u87 87),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1352,Z5205,Z1352,Z1352⟩,⟨(R u109 Z2313 109),Z5813,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u118 Z3189 118),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u107 Z548 107),Z4720,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5313 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2530 49),(R Z6356 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3496,(R (R (R Z7604 u30 30) u64 64) u128 128),Z3496,Z3496⟩⟩,⟨⟨(R u72 Z823 72),(R Z4994 u27 27),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u109 Z1931 109),(R (R Z5514 u23 23) u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2718 113),(R Z6809 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4188 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u118 Z1128 118),(R (R Z5128 u27 27) u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u43 Z2213 43),(R Z5677 u27 27),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2990,Z7225,Z2990,Z2990⟩⟩,⟨⟨(R u72 Z331 72),(R Z4476 u27 27),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1412,(R (R Z5234 u23 23) u87 87),Z1412,Z1412⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5872,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3261 u128 128),(R (R (R Z7433 u64 64) u88 88) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z596,(R Z4917 u78 78),Z596,Z596⟩,⟨(R u106 Z1774 106),Z5349,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u49 Z2588 49),(R (R Z6456 u88 88) u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3557,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3557,Z3557⟩⟩,⟨⟨Z907,Z5032,Z907,Z907⟩,⟨(R u118 Z1988 118),(R (R Z5544 u23 23) u87 87),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R u118 Z2776 118),(R (R Z6877 u64 64) u128 128),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3859⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4250,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z5157 u78 78),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨(R u107 Z2237 107),Z5753,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3047,(R Z7293 u16 16),Z3047,Z3047⟩⟩,⟨⟨(R u72 Z401 72),Z4562,(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1556,(R Z5255 u27 27),Z1556,Z1556⟩,⟨(R Z2457 u16 16),(R Z6056 u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3373,Z7471,Z3373,Z3373⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4938 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1853,Z5389,Z1853,Z1853⟩,⟨Z2651,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2651,Z2651⟩,⟨Z3633,(R (R Z7739 u30 30) u92 92),Z3633,Z3633⟩⟩,⟨⟨Z971,(R (R Z5061 u27 27) u78 78),Z971,Z971⟩,⟨Z2043,(R (R Z5565 u23 23) u87 87),Z2043,Z2043⟩,⟨Z2816,Z6939,Z2816,Z2816⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4050 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z988 u87 87),(R Z5068 u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z2049,(R (R Z5577 u23 23) u87 87),Z2049,Z2049⟩,⟨Z2830,(R Z6961 u92 92),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z179 72),Z4277,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1284,(R Z5164 u78 78),Z1284,Z1284⟩,⟨Z2242,Z5759,Z2242,Z2242⟩,⟨(R Z3074 u64 64),(R Z7302 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),Z4584,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5270,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨Z2483,Z6092,Z2483,Z2483⟩,⟨Z3385,(R Z7492 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4948,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1862,Z5413,Z1862,Z1862⟩,⟨Z2661,(R (R Z6672 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3654,(R (R (R Z7767 u64 64) u92 92) u128 128),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4104,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1004,(R Z5089 u78 78),Z1004,Z1004⟩,⟨Z2080,(R Z5596 u27 27),Z2080,Z2080⟩,⟨Z2872,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4384 u23 23) u87 87),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1323,(R Z5190 u78 78),Z1323,Z1323⟩,⟨(R u107 Z2278 107),Z5782,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3137 109),(R (R Z7357 u16 16) u92 92),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u106 Z500 106),Z4656,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R Z1623 u87 87),Z5294,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2513 113),(R (R Z6260 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3458,(R Z7576 u88 88),Z3458,Z3458⟩⟩,⟨⟨Z775,(R (R Z4977 u23 23) u87 87),Z775,Z775⟩,⟨Z1886,Z5473,Z1886,Z1886⟩,⟨Z2677,Z6779,Z2677,Z2677⟩,⟨Z3733,(R (R Z7802 u64 64) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4144 u27 27) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1065 u23 23),(R (R (R Z5113 u23 23) u78 78) u87 87),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2096,Z5649,Z2096,Z2096⟩,⟨Z2976,(R (R Z7179 u16 16) u30 30),Z2976,Z2976⟩⟩,⟨⟨(R u72 Z276 72),Z4430,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R Z1357 u92 92),Z5219,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2325 109),Z5830,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,(R (R Z7410 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨(R u107 Z558 107),Z4732,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5333 u23 23) u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2551 113),Z6384,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3506,(R (R (R Z7643 u30 30) u88 88) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5012,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1964 u54 54),(R (R Z5520 u23 23) u87 87),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨(R u118 Z2762 118),(R Z6826 u88 88),(R u118 Z2762 118),(R u118 Z2762 118)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4200 u23 23) u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u118 Z1140 118),(R (R Z5135 u27 27) u78 78),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u43 Z2221 43),(R Z5684 u27 27),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3005 43),(R Z7239 u30 30),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4497 u27 27),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1428,Z5242,Z1428,Z1428⟩,⟨(R u109 Z2363 109),(R Z5984 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3323,(R (R Z7444 u30 30) u92 92),Z3323,Z3323⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4923 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u107 Z1815 107),(R Z5362 u27 27),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2612 113),(R Z6476 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3591,(R (R Z7688 u30 30) u92 92),Z3591,Z3591⟩⟩,⟨⟨Z924,Z5049,Z924,Z924⟩,⟨Z2006,(R (R Z5550 u23 23) u87 87),Z2006,Z2006⟩,⟨(R u118 Z2781 118),Z6902,(R u118 Z2781 118),(R u118 Z2781 118)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4058,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z992,(R Z5072 u78 78),Z992,Z992⟩,⟨Z2054,(R (R Z5581 u23 23) u87 87),Z2054,Z2054⟩,⟨(R Z2837 u87 87),(R Z6971 u88 88),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z186 72),Z4302,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1304,(R Z5169 u78 78),Z1304,Z1304⟩,⟨(R u43 Z2250 43),Z5764,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z3099 u128 128),(R (R Z7310 u16 16) u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z446 65),Z4604,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1575 29),Z5275,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u49 Z2490 49),(R Z6124 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3418,(R Z7507 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R Z746 u16 16),Z4953,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1867,(R (R Z5418 u23 23) u87 87),Z1867,Z1867⟩,⟨Z2665,(R (R Z6688 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3672,(R Z7771 u30 30),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4117,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1008,(R Z5098 u78 78),Z1008,Z1008⟩,⟨(R u72 Z2084 72),Z5610,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨(R u113 Z2921 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4396 u23 23) u87 87),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1339,Z5195,Z1339,Z1339⟩,⟨(R u45 Z2306 45),Z5786,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3153 u93 93),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z512,Z4700,Z512,Z512⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5305,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2517 113),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3465,(R (R Z7587 u64 64) u128 128),Z3465,Z3465⟩⟩,⟨⟨Z810,Z4982,Z810,Z810⟩,⟨Z1890,Z5483,Z1890,Z1890⟩,⟨Z2681,Z6788,Z2681,Z2681⟩,⟨Z3758,(R (R Z7841 u64 64) u128 128),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4158 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z5118 u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨(R u106 (R Z2202 u105 105) 106),(R Z5664 u27 27),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨Z2983,Z7191,Z2983,Z2983⟩⟩,⟨⟨(R u72 Z289 72),Z4440,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1403,(R (R Z5226 u23 23) u87 87),Z1403,Z1403⟩,⟨Z2329,Z5837,Z2329,Z2329⟩,⟨(R Z3236 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4908 u78 78),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1754,(R (R Z5338 u23 23) u87 87),Z1754,Z1754⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6416 u30 30),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,⟨Z3524,(R (R (R (R Z7651 u64 64) u88 88) u92 92) u128 128),Z3524,Z3524⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5017,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u118 Z1975 118),(R (R (R Z5527 u23 23) u27 27) u87 87),(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u118 Z2769 118),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3826⟩⟩,⟨⟨⟨Z141,Z4220,Z141,Z141⟩,⟨Z1214,(R Z5149 u78 78),Z1214,Z1214⟩,⟨(R u43 Z2225 43),(R Z5700 u27 27),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3033 107),(R Z7255 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u72 Z386 72),(R Z4508 u27 27),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1432,Z5246,Z1432,Z1432⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6012,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3339,(R Z7453 u30 30),Z3339,Z3339⟩⟩,⟨⟨(R Z616 u92 92),Z4928,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u107 Z1828 107),Z5377,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2617 113),(R Z6540 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3614,(R Z7700 u30 30),Z3614,Z3614⟩⟩,⟨⟨Z933,Z5053,Z933,Z933⟩,⟨Z2020,(R (R Z5557 u23 23) u87 87),Z2020,Z2020⟩,⟨(R u118 Z2785 118),(R Z6919 u16 16),(R u118 Z2785 118),(R u118 Z2785 118)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4066 u23 23) u87 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z996,(R Z5078 u78 78),Z996,Z996⟩,⟨Z2061,(R (R Z5585 u23 23) u87 87),Z2061,Z2061⟩,⟨Z2846,(R Z6980 u88 88),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z195 1),Z4350,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,(R Z5175 u78 78),Z1309,Z1309⟩,⟨(R u107 (R u106 Z2270 106) 107),Z5769,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7323 u16 16) u30 30),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z460,Z4616,Z460,Z460⟩,⟨Z1604,Z5281,Z1604,Z1604⟩,⟨(R u49 Z2505 49),Z6152,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3436,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3436,Z3436⟩⟩,⟨⟨Z751,(R (R (R Z4967 u23 23) u27 27) u87 87),Z751,Z751⟩,⟨Z1876,(R (R Z5426 u23 23) u87 87),Z1876,Z1876⟩,⟨Z2669,Z6716,Z2669,Z2669⟩,⟨Z3683,(R Z7777 u30 30),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4124 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R (R (R (R Z5103 u23 23) u27 27) u78 78) u87 87),Z1025,Z1025⟩,⟨(R u72 Z2088 72),Z5615,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R u113 Z2937 113),(R Z7098 u30 30),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z256,(R (R Z4410 u23 23) u87 87),Z256,Z256⟩,⟨Z1343,Z5200,Z1343,Z1343⟩,⟨(R u45 Z2310 45),Z5795,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7389 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R u107 Z542 107),Z4708,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1654,Z5310,Z1654,Z1654⟩,⟨Z2522,(R Z6316 u30 30),Z2522,Z2522⟩,⟨Z3491,(R Z7598 u30 30),Z3491,Z3491⟩⟩,⟨⟨(R u72 Z820 72),Z4990,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u109 Z1924 109),(R (R (R Z5509 u23 23) u27 27) u87 87),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6796 u92 92),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4176 u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R Z5124 u78 78),Z1101,Z1101⟩,⟨(R u106 (R Z2206 u105 105) 106),(R Z5669 u27 27),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨Z2987,(R (R Z7201 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z4464,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨(R Z1409 u92 92),(R (R Z5231 u23 23) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2337 45),Z5868,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3252,(R Z7429 u88 88),Z3252,Z3252⟩⟩,⟨⟨(R Z591 u16 16),(R Z4913 u78 78),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1770,Z5343,Z1770,Z1770⟩,⟨Z2575,Z6444,Z2575,Z2575⟩,⟨Z3547,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z904,Z5025,Z904,Z904⟩,⟨(R u118 Z1983 118),(R (R (R Z5531 u23 23) u27 27) u87 87),(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨(R u118 Z2773 118),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3831⟩⟩,⟨⟨⟨Z165,Z4242,Z165,Z165⟩,⟨(R Z1223 u23 23),(R Z5154 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2230 107),(R Z5705 u27 27),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3042 107),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u72 Z394 72),Z4556,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R (R u29 Z1489 29) u30 30),(R Z5251 u27 27),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6032,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3357,(R Z7459 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4934,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1847,Z5381,Z1847,Z1847⟩,⟨Z2646,(R Z6580 u30 30),Z2646,Z2646⟩,⟨Z3618,(R (R Z7733 u30 30) u92 92),Z3618,Z3618⟩⟩,⟨⟨(R Z959 u23 23),(R Z5058 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2032,(R (R Z5562 u23 23) u87 87),Z2032,Z2032⟩,⟨(R Z2809 u23 23),Z6935,(R Z2809 u23 23),(R Z2809 u23 23)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4082,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1000,(R Z5084 u78 78),Z1000,Z1000⟩,⟨(R Z2075 u8 8),(R Z5591 u27 27),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨(R (R Z2861 u54 54) u64 64),(R Z7001 u30 30),(R (R Z2861 u54 54) u64 64),(R (R Z2861 u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4372 u23 23) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1316,(R Z5186 u78 78),Z1316,Z1316⟩,⟨(R u107 Z2274 107),Z5773,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z7344 u16 16) u30 30),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z488,Z4640,Z488,Z488⟩,⟨(R (R Z1619 u87 87) u93 93),Z5285,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2509 113),Z6216,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3452,(R (R Z7560 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨Z758,(R (R Z4972 u23 23) u87 87),Z758,Z758⟩,⟨Z1880,Z5438,Z1880,Z1880⟩,⟨Z2673,Z6745,Z2673,Z2673⟩,⟨Z3690,(R Z7789 u30 30),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4132 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5108 u23 23) u78 78) u87 87),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2092,Z5643,Z2092,Z2092⟩,⟨Z2959,(R (R Z7162 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z270 u8 8),(R (R Z4418 u23 23) u87 87),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1353,Z5206,Z1353,Z1353⟩,⟨(R u109 Z2315 109),Z5814,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u118 Z3193 118),(R Z7399 u88 88),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨(R u107 Z551 107),Z4724,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z5327 u23 23) u87 87),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2531 49),(R Z6364 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3498,(R (R Z7611 u64 64) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R Z826 u78 78),(R Z4997 u27 27),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1939,(R (R Z5516 u23 23) u87 87),Z1939,Z1939⟩,⟨(R u113 Z2719 113),(R (R Z6819 u88 88) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4190,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u118 Z1130 118),(R (R Z5129 u27 27) u78 78),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u43 Z2214 43),(R Z5678 u27 27),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u106 Z2991 106),(R (R Z7228 u88 88) u92 92),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨(R u72 Z333 72),(R Z4480 u27 27),(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1424,(R Z5235 u27 27),Z1424,Z1424⟩,⟨(R u109 Z2357 109),(R Z5890 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3262 u128 128),(R Z7434 u92 92),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨Z602,(R Z4918 u78 78),Z602,Z602⟩,⟨(R u106 Z1775 106),Z5351,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2602 113),(R (R Z6460 u30 30) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3560,(R Z7673 u88 88),Z3560,Z3560⟩⟩,⟨⟨Z920,Z5034,Z920,Z920⟩,⟨(R u118 Z1989 118),(R (R Z5546 u23 23) u87 87),(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨(R u118 Z2777 118),(R (R Z6882 u64 64) u128 128),(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3860⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4252,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1227 u8 8),(R Z5158 u78 78),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u107 Z2238 107),Z5754,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3052,(R Z7294 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z4570,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1558,(R Z5256 u27 27),Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6064 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4939,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1856,Z5399,Z1856,Z1856⟩,⟨Z2653,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2653,Z2653⟩,⟨Z3635,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z3635,Z3635⟩⟩,⟨⟨(R Z983 u87 87),(R Z5063 u78 78),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z2044,(R (R Z5567 u23 23) u87 87),Z2044,Z2044⟩,⟨Z2818,Z6941,Z2818,Z2818⟩,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4052 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z989,(R Z5069 u78 78),Z989,Z989⟩,⟨Z2050,(R (R Z5578 u23 23) u87 87),Z2050,Z2050⟩,⟨Z2834,(R Z6962 u30 30),Z2834,Z2834⟩⟩,⟨⟨(R u72 Z180 72),Z4279,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1296,(R Z5165 u78 78),Z1296,Z1296⟩,⟨(R u43 Z2247 43),Z5760,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3075 u64 64),(R Z7304 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),Z4588,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5272,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R Z2484 u128 128),Z6096,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3388,(R (R Z7502 u88 88) u92 92),Z3388,Z3388⟩⟩,⟨⟨(R Z696 u30 30),Z4949,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1863,Z5414,Z1863,Z1863⟩,⟨Z2662,Z6680,Z2662,Z2662⟩,⟨Z3656,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4108,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1005,(R Z5093 u78 78),Z1005,Z1005⟩,⟨Z2081,(R Z5597 u27 27),Z2081,Z2081⟩,⟨(R u118 Z2878 118),(R (R Z7015 u64 64) u128 128),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z4388 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1327,(R Z5191 u78 78),Z1327,Z1327⟩,⟨(R u45 Z2299 45),Z5783,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3139 109),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u106 Z501 106),Z4666,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5295,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2514 113),(R Z6276 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3460,(R (R (R Z7577 u64 64) u88 88) u128 128),Z3460,Z3460⟩⟩,⟨⟨Z776,(R (R Z4978 u23 23) u87 87),Z776,Z776⟩,⟨Z1887,Z5474,Z1887,Z1887⟩,⟨Z2678,(R Z6781 u88 88),Z2678,Z2678⟩,⟨Z3738,(R (R Z7807 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4150 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (R Z5114 u23 23) u78 78) u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u106 Z2197 106),Z5651,(R u106 Z2197 106),(R u106 Z2197 106)⟩,⟨(R u106 Z2978 106),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R u72 Z277 72),Z4432,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R Z1359 u92 92),(R (R Z5222 u23 23) u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2326 109),Z5831,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3232 u64 64),(R Z7413 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z559,(R Z4904 u78 78),Z559,Z559⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5335 u23 23) u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2552 113),(R (R Z6400 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3517,(R (R Z7646 u88 88) u92 92),Z3517,Z3517⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5013,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1965,(R (R (R Z5522 u23 23) u27 27) u87 87),Z1965,Z1965⟩,⟨(R u118 Z2763 118),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4206 u27 27),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u118 Z1141 118),(R (R Z5136 u27 27) u78 78),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u43 Z2222 43),(R Z5686 u27 27),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3011 43),Z7246,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u72 Z381 72),(R Z4499 u27 27),(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1429,Z5243,Z1429,Z1429⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5992 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3325,(R Z7448 u92 92),Z3325,Z3325⟩⟩,⟨⟨Z613,Z4924,Z613,Z613⟩,⟨(R u107 Z1818 107),Z5373,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2613 113),(R Z6484 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3595,(R Z7695 u92 92),Z3595,Z3595⟩⟩,⟨⟨Z930,Z5050,Z930,Z930⟩,⟨Z2012,(R (R Z5554 u23 23) u87 87),Z2012,Z2012⟩,⟨(R u118 Z2782 118),Z6915,(R u118 Z2782 118),(R u118 Z2782 118)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4060,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R (R (R Z5074 u23 23) u78 78) u87 87),Z993,Z993⟩,⟨Z2055,(R (R Z5582 u23 23) u87 87),Z2055,Z2055⟩,⟨(R Z2838 u87 87),(R (R Z6972 u88 88) u92 92),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z187,Z4310,Z187,Z187⟩,⟨(R Z1305 u93 93),(R Z5170 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2251 43),Z5765,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7315 u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4608,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u29 Z1576 29),Z5276,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u49 Z2491 49),(R Z6136 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3432,(R (R (R Z7511 u64 64) u88 88) u128 128),Z3432,Z3432⟩⟩,⟨⟨(R Z747 u16 16),Z4963,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1869,(R (R (R Z5419 u23 23) u27 27) u87 87),Z1869,Z1869⟩,⟨Z2666,(R (R Z6708 u64 64) u128 128),Z2666,Z2666⟩,⟨Z3675,(R Z7774 u30 30),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1009,(R Z5099 u78 78),Z1009,Z1009⟩,⟨(R u72 Z2085 72),Z5612,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R u113 Z2924 113),Z7068,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4402 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1340,(R Z5196 u27 27),Z1340,Z1340⟩,⟨(R u45 Z2307 45),Z5787,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3158,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u43 Z519 43),Z4701,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5306,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2518 113),Z6296,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3467,(R (R Z7588 u30 30) u92 92),Z3467,Z3467⟩⟩,⟨⟨(R u72 Z811 72),Z4986,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u45 Z1892 45),Z5489,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2694 49),Z6790,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3759,(R (R Z7842 u64 64) u128 128),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4160 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R Z5119 u78 78),Z1095,Z1095⟩,⟨(R u106 (R Z2203 u105 105) 106),(R Z5665 u27 27),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R u106 Z2984 106),(R Z7192 u92 92),(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R Z298 u78 78),Z4452,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1404,(R (R Z5227 u23 23) u87 87),Z1404,Z1404⟩,⟨(R u45 Z2331 45),Z5863,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R Z7423 u88 88),Z3237,Z3237⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4909 u27 27) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1755 u42 42),(R (R Z5339 u23 23) u87 87),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2556 113),Z6424,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3525,(R (R Z7653 u30 30) u88 88),Z3525,Z3525⟩⟩,⟨⟨Z883,Z5018,Z883,Z883⟩,⟨(R u118 Z1979 118),(R (R (R Z5528 u23 23) u27 27) u87 87),(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u118 Z2770 118),(R Z6849 u30 30),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3828⟩⟩,⟨⟨⟨Z161,Z4224,Z161,Z161⟩,⟨Z1216,(R Z5150 u78 78),Z1216,Z1216⟩,⟨(R u107 Z2227 107),(R Z5701 u27 27),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3035 107),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u72 Z388 72),(R Z4510 u27 27),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1433,(R Z5248 u27 27),Z1433,Z1433⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6024,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3351,(R Z7454 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R Z617 u92 92),Z4929,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u107 Z1830 107),Z5378,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2626,(R Z6552 u92 92),Z2626,Z2626⟩,⟨Z3615,(R Z7703 u30 30),Z3615,Z3615⟩⟩,⟨⟨Z934,Z5055,Z934,Z934⟩,⟨Z2021,(R (R Z5558 u23 23) u87 87),Z2021,Z2021⟩,⟨(R u118 Z2786 118),(R (R Z6920 u16 16) u88 88),(R u118 Z2786 118),(R u118 Z2786 118)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4068 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z997,(R Z5079 u78 78),Z997,Z997⟩,⟨Z2063,(R (R Z5586 u23 23) u87 87),Z2063,Z2063⟩,⟨Z2847,(R (R (R Z6981 u64 64) u88 88) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z200 1),Z4352,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1310,(R Z5176 u78 78),Z1310,Z1310⟩,⟨(R u107 (R u106 Z2271 106) 107),Z5770,(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7331 u16 16) u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z471,Z4620,Z471,Z471⟩,⟨Z1605,Z5282,Z1605,Z1605⟩,⟨(R u113 Z2506 113),(R (R Z6168 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3437,(R Z7534 u30 30),Z3437,Z3437⟩⟩,⟨⟨Z752,(R (R Z4969 u23 23) u87 87),Z752,Z752⟩,⟨Z1877,(R (R Z5428 u23 23) u87 87),Z1877,Z1877⟩,⟨Z2670,Z6724,Z2670,Z2670⟩,⟨Z3684,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4126 u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1031,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1031,Z1031⟩,⟨Z2089,Z5616,Z2089,Z2089⟩,⟨(R Z2942 u105 105),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z267,(R (R Z4412 u23 23) u87 87),Z267,Z267⟩,⟨Z1350,Z5203,Z1350,Z1350⟩,⟨(R u45 Z2311 45),Z5808,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R (R Z3182 u30 30) u54 54) u64 64),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R (R Z3182 u30 30) u54 54) u64 64),(R (R (R Z3182 u30 30) u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z545 107),Z4712,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1672 u88 88) u92 92),Z5311,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2525 49),Z6332,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3493,(R Z7599 u30 30),Z3493,Z3493⟩⟩,⟨⟨(R u72 Z821 72),(R Z4992 u27 27),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u109 Z1925 109),(R (R Z5511 u23 23) u87 87),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6801,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4180 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1107,(R Z5125 u78 78),Z1107,Z1107⟩,⟨(R u43 Z2210 43),(R Z5670 u27 27),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u106 Z2988 106),Z7216,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R u72 Z328 72),Z4468,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1410 u92 92),(R (R Z5232 u23 23) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2338 45),Z5870,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3258 u128 128),(R Z7431 u88 88),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z592,(R Z4914 u78 78),Z592,Z592⟩,⟨(R u106 Z1771 106),Z5347,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u49 Z2576 49),(R (R Z6448 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3550,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3550,Z3550⟩⟩,⟨⟨Z905,Z5028,Z905,Z905⟩,⟨(R u118 Z1985 118),(R (R Z5542 u23 23) u87 87),(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨(R u118 Z2774 118),(R (R Z6862 u64 64) u128 128),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3854⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4246,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1224 u8 8) u23 23),(R Z5155 u78 78),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨(R u107 Z2235 107),(R Z5706 u27 27),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3044 107),(R (R Z7271 u64 64) u128 128),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u72 Z397 72),Z4558,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R (R u29 Z1490 29) u30 30),(R Z5253 u27 27),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨Z2435,Z6036,Z2435,Z2435⟩,⟨Z3359,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3359,Z3359⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4935,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1849,Z5382,Z1849,Z1849⟩,⟨Z2647,(R Z6581 u30 30),Z2647,Z2647⟩,⟨Z3619,(R (R Z7734 u30 30) u92 92),Z3619,Z3619⟩⟩,⟨⟨(R Z960 u27 27),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2038,(R (R Z5563 u23 23) u87 87),Z2038,Z2038⟩,⟨(R Z2810 u23 23),(R Z6936 u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4084,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1001,(R Z5086 u78 78),Z1001,Z1001⟩,⟨Z2076,(R Z5593 u27 27),Z2076,Z2076⟩,⟨(R Z2865 u64 64),(R Z7002 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4374 u23 23) u27 27) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1317,(R Z5187 u78 78),Z1317,Z1317⟩,⟨(R u107 Z2275 107),Z5779,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u45 Z3119 45),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u106 Z489 106),Z4642,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5288,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2510 113),(R Z6236 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3454,(R (R Z7565 u64 64) u128 128),Z3454,Z3454⟩⟩,⟨⟨Z772,(R (R Z4974 u23 23) u87 87),Z772,Z772⟩,⟨Z1882,Z5440,Z1882,Z1882⟩,⟨Z2674,(R (R Z6747 u64 64) u128 128),Z2674,Z2674⟩,⟨Z3696,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4134 u23 23) u78 78) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z5110 u23 23) u78 78) u87 87),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u72 Z2093 72),Z5645,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2961,Z7164,Z2961,Z2961⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4420 u23 23) u87 87),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R Z1354 u92 92),Z5207,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2316 109),Z5815,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u118 Z3202 118),(R Z7401 u92 92),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R u107 Z554 107),Z4726,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z5328 u23 23) u27 27) u87 87),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2532 49),Z6372,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3500,(R (R Z7633 u88 88) u92 92),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4999 u27 27),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1943,(R (R Z5517 u23 23) u87 87),Z1943,Z1943⟩,⟨(R u113 Z2720 113),(R (R Z6820 u30 30) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4194,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u118 Z1131 118),(R (R Z5130 u27 27) u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u43 Z2216 43),(R Z5679 u27 27),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u106 Z2992 106),(R (R Z7229 u30 30) u88 88),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨(R u72 Z335 72),(R Z4484 u27 27),(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1425,Z5238,Z1425,Z1425⟩,⟨(R u109 Z2358 109),Z5964,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3263,(R Z7435 u30 30),Z3263,Z3263⟩⟩,⟨⟨Z604,(R Z4919 u78 78),Z604,Z604⟩,⟨Z1780,(R Z5353 u27 27),Z1780,Z1780⟩,⟨(R u113 Z2603 113),(R Z6464 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3566,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3566,Z3566⟩⟩,⟨⟨Z921,Z5035,Z921,Z921⟩,⟨Z1991,(R (R Z5547 u23 23) u87 87),Z1991,Z1991⟩,⟨(R u118 Z2778 118),Z6886,(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3861⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R Z4260 u23 23) u87 87),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1254,(R Z5160 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2239 107),Z5756,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3056,(R (R Z7295 u16 16) u88 88),Z3056,Z3056⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),Z4572,(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1560,(R Z5257 u27 27),Z1560,Z1560⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6068 u30 30),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3378,(R (R Z7478 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R Z4940 u27 27),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1858,Z5408,Z1858,Z1858⟩,⟨Z2654,(R (R Z6628 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3639,(R (R (R Z7747 u64 64) u92 92) u128 128),Z3639,Z3639⟩⟩,⟨⟨(R Z984 u87 87),(R Z5064 u78 78),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z2046,(R (R Z5569 u23 23) u87 87),Z2046,Z2046⟩,⟨Z2819,Z6943,Z2819,Z2819⟩,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4054,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z990,(R Z5070 u78 78),Z990,Z990⟩,⟨Z2051,(R (R Z5579 u23 23) u87 87),Z2051,Z2051⟩,⟨(R Z2835 u87 87),Z6969,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u72 Z184 72),Z4294,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1301 u93 93),(R Z5167 u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u43 Z2248 43),Z5761,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R Z3077 u64 64),(R Z7305 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z437 65),Z4592,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5273,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2485 u128 128),(R (R Z6100 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3390,(R (R Z7503 u30 30) u88 88),Z3390,Z3390⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4951,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1864,Z5415,Z1864,Z1864⟩,⟨Z2663,Z6684,Z2663,Z2663⟩,⟨Z3660,(R Z7769 u30 30),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4112,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1006,(R Z5094 u78 78),Z1006,Z1006⟩,⟨(R u72 Z2082 72),Z5608,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7030 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4390 u23 23) u87 87),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1333 u30 30),(R Z5192 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u45 Z2300 45),Z5784,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u109 Z3143 109),(R (R Z7362 u16 16) u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u106 Z505 106),Z4694,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1625,Z5296,Z1625,Z1625⟩,⟨(R u113 Z2515 113),(R Z6281 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3462,(R Z7578 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u72 Z808 72),(R Z4979 u27 27),(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1888,Z5476,Z1888,Z1888⟩,⟨Z2679,(R Z6784 u30 30),Z2679,Z2679⟩,⟨Z3739,(R (R Z7816 u64 64) u128 128),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4152 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1091 u87 87),(R (R Z5115 u27 27) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u106 Z2200 106),Z5652,(R u106 Z2200 106),(R u106 Z2200 106)⟩,⟨Z2979,Z7189,Z2979,Z2979⟩⟩,⟨⟨(R u72 Z285 72),Z4436,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1397,(R (R (R Z5223 u23 23) u27 27) u87 87),Z1397,Z1397⟩,⟨(R u109 Z2327 109),Z5834,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R Z3234 u64 64),(R Z7414 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z565,(R Z4905 u78 78),Z565,Z565⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5336 u23 23) u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6404 u88 88),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,⟨Z3519,(R (R Z7647 u88 88) u92 92),Z3519,Z3519⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5014,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1968 u54 54),(R (R (R Z5523 u23 23) u27 27) u87 87),(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨(R u118 Z2764 118),(R (R Z6839 u30 30) u92 92),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4208 u27 27),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1142 u88 88),(R (R Z5137 u27 27) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2223 43),(R Z5692 u27 27),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3028 107),(R (R Z7247 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u72 Z383 72),(R Z4502 u27 27),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1430,Z5244,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5996 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3326,(R Z7451 u92 92),Z3326,Z3326⟩⟩,⟨⟨(R Z614 u92 92),(R Z4925 u27 27),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u107 Z1819 107),Z5374,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2614 113),(R Z6488 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3596,(R (R (R Z7696 u64 64) u92 92) u128 128),Z3596,Z3596⟩⟩,⟨⟨Z931,Z5051,Z931,Z931⟩,⟨Z2017,(R (R Z5555 u23 23) u87 87),Z2017,Z2017⟩,⟨(R u118 Z2783 118),(R (R Z6916 u64 64) u128 128),(R u118 Z2783 118),(R u118 Z2783 118)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4062,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z994,(R Z5075 u78 78),Z994,Z994⟩,⟨Z2057,(R (R Z5583 u23 23) u87 87),Z2057,Z2057⟩,⟨(R Z2839 u87 87),(R (R Z6973 u30 30) u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z191,Z4318,Z191,Z191⟩,⟨(R Z1306 u93 93),(R Z5171 u78 78),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2252 43),Z5766,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R Z455 u105 105),Z4612,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1582,Z5277,Z1582,Z1582⟩,⟨(R u49 Z2495 49),Z6144,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3433,(R (R Z7522 u30 30) u92 92),Z3433,Z3433⟩⟩,⟨⟨(R Z748 u16 16),Z4965,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1870,(R (R Z5421 u23 23) u87 87),Z1870,Z1870⟩,⟨Z2667,(R (R Z6712 u64 64) u128 128),Z2667,Z2667⟩,⟨Z3680,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4120,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R Z5101 u78 78),Z1018,Z1018⟩,⟨Z2086,Z5613,Z2086,Z2086⟩,⟨(R u113 Z2928 113),Z7075,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z244,(R (R Z4404 u23 23) u87 87),Z244,Z244⟩,⟨Z1341,Z5198,Z1341,Z1341⟩,⟨(R u45 Z2308 45),Z5788,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3179 u54 54) u64 64),(R (R (R Z7382 u16 16) u64 64) u128 128),(R (R Z3179 u54 54) u64 64),(R (R Z3179 u54 54) u64 64)⟩⟩,⟨⟨(R u43 Z525 43),Z4703,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5307,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2519 113),(R Z6304 u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3488,(R Z7595 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u72 Z812 72),Z4987,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u45 Z1899 45),Z5505,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2700 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3760,(R (R Z7847 u64 64) u128 128),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z87,(R Z4170 u78 78),Z87,Z87⟩,⟨Z1096,(R Z5122 u78 78),Z1096,Z1096⟩,⟨(R u106 (R Z2204 u105 105) 106),(R Z5667 u27 27),(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨Z2985,(R Z7193 u30 30),Z2985,Z2985⟩⟩,⟨⟨Z300,Z4456,Z300,Z300⟩,⟨(R Z1407 u92 92),(R (R Z5228 u23 23) u87 87),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2332 45),Z5866,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3248,(R (R Z7424 u88 88) u92 92),Z3248,Z3248⟩⟩,⟨⟨(R Z588 u16 16),(R Z4911 u78 78),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1756 u42 42),(R Z5340 u27 27),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2557 113),Z6428,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3545,(R (R Z7654 u30 30) u88 88),Z3545,Z3545⟩⟩,⟨⟨Z894,Z5019,Z894,Z894⟩,⟨(R u118 Z1981 118),(R (R (R Z5529 u23 23) u27 27) u87 87),(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u118 Z2771 118),(R Z6850 u30 30),(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3829⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4234,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1219,(R Z5152 u78 78),Z1219,Z1219⟩,⟨(R u107 Z2228 107),(R Z5703 u27 27),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3037 107),(R Z7257 u30 30),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4512 u27 27),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1437 u27 27),(R Z5249 u27 27),(R Z1437 u27 27),(R Z1437 u27 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6025 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3352,(R Z7455 u30 30),Z3352,Z3352⟩⟩,⟨⟨Z618,Z4932,Z618,Z618⟩,⟨Z1833,Z5379,Z1833,Z1833⟩,⟨Z2628,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2628,Z2628⟩,⟨Z3616,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3616,Z3616⟩⟩,⟨⟨(R (R Z957 u23 23) u27 27),Z5056,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2028,(R (R Z5559 u23 23) u87 87),Z2028,Z2028⟩,⟨Z2787,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2787,Z2787⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4072,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z998,(R Z5080 u78 78),Z998,Z998⟩,⟨Z2066,(R Z5588 u27 27),Z2066,Z2066⟩,⟨Z2850,(R (R Z6991 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u1 Z201 1),Z4366,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1311,(R Z5184 u78 78),Z1311,Z1311⟩,⟨(R u107 (R u106 Z2272 106) 107),Z5771,(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨Z3105,(R (R (R Z7334 u16 16) u30 30) u88 88),Z3105,Z3105⟩⟩,⟨⟨Z476,Z4624,Z476,Z476⟩,⟨Z1608,Z5283,Z1608,Z1608⟩,⟨(R u113 Z2507 113),Z6176,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3439,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3439,Z3439⟩⟩,⟨⟨Z753,(R (R Z4970 u23 23) u87 87),Z753,Z753⟩,⟨Z1878,(R (R Z5429 u23 23) u87 87),Z1878,Z1878⟩,⟨Z2671,Z6733,Z2671,Z2671⟩,⟨Z3686,(R Z7782 u30 30),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4128 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R (R Z5106 u23 23) u78 78) u87 87),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u72 Z2090 72),Z5629,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2946,Z7155,Z2946,Z2946⟩⟩,⟨⟨(R Z268 u8 8),(R (R Z4414 u23 23) u87 87),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1351,Z5204,Z1351,Z1351⟩,⟨(R u45 Z2312 45),Z5809,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R (R Z3184 u30 30) u54 54) u64 64),(R (R (R Z7396 u16 16) u64 64) u128 128),(R (R (R Z3184 u30 30) u54 54) u64 64),(R (R (R Z3184 u30 30) u54 54) u64 64)⟩⟩,⟨⟨(R u107 Z547 107),Z4716,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z5312,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2526 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,(R Z7600 u30 30),Z3495,Z3495⟩⟩,⟨⟨Z822,(R Z4993 u27 27),Z822,Z822⟩,⟨(R u109 Z1930 109),(R (R Z5513 u23 23) u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 (R u113 Z2714 113) 118),(R (R Z6805 u64 64) u128 128),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4184 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R Z5126 u78 78),Z1127,Z1127⟩,⟨(R u43 Z2212 43),(R Z5671 u27 27),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u106 Z2989 106),(R Z7217 u92 92),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨(R u72 Z330 72),(R Z4474 u27 27),(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1411 u92 92),(R (R Z5233 u23 23) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2339 45),Z5871,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3260 u128 128),(R Z7432 u88 88),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z593,(R Z4916 u78 78),Z593,Z593⟩,⟨(R u106 Z1772 106),Z5348,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u49 Z2579 49),(R Z6452 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3553,(R Z7667 u88 88),Z3553,Z3553⟩⟩,⟨⟨Z906,Z5031,Z906,Z906⟩,⟨(R u118 Z1986 118),(R (R Z5543 u23 23) u87 87),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R u118 Z2775 118),(R (R Z6873 u64 64) u128 128),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3858⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4248,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1225 u8 8) u23 23),(R Z5156 u78 78),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨(R u107 Z2236 107),(R Z5707 u27 27),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3045 107),(R (R Z7292 u64 64) u128 128),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4560,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u29 Z1492 29),(R Z5254 u27 27),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R Z2456 u64 64),Z6048,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3372,(R (R Z7467 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨(R u109 Z657 109),Z4936,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1850,Z5388,Z1850,Z1850⟩,⟨Z2648,(R Z6592 u30 30),Z2648,Z2648⟩,⟨Z3620,(R (R Z7736 u30 30) u92 92),Z3620,Z3620⟩⟩,⟨⟨Z970,(R Z5060 u78 78),Z970,Z970⟩,⟨Z2041,(R (R Z5564 u23 23) u87 87),Z2041,Z2041⟩,⟨Z2815,(R Z6937 u30 30),Z2815,Z2815⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4088,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1002,(R Z5087 u78 78),Z1002,Z1002⟩,⟨Z2078,(R Z5594 u27 27),Z2078,Z2078⟩,⟨(R u118 Z2867 118),(R Z7003 u30 30),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4376 u23 23) u27 27) u87 87),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1321,(R Z5188 u78 78),Z1321,Z1321⟩,⟨(R u107 Z2276 107),Z5780,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R (R Z7353 u16 16) u30 30) u92 92),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u106 Z495 106),Z4644,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R Z1621 u93 93),Z5290,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2511 113),(R Z6244 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3455,(R (R Z7568 u88 88) u92 92),Z3455,Z3455⟩⟩,⟨⟨Z773,(R (R Z4975 u23 23) u87 87),Z773,Z773⟩,⟨Z1884,Z5442,Z1884,Z1884⟩,⟨Z2675,(R (R Z6769 u16 16) u92 92),Z2675,Z2675⟩,⟨Z3716,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R (R Z5111 u23 23) u78 78) u87 87),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u72 Z2094 72),Z5646,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2973,(R (R Z7166 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z272,(R Z4422 u27 27),Z272,Z272⟩,⟨(R Z1355 u92 92),(R (R Z5208 u23 23) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2317 109),Z5816,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u118 Z3204 118),(R Z7402 u30 30),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R u107 Z556 107),Z4728,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5330 u23 23) u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z6376,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,⟨Z3501,(R (R Z7634 u30 30) u88 88),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5000 u27 27),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1947,(R (R Z5518 u23 23) u87 87),Z1947,Z1947⟩,⟨(R u113 Z2725 113),(R Z6823 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4196,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1138,(R (R Z5131 u27 27) u78 78),Z1138,Z1138⟩,⟨(R u43 Z2217 43),(R Z5682 u27 27),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2994,(R Z7236 u88 88),Z2994,Z2994⟩⟩,⟨⟨Z341,(R Z4494 u27 27),Z341,Z341⟩,⟨Z1426,Z5239,Z1426,Z1426⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5972,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3321,Z7442,Z3321,Z3321⟩⟩,⟨⟨Z606,(R Z4920 u78 78),Z606,Z606⟩,⟨Z1784,(R Z5358 u27 27),Z1784,Z1784⟩,⟨(R u113 Z2604 113),(R Z6468 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3581,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3581,Z3581⟩⟩,⟨⟨Z922,Z5041,Z922,Z922⟩,⟨Z1996,(R (R Z5548 u23 23) u87 87),Z1996,Z1996⟩,⟨(R u118 Z2779 118),Z6887,(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3862⟩⟩,⟨⟨⟨Z175,(R Z4268 u27 27),Z175,Z175⟩,⟨(R Z1278 u27 27),(R Z5161 u78 78),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2240 107),Z5757,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3067,(R (R Z7297 u16 16) u92 92),Z3067,Z3067⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),Z4578,(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1563,Z5268,Z1563,Z1563⟩,⟨(R (R Z2460 u16 16) u64 64),Z6076,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3382,(R (R Z7482 u64 64) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R Z693 u16 16),Z4942,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1859,Z5409,Z1859,Z1859⟩,⟨Z2659,(R (R Z6652 u64 64) u128 128),Z2659,Z2659⟩,⟨Z3641,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3641,Z3641⟩⟩,⟨⟨(R Z985 u87 87),(R Z5065 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z2047,(R (R Z5570 u23 23) u87 87),Z2047,Z2047⟩,⟨Z2821,Z6944,Z2821,Z2821⟩,Z3885⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35627 ok35627)

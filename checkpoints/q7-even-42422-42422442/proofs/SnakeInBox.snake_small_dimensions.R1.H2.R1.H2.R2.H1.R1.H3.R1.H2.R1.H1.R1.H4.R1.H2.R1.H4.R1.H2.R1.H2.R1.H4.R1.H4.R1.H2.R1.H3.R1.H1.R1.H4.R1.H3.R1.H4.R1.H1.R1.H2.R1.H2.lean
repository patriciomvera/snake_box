import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s9300 : Store4 := (node (node (node (node (node (lf 155653) (lf 69826572574799) (lf 155653) (lf 155653)) (node (lf 10551960982613777399830) (lf 3547567) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3825655849) (lf 10603528222) (lf 3825655849) (lf 3825655849)) (lf 1630359)) (node (node (lf 2617368583) (lf 66528306077753) (lf 2617368583) (lf 2617368583)) (node (lf 125355399856260) (lf 3252619) (lf 125355399856260) (lf 125355399856260)) (node (lf 17114325151) (lf 13422362688) (lf 17114325151) (lf 17114325151)) (lf 9224371956932425629850)) (node (node (lf 1225023082331226120) (lf 9445881518900173848766) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16040468651) (lf 107212987695134) (lf 16040468651) (lf 16040468651)) (node (lf 1646665) (lf 1015928) (lf 1646665) (lf 1646665)) (lf 1585320401457348696)) (node (node (lf 12282224791) (lf 3195173) (lf 12282224791) (lf 12282224791)) (node (lf 12282388627) (lf 116561319460928) (lf 12282388627) (lf 12282388627)) (node (lf 6510223433) (lf 8781587002582412951560) (lf 6510223433) (lf 6510223433)) (lf 15906676901))) (node (node (node (lf 1597573) (lf 17114718415) (lf 1597573) (lf 1597573)) (node (lf 1319070) (lf 3359067) (lf 1319070) (lf 1319070)) (node (lf 8120639529) (lf 10604216350) (lf 8120639529) (lf 8120639529)) (lf 8120901717)) (node (node (lf 4899282953) (lf 1024123) (lf 4899282953) (lf 4899282953)) (node (lf 10847144912192639614982) (lf 3506553) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1597507) (lf 1015872) (lf 1597507) (lf 1597507)) (lf 8389369941)) (node (node (lf 5704425477) (lf 3285391) (lf 5704425477) (lf 5704425477)) (node (lf 16040583345) (lf 13087244328) (lf 16040583345) (lf 16040583345)) (node (lf 5302231115) (lf 7674512142180183867400) (lf 5302231115) (lf 5302231115)) (lf 876647)) (node (node (lf 1261056277933621256) (lf 3162411) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1515669) (lf 13087244352) (lf 1515669) (lf 1515669)) (node (lf 1728659) (lf 855771899660582926) (lf 1728659) (lf 1728659)) (lf 1908841))) (node (node (node (lf 1089541) (lf 2007157) (lf 1089541) (lf 1089541)) (node (lf 417827) (lf 3440993) (lf 417827) (lf 417827)) (node (lf 1564735) (lf 13825065000) (lf 1564735) (lf 1564735)) (lf 8120901705)) (node (node (lf 1171471) (lf 139654823035114) (lf 1171471) (lf 1171471)) (node (lf 31339370061861) (lf 3416479) (lf 31339370061861) (lf 31339370061861)) (node (lf 1663171) (lf 13691224140) (lf 1663171) (lf 1663171)) (lf 778319)) (node (node (lf 1237015) (lf 3522833) (lf 1237015) (lf 1237015)) (node (lf 16040583339) (lf 107214598045750) (lf 16040583339) (lf 16040583339)) (node (lf 8781650092016033906830) (lf 7674611221371986198536) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1990851)) (node (node (lf 1269907) (lf 3195187) (lf 1269907) (lf 1269907)) (node (lf 31339772796967) (lf 113262784872526) (lf 31339772796967) (lf 31339772796967)) (lf 8117540287063797563540) (lf 131957033582792))) (node (node (node (lf 4630683653) (lf 13724918087124272316500) (lf 4630683653) (lf 4630683653)) (node (lf 1315073083908046852) (lf 3309923) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 35738356211743) (lf 1015848) (lf 35738356211743) (lf 35738356211743)) (lf 104576584825608356753915930)) (node (node (lf 13892837519) (lf 14093884496544902398014) (lf 13892837519) (lf 13892837519)) (node (lf 128654337392778) (lf 3506559) (lf 128654337392778) (lf 128654337392778)) (node (lf 117111747322053) (lf 14228095060) (lf 117111747322053) (lf 117111747322053)) (lf 2089183)) (node (node (lf 450583) (lf 3490073) (lf 450583) (lf 450583)) (node (lf 16040386703) (lf 107214598537270) (lf 16040386703) (lf 16040386703)) (node (lf 5436465225) (lf 7674701293364533772296) (lf 5436465225) (lf 5436465225)) (lf 7852564517)) (node (node (lf 1319053) (lf 3440961) (lf 1319053) (lf 1319053)) (node (lf 9076653869361651826838) (lf 1144030866671910996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 679959) (lf 7449960491)))) (node (node (node (node (lf 90119) (lf 69826438324303) (lf 90119) (lf 90119)) (node (lf 10551960982613777399822) (lf 3178821) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8120639543) (lf 109961766567966) (lf 8120639543) (lf 8120639543)) (lf 2023575)) (node (node (lf 335881) (lf 13872496543863466033208) (lf 335881) (lf 335881)) (node (lf 10846928731713944436742) (lf 3408249) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 175926223028280) (lf 14227767360) (lf 175926223028280) (lf 175926223028280)) (lf 6510321749)) (node (node (lf 3422724115) (lf 9408965512754617893054) (lf 3422724115) (lf 3422724115)) (node (lf 12819243175) (lf 13086752808) (lf 12819243175) (lf 12819243175)) (node (lf 99135164195684672269221896) (lf 17046683772) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1585320401457315920)) (node (node (lf 1261038683465875464) (lf 3227941) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1515699) (lf 13087014976) (lf 1515699) (lf 1515699)) (node (lf 132505178579145) (lf 9002947931467330224136) (lf 132505178579145) (lf 132505178579145)) (lf 15369543845))) (node (node (node (lf 1597575) (lf 132507057856689) (lf 1597575) (lf 1597575)) (node (lf 303139) (lf 3318163) (lf 303139) (lf 303139)) (node (lf 4228276267) (lf 12214255656) (lf 4228276267) (lf 4228276267)) (lf 6510288969)) (node (node (lf 9195012228) (lf 1040507) (lf 9195012228) (lf 9195012228)) (node (lf 15503646887) (lf 3187075) (lf 15503646887) (lf 15503646887)) (node (lf 565315) (lf 13422559304) (lf 565315) (lf 565315)) (lf 14832804045)) (node (node (lf 1243039678052057092) (lf 3293443) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12819194023) (lf 13423370312) (lf 12819194023) (lf 12819194023)) (node (lf 59928551661581) (lf 936836692550746120) (lf 59928551661581) (lf 59928551661581)) (lf 106994141370981130044981282)) (node (node (lf 253979) (lf 3195179) (lf 253979) (lf 253979)) (node (lf 2007225) (lf 139651063988288) (lf 2007225) (lf 2007225)) (lf 64327135043605) (lf 66527500738601))) (node (node (node (lf 1409392645) (lf 68727597867123) (lf 1409392645) (lf 1409392645)) (node (lf 1351843) (lf 3490145) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 14227767336) (lf 4362592311) (lf 4362592311)) (lf 729161)) (node (node (lf 5301854223) (lf 1711436586065756252) (lf 5301854223) (lf 5301854223)) (node (lf 57728185999397) (lf 3506557) (lf 57728185999397) (lf 57728185999397)) (node (lf 1613893) (lf 13825212494) (lf 1613893) (lf 1613893)) (lf 1040479)) (node (node (lf 188435) (lf 3178773) (lf 188435) (lf 188435)) (node (lf 16040419471) (lf 927848737836482614) (lf 16040419471) (lf 16040419471)) (node (lf 53331750412365) (lf 7674638242969750470664) (lf 53331750412365) (lf 53331750412365)) (lf 8929278100447367282850)) (node (node (lf 1319067) (lf 3227955) (lf 1319067) (lf 1319067)) (node (lf 34638441930791) (lf 113262784905294) (lf 34638441930791) (lf 34638441930791)) (lf 9003002018649834406036) (lf 131957033566408))) (node (node (node (lf 4630814725) (lf 8523817079) (lf 4630814725) (lf 4630814725)) (node (lf 1315106069458231330) (lf 3482023) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12819292319) (lf 17046683688) (lf 12819292319) (lf 12819292319)) (lf 2056413)) (node (node (lf 927828394254614662) (lf 141304358985975) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879669927) (lf 13086752803) (lf 11879669927) (lf 11879669927)) (node (lf 125907840311429) (lf 983136) (lf 125907840311429) (lf 125907840311429)) (lf 1826975)) (node (node (lf 2080563219) (lf 3522841) (lf 2080563219) (lf 2080563219)) (node (lf 16040583311) (lf 109964249595968) (lf 16040583311) (lf 16040583311)) (node (lf 6510223439) (lf 7674728314962298044424) (lf 6510223439) (lf 6510223439)) (lf 15906709733)) (node (node (lf 1810593) (lf 3473729) (lf 1810593) (lf 1810593)) (node (lf 9076653868811560468630) (lf 13087244384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 974871) (lf 15906726059)))) (node (node (node (node (lf 77978150488493595035746308) (lf 69826438291535) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191210140627843104918) (lf 3260741) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362543145) (lf 116558836432926) (lf 4362543145) (lf 4362543145)) (lf 9076798002143725928598)) (node (node (lf 598025) (lf 13872496543862660726840) (lf 598025) (lf 598025)) (node (lf 10847144912192706764834) (lf 3424633) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1441187619047669808) (lf 786496) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 6510321741)) (node (node (lf 7748434236364146507923) (lf 2105584) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879637135) (lf 116561319460904) (lf 11879637135) (lf 11879637135)) (node (lf 99135754527527676485877768) (lf 7674476113383164837896) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 843877)) (node (node (lf 1261056277933637652) (lf 3162407) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 1466533) (lf 131954482479168) (lf 1466533) (lf 1466533)) (node (lf 1745107) (lf 1153035862943596552) (lf 1745107) (lf 1745107)) (lf 7449927719))) (node (node (node (lf 1597579) (lf 141303419314353) (lf 1597579) (lf 1597579)) (node (lf 319523) (lf 3375457) (lf 319523) (lf 319523)) (node (lf 1414197357364789274) (lf 524328) (lf 1414197357364789274) (lf 1414197357364789274)) (lf 8120967257)) (node (node (lf 2885787659) (lf 17114816755) (lf 2885787659) (lf 2885787659)) (node (lf 26940786663461) (lf 3219847) (lf 26940786663461) (lf 26940786663461)) (node (lf 1614019) (lf 13422788680) (lf 1614019) (lf 1614019)) (lf 1810645)) (node (node (lf 1220755) (lf 3547567) (lf 1220755) (lf 1220755)) (node (lf 11476983951) (lf 1597536) (lf 11476983951) (lf 11476983951)) (node (lf 130305886822541) (lf 7674584199774221926408) (lf 130305886822541) (lf 130305886822541)) (lf 1892581)) (node (node (lf 221195) (lf 3244331) (lf 221195) (lf 221195)) (node (lf 1351829) (lf 954876383787122766) (lf 1351829) (lf 1351829)) (lf 134704470204565) (lf 66527500509225))) (node (node (node (lf 2483134469) (lf 66528306159701) (lf 2483134469) (lf 2483134469)) (node (lf 1368227) (lf 3514795) (lf 1368227) (lf 1368227)) (node (lf 4362592287) (lf 786472) (lf 4362592287) (lf 4362592287)) (lf 991321)) (node (node (lf 10671480971) (lf 1711436586065690716) (lf 10671480971) (lf 10671480971)) (node (lf 57728186064937) (lf 3359103) (lf 57728186064937) (lf 57728186064937)) (node (lf 97926681115941660810297348) (lf 13825441870) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 778271)) (node (node (lf 253975) (lf 3375385) (lf 253975) (lf 253975)) (node (lf 12819161231) (lf 954870335600754742) (lf 12819161231) (lf 12819161231)) (node (lf 5436465229) (lf 7674647250169005228040) (lf 5436465229) (lf 5436465229)) (lf 7315693605)) (node (node (lf 10805747853) (lf 3359035) (lf 10805747853) (lf 10805747853)) (node (lf 34638307680295) (lf 1144027568137027662) (lf 34638307680295) (lf 34638307680295)) (lf 9003002017000365523092) (lf 7315742795))) (node (node (node (lf 11074117765) (lf 8121147447) (lf 11074117765) (lf 11074117765)) (node (lf 10773348921001831055364) (lf 3178869) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17114325175) (lf 12214599734) (lf 17114325175) (lf 17114325175)) (lf 2056395)) (node (node (lf 3288457229) (lf 9445881521099733975230) (lf 3288457229) (lf 3288457229)) (node (lf 12819243179) (lf 13087522846) (lf 12819243179) (lf 12819243179)) (node (lf 8412670172895966150788) (lf 1015904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 12986944728738600517712)) (node (node (lf 3691241495) (lf 3359007) (lf 3691241495) (lf 3691241495)) (node (lf 4362477609) (lf 112163272884288) (lf 4362477609) (lf 4362477609)) (node (lf 7583965263) (lf 8560226073697495678984) (lf 7583965263) (lf 7583965263)) (lf 15638241445)) (node (node (lf 1302559) (lf 3506497) (lf 1302559) (lf 1302559)) (node (lf 4362543159) (lf 139651063988320) (lf 4362543159) (lf 4362543159)) (lf 1777815) (lf 132507057873101)))) (node (node (node (node (lf 1138821) (lf 17114734831) (lf 1138821) (lf 1138821)) (node (lf 8191210140077751713934) (lf 3424585) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8120705081) (lf 10603986974) (lf 8120705081) (lf 8120705081)) (lf 6510288981)) (node (node (lf 4899282953) (lf 8523849851) (lf 4899282953) (lf 4899282953)) (node (lf 10847144904496058220550) (lf 3449251) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 175926222979120) (lf 983104) (lf 175926222979120) (lf 175926222979120)) (lf 8389402717)) (node (node (lf 1220629) (lf 3187075) (lf 1220629) (lf 1220629)) (node (lf 12819243151) (lf 13087014952) (lf 12819243151) (lf 12819243151)) (node (lf 8560262138234951729288) (lf 7674485120582419595272) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 876645)) (node (node (lf 1261056277933637640) (lf 3211559) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 1515685) (lf 13087211584) (lf 1515685) (lf 1515685)) (node (lf 1728707) (lf 828750301896310798) (lf 1728707) (lf 1728707)) (lf 15638257831))) (node (node (node (lf 7158066364012550996100) (lf 7852679219) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 352291) (lf 3408225) (lf 352291) (lf 352291)) (node (lf 1414197357364723738) (lf 13422362664) (lf 1414197357364723738) (lf 1414197357364723738)) (lf 794713)) (node (node (lf 2885804043) (lf 17114816747) (lf 2885804043) (lf 2885804043)) (node (lf 31338833174565) (lf 3391869) (lf 31338833174565) (lf 31338833174565)) (node (lf 1630403) (lf 13690994764) (lf 1630403) (lf 1630403)) (lf 794719)) (node (node (lf 1745045) (lf 3457297) (lf 1745045) (lf 1745045)) (node (lf 12819193999) (lf 1597560) (lf 12819193999) (lf 12819193999)) (node (lf 8707854107422429315212) (lf 7674593206973476683784) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1925315)) (node (node (lf 1302683) (lf 3162419) (lf 1302683) (lf 1302683)) (node (lf 2007205) (lf 113262784675918) (lf 2007205) (lf 2007205)) (lf 9003002018649834406084) (lf 131957033582820))) (node (node (node (lf 2483200005) (lf 68727597867093) (lf 2483200005) (lf 2483200005)) (node (lf 1466531) (lf 3539297) (lf 1466531) (lf 1466531)) (node (lf 8523358271) (lf 983080) (lf 8523358271) (lf 8523358271)) (lf 14564368585)) (node (node (lf 10671480967) (lf 14093884496544902529118) (lf 10671480967) (lf 10671480967)) (node (lf 1342130965958639626) (lf 3383707) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 97926681115943859833552900) (lf 14227865684) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1827023)) (node (node (lf 188423) (lf 3424537) (lf 188423) (lf 188423)) (node (lf 16040583335) (lf 107214598307894) (lf 16040583335) (lf 16040583335)) (node (lf 53331750412361) (lf 7674674271766769500168) (lf 53331750412361) (lf 53331750412361)) (lf 7852564549)) (node (node (lf 1319061) (lf 3375425) (lf 1319061) (lf 1319061)) (node (lf 105015777091735) (lf 116561319559252) (lf 105015777091735) (lf 105015777091735)) (lf 729111) (lf 7315742763))) (node (node (node (lf 13221798021) (lf 17114783927) (lf 13221798021) (lf 13221798021)) (node (lf 1315106069256880132) (lf 3277173) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 140200551833759) (lf 12214829110) (lf 140200551833759) (lf 140200551833759)) (lf 2056347)) (node (node (lf 5436219401) (lf 9445881521099197104318) (lf 5436219401) (lf 5436219401)) (node (lf 11879669903) (lf 107212987432990) (lf 11879669903) (lf 11879669903)) (node (lf 5302198343) (lf 17046683744) (lf 5302198343) (lf 5302198343)) (lf 12986944728738600517712)) (node (node (lf 12282159251) (lf 3178789) (lf 12282159251) (lf 12282159251)) (node (lf 11289920813158002606098) (lf 113262784528448) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6510223437) (lf 8707800026287440527368) (lf 6510223437) (lf 6510223437)) (lf 16443613413)) (node (node (lf 10551960965571011592206) (lf 3522881) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 66524816023607) (lf 139651063988348) (lf 66524816023607) (lf 66524816023607)) (lf 2023623) (lf 132507057823949)))))
set_option maxRecDepth 524288 in
private def p9300 : Prog := (q (q (ReplayFast.packedGroup 6 0x24e0498066814f06cc11580ba813b06d405a409382f60892002c0050516092a03dc02300cd01a6140825080c701a40bb806280ef059404e401382ca004a013c1ed0322009c09f8159028901ce05382ae8037045402a8123003600b2003c195000d012e0d9804a802b0c5c18a818d035e024c18680a9063606e403d807300ee0c640d381c1051e0a4c14882b1052a0a9c157827d050e00741088217062605940b9817502fa065c099830f020e048c08881150602021c01c8161004a0052054c317062a0c340c6821b0632045c05440b3840e0912054c1af034e089c054408180aa0202003c065000e088a053c2b10545024e1868317062a06bc0c68319034e070414682b704ba0ad404980b300c206ec053836a8177086c08b804a816b020400d8124814f02cc18b8111023e0c6c10d80a6804306bc0c681a7004101760b281e280870464021805c81670c2c18b830d01fe0c540d7818d0632069c0e08293052a09f4058c1130245010e021825c815f0a0413f40ad804a019a054c239011a0702053c22b0471024e0498300814b0a44051c2a704ad005e00b82b4814308bc11681d2813f05940b9409d827205ba02ec05d0059026e0b2816e81330a54149409380aa00b2046c28d01170adc15a4075831e0702025c239056a010e15b8277024500f615882ae805b06d408a806b0101008611981c106de0aba00ec2290465006e12e8017856e09da00ac311027e050a009c1ab027205c2008c107032a019a003c2a900070a5412c4001802a0d64001835502160d4400380cd0002029c1b88352800f00541ac800306aa042c1a8800106a6001c1a6808b069e03d40568011068e034c1b081e500260292008c00106a6001c1a6834f015a000c1aa801506b203d404580210026028a000c01506b2000c1aa8007069a022c008836303b2083c0858351017e02ec0608347069e0d8401080f503ca02a4132826705560ab412f827101be0004021809d069202bc0748356802300541ac800306aa005c156826102160d4405d834f01d60d5c003834d015e004200bc267003a00541ac800306aa012c0858350802b005c00a8350802f006c003834d017a032c1a980ad069d005600d8007069a022c00a82a104da01d41a980ad069e035c06a809a802b00b41318007069a022c04f8017002900b600d8007069a07641b1802d06a602c400e402d8036001c1a680c3069e02bc00ec0eb06ad006e003834d0116006c1a780cb01ae03541a88361068e026413682a104c6004200dc01d06a2001c1a680110036097c1a382ab01b6039200ec00306aa03441b081e5011a004e06282648007001c1a6808b01c60d5c00983530162028412f82ab04ca00b41a7800306b200f41a880cf003a0d1a01ec00306b200b41a780a104be0aac0718357000e0d340098353016202d400d81cc800700b41a780a104be0aac134826501c60d5c003834d00260d4c058808b01e6024c05280a306a20724001402d8142097c1558269000e0d3400983530116029c1a2803d068e0364066836106a207e401640a780f20d2a050c0e306ae001c1a6801306a602c4008407581920284003834d0116031c03a402d805a02da009c0e701c60d5c003834d015e0d3c059835d014e004c1af40e781c60d5c1868107062d0316155825f0021004e10581db0025029e003834d03aa038c1ab808b015e0d3c062834701760d440fb802f016e09b41508263013e0dcc00a407580ea0d1a04dc361068e02660fc80748023001c1a6808b0021006e010808b0132029c0e281c90136006c03a40998116099413382ab055a097c135809b038e01d2008c09b01ce02640ea836300220d7a03ac02f016d012e003834d017602f41a78359015e024a00dc13504bd005600a8075069100460ef8007069a004400d8017002a0d6c1a48345025a05b402540e78116076404d40e586c202d60f281f9016902e60cb8184816b023c1328269014e000e00180b6814307e41b0401d812600841ac801d014d023604680a5014e03d40108359019e0d1a00ec1e50039024e04680f3014a028c0f2802106c2034c1a3404b829a04f200fc067049a096a00ec0d106c1006613982a104d9004e0f381ee800f03bc1b1801906a6024c0738357000e007405081dd06ba02d41108316800f039c1ab80e506aa03b41a480ef06c6024c1a28013003e0d6c09581d702d6083409b804b02960d7c0f081fb0142001c05c404b868a007c1ad80ef06c603b41a4801302d603941aa804306a2012c01680ed069203941aa804301de0d8c107809101ce0d5c134826f016e037c0a081f901e20d641b080d7069d0836021820f01220a0c1428247049209bc14f80df020608620e6c36101b60d1a00cc01906ea00640e6814182160502025c24704a6012a0e6c0bb06a1006600c80ef06c500661a78019028303941aa4135855609a200cc08d01da0d2407383570086083c07880df04de091c141829d003e0d6c09581d7003205ac10c8135044205041ae8365041a07321bac0c306b101d61a280750695078e0cb81ad02e5007e049801f03c602821b9c1d5002e027a1b8c345007a0d1a0f9c2b704b907c615282a704f107360f981cd03e10dbe158828e86db019c12ac25d056e09520d1c1950206088a0c3c1af030e068c0e0436b80de02120afc1a5035e057c0dec18f0379) (ReplayFast.packedGroup 6 0x841488211042e03540518305009e01740148302800b006c1834001823e0184041801100020364006400180de000c0008121043e0184021806f005a01140428011000a08b403c80ab0012028409d8012801703440058014803b089c08b804a8027066c06f401180c2047c10f80130021005e09181f100fd004e07180fa8023087c08f8076801f03f40548096801b091404a400b820a049a004c1fd00cd0016030811b001d000e09082090072016c056823b0139000600580130002002416780050006018403781bb031a04bc0ad80b7009a0a3c14b803d015e003410f811f014a020c0188017034e004200bc18d016e0a5c03480d101ce0b22008c10701de049c06e82c4801b059c17f809b034e03bc0d682f88017027c000400380120014005819705ee0004167810705f606a400e80ef02f60acc001807b058d002e00082cf020e004c006800b002e0bf40dc821f0022033c160808900760454019836701ee0da200bc01701ba0b1a002c2cf0012000400282d7020e007a00ec01d01dd007e0ca82fb043a04b4059827901aa03040178211004a0bda002c2cf0002004c0c6801f02b602dc147803d05b208a40d380ef046608440024025832e019200fc0b304fa02640ad8080803b01cc017400980120b2a002c12d000a0b52004c013059a055c0c580b705220b3c05a802700290016027807080030b9c00982e3003e0bac00e821b045606340ad82c3057604b40948009025e002c01581090046020414682910116035405a80a301b6088c112802700f6018c102820303d207ac16d817900ae014c000814702c6065c16e82e1006a0854024806d0009007e17382e3031a004c0ad802503760b0c097801f019a0a4406a80b5004e0b6c0848093006e01440bd82d1043e0294174802f05c1009616182e700260afc0198195021200fa00fc1a705d1007600982e502ba0b9c175822b0402017c15c809901020b8a009c2df00260bd417982ef034e0234178401385be0bc408382ef031e04b417981a7011e0a3c14b803d015e02c400e82d30422085c01682ed03360152008c1bb00c2033a003c33d031e001c18f8075002a04141a0801100fa018403780a70176021c01880d10046024419a815b01ca02da008c3410612004403a400786820cf402c8025065a007c19c8007032e0cc40af8291035a004a00fc33d0206016400f40b9842e00bc05c82a2812b047c076406b812a0caa01fc02300d600fa05dc343023e0c2205cc03d017502ce07f80b080b7030c02d40ad824200e4062819d033e031c0c08086810b01bc042409f859e006c15e408d831a023405c409182360242025c21b020e012a04ec0bd0189019e0ff81d2806b054c03380350519025e07e80ea812b064c056409180c200e4041c06f010d01360268081831a02da03fc195020e088a01ac1b1034a00d2009c1030025001e081800680b7038405f402980520052026c0cb05190116026804480ab013c0644043812e025407d403f80aa0db403f402f831203a2008c107022a063402a8081002202740f9828d007e02da00cc043003100b610f811d016500660c6808f051e00f414680d303e6069c03581150452007404f802d021e020c0868235042607d402d802f00320242077c2170039035e0c6808e817706a400e408f834e02ea00cc019011d010606b80408183087407f8222808703fc02140b3818202cc062401b820e006a04dc1d1039e04c404d40ed843e02fa038c1ad01910116038804481a3037400a409d80d6045404e4017822e005c05c4011822a015404082550021033e09781670309032e04580b880f7065403d408580c2021205cc22b022e0342052c1650171027e0f981b5045200b40358179019d026e11881a080ef018407c4067834a0332012c18f02c2009405b80a500cd01960d6809a802703540518064800f065c03b80130422011c0034065832a032c04f8064800f087400340c3833a030a075c05900c9001e02c800681d3085c11140e78046010203dc10900f5039614b8069008102f60c180868127008c0848092803f007c0118014806f008c05e40358292033a007c087006a00dc00740e182fe031a042c11f0109037e0ce814e80bf086c06d404580be0112040c06b0101034610d80e4813f084404f406780b2040c033408d811a02ea022c0e10089001600280d0817b040405e4083836a020a05bc1af0385024604880de811f023c05b40e5836608e203fc1b500fd036e0d9823681af0a6c12740d5854e0a92067c2b7019d034e15b827481a30a640e540cf85120662066c1af037d01de0cb81ab00ed032e10e81a2808b05a402240c982ca05d2063c1b702a103160dc8242818706e411f408583760212060c1b9047902fe0dc8240810f06ec04340bd80b2024e0c781af00ce02940de401f831e061c00f829680eb00541938325012602f41908329034e01d205ec19706460c9c1928015017a0ca2049c015064e0c9419481a7017a0c8c0b280bf002a04240c781af03820a4c1488295054e0aa412b8092817b063c0c3829305220a5415382a904ae02f205fc1ad0422013c0b940bd8212085c049c22302f601ea03ac1af00ea0a4c1488295054e0aa412b8029832a042401481ed012502ee0d781c0810306d40404017802e049204fc047013d02d615382868153095c15382790245)) (q (ReplayFast.packedGroup 2 0x1d40038003831e023c14b80af001500060008005000d000600380750012048403780030666003418e80610002020c068800b002a0cbc018827b00460554020400d832a041c10e811300b202c405c800f002e09e419b80470422028c02e806a8013001c06b8297015e002c03a400580ea001400c822901ae) (ReplayFast.packedGroup 1 0x7000a0004001833e800b000c03a801d0675000e001807480030014000833a800b)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9300 : (runProg 5 (evenMask 217) (s9300,get4 s9300 0) p9300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h29 h64 h76 h78 h84 h87 h90 h94 h112 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s9300 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z2795,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),Z3620,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u12 Z1421 12),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u12 Z1421 12),(R u12 Z1421 12)⟩,(R u107 Z2239 107)⟩,⟨⟨(R u1 Z100 1),Z3067,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z932 u84 84) u86 86),Z3854,(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u87 Z1618 87),(R (R (R Z5464 u22 22) u86 86) u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u109 Z2328 109)⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3262,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u87 Z1178 87),(R Z4236 u112 112),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1837,(R (R (R (R Z5506 u22 22) u86 86) u124 124) u126 126),Z1837,Z1837⟩,(R (R Z2458 u16 16) u64 64)⟩,⟨⟨(R u107 Z557 107),Z3489,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u90 Z1283 90),(R Z4568 u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2067 8),Z6871,(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R u113 Z2555 113)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u87 Z2833 87),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z828 u72 72) u76 76) u96 96) u112 112),Z3733,(R (R (R (R Z828 u72 72) u76 76) u96 96) u112 112),(R (R (R (R Z828 u72 72) u76 76) u96 96) u112 112)⟩,⟨(R u12 Z1433 12),(R (R (R Z5220 u22 22) u86 86) u126 126),(R u12 Z1433 12),(R u12 Z1433 12)⟩,(R u43 Z2245 43)⟩,⟨⟨(R u12 Z161 12),(R u45 (R u29 Z3115 29) 45),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z962 u23 23),Z3863,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1678,(R (R (R (R Z5471 u22 22) u86 86) u96 96) u126 126),Z1678,Z1678⟩,(R u45 Z2335 45)⟩,⟨⟨(R u12 Z474 12),Z3324,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R u87 Z1183 87),(R (R Z4308 u84 84) u126 126),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u45 Z1892 45),Z6758,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u49 Z2495 49)⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3517,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R (R Z4584 u96 96) u126 126),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7060 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2628⟩⟩,⟨⟨⟨Z35,Z2946,Z35,Z35⟩,⟨(R u49 (R u1 Z850 1) 49),Z3760,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1572,(R (R (R Z5320 u22 22) u84 84) u86 86),Z1572,Z1572⟩,(R u43 Z2250 43)⟩,⟨⟨Z300,(R (R Z3153 u93 93) u126 126),Z300,Z300⟩,⟨Z1000,Z3875,Z1000,Z1000⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5486 u22 22) u86 86) u126 126),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u45 (R u43 Z2393 43) 45)⟩,⟨⟨Z512,Z3399,Z512,Z512⟩,⟨(R u87 Z1189 87),(R Z4476 u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2048,Z6812,Z2048,Z2048⟩,(R u113 Z2518 113)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3555,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1362,(R Z4664 u124 124),Z1362,Z1362⟩,Z2203,(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z2970 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z904 u22 22) u26 26),Z3773,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨Z1578,(R (R (R (R Z5325 u22 22) u84 84) u86 86) u126 126),Z1578,Z1578⟩,(R u45 Z2312 45)⟩,⟨⟨(R u87 Z346 87),(R Z3234 u64 64),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1093 u86 86) u93 93),Z3885,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1768,(R (R (R Z5497 u22 22) u86 86) u126 126),Z1768,Z1768⟩,(R u109 (R u107 Z2420 107) 109)⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z3437,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u87 Z1193 87),(R Z4508 u126 126),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2056 8),Z6857,(R u8 Z2056 8),(R u8 Z2056 8)⟩,(R u49 Z2531 49)⟩,⟨⟨(R u94 (R u78 Z711 78) 94),Z3616,(R u94 (R u78 Z711 78) 94),(R u94 (R u78 Z711 78) 94)⟩,⟨Z1411,Z4692,Z1411,Z1411⟩,(R u43 Z2218 43),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2801,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z748 u16 16),Z3632,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u12 Z1423 12),(R (R Z5213 u22 22) u86 86),(R u12 Z1423 12),(R u12 Z1423 12)⟩,(R u107 Z2240 107)⟩,⟨⟨(R u12 (R u8 Z158 8) 12),(R Z3075 u64 64),(R u12 (R u8 Z158 8) 12),(R u12 (R u8 Z158 8) 12)⟩,⟨(R Z957 u23 23),Z3859,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5467 u22 22) u86 86) u96 96),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u45 Z2330 45)⟩,⟨⟨(R u1 Z414 1),Z3263,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u87 Z1179 87),(R (R Z4276 u84 84) u96 96),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1859,(R (R (R Z5508 u22 22) u86 86) u126 126),Z1859,Z1859⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3491,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R Z4572 u96 96) u112 112),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z2087,Z6872,Z2087,Z2087⟩,(R u113 Z2558 113)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2879,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3756,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1477 29),(R (R (R Z5315 u22 22) u84 84) u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u43 Z2247 43)⟩,⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R u45 (R u29 Z3121 29) 45),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u87 Z980 87),Z3866,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5476 u22 22) u86 86) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u109 Z2360 109)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3325,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u87 Z1185 87),(R (R Z4336 u22 22) u86 86),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1962,(R Z6773 u16 16),Z1962,Z1962⟩,(R u49 Z2505 49)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3519,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z4588 u96 96),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,Z2175,Z2643⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2947,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3762,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1573 29),(R (R (R Z5321 u22 22) u84 84) u86 86),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u43 (R u12 Z2251 12) 43)⟩,⟨⟨(R u8 Z309 8),(R (R Z3181 u30 30) u64 64),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1004,Z3878,Z1004,Z1004⟩,⟨Z1731,(R (R (R Z5489 u22 22) u86 86) u112 112),Z1731,Z1731⟩,(R u45 (R u43 Z2394 43) 45)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z3412,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u87 Z1190 87),Z4488,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2051,Z6823,Z2051,Z2051⟩,(R u113 Z2521 113)⟩,⟨⟨(R u94 (R u78 Z700 78) 94),Z3557,(R u94 (R u78 Z700 78) 94),(R u94 (R u78 Z700 78) 94)⟩,⟨Z1365,(R Z4668 u126 126),Z1365,Z1365⟩,Z2204,(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u43 Z3005 43),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z905 u22 22) u26 26),Z3830,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u87 Z1615 87),(R (R (R Z5326 u22 22) u84 84) u86 86),(R u87 Z1615 87),(R u87 Z1615 87)⟩,(R u109 Z2316 109)⟩,⟨⟨(R Z348 u72 72),Z3238,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u87 Z1175 87),(R Z3934 u96 96),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1776,(R (R (R (R Z5500 u22 22) u86 86) u112 112) u124 124),Z1776,Z1776⟩,(R u109 (R u107 Z2421 107) 109)⟩,⟨⟨(R u43 Z525 43),Z3439,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1194 87),(R Z4556 u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2058 8),Z6863,(R u8 Z2058 8),(R u8 Z2058 8)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u94 (R u78 Z713 78) 94),Z3617,(R u94 (R u78 Z713 78) 94),(R u94 (R u78 Z713 78) 94)⟩,⟨Z1412,(R (R Z4704 u112 112) u126 126),Z1412,Z1412⟩,(R u43 Z2224 43),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2804,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z773,Z3637,Z773,Z773⟩,⟨(R u12 Z1430 12),(R (R Z5216 u22 22) u86 86),(R u12 Z1430 12),(R u12 Z1430 12)⟩,(R u107 Z2241 107)⟩,⟨⟨(R u12 (R u8 Z159 8) 12),(R Z3077 u64 64),(R u12 (R u8 Z159 8) 12),(R u12 (R u8 Z159 8) 12)⟩,⟨(R Z958 u23 23),Z3860,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R (R Z5468 u22 22) u86 86) u96 96) u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u45 Z2331 45)⟩,⟨⟨Z455,(R (R (R (R Z3316 u96 96) u112 112) u124 124) u126 126),Z455,Z455⟩,⟨(R u87 Z1180 87),(R Z4292 u84 84),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1862,Z6725,Z1862,Z1862⟩,(R u49 Z2490 49)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3498,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z4576 u96 96),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6873 u64 64),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u49 Z2588 49)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2884,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z3758,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R u29 Z1489 29) u30 30),(R (R (R (R Z5317 u22 22) u84 84) u86 86) u96 96),(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,(R u43 Z2248 43)⟩,⟨⟨(R u1 Z200 1),(R u109 Z3143 109),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z990,Z3868,Z990,Z990⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5479 u22 22) u86 86) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u109 (R u78 Z2362 78) 109)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3339,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u87 Z1186 87),(R (R (R Z4352 u22 22) u86 86) u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1988,Z6787,Z1988,Z1988⟩,(R u113 Z2506 113)⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3521,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u94 (R u90 Z1350 90) 94),Z4652,(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,Z2201,Z2648⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2949,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3763,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1575 29),(R (R (R (R Z5322 u22 22) u84 84) u86 86) u112 112),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u43 (R u12 Z2252 12) 43)⟩,⟨⟨(R u87 Z340 87),(R (R Z3182 u30 30) u64 64),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1007,Z3880,Z1007,Z1007⟩,⟨Z1755,(R (R (R Z5492 u22 22) u86 86) u126 126),Z1755,Z1755⟩,(R u45 (R u43 Z2395 43) 45)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3432,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u87 Z1191 87),Z4492,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2053 8),Z6833,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u49 Z2529 49)⟩,⟨⟨(R u78 Z708 78),Z3589,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1371,Z4672,Z1371,Z1371⟩,Z2206,(R u49 Z2687 49)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u43 Z3009 43),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z907 u26 26),Z3842,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u87 Z1616 87),(R (R (R Z5449 u22 22) u86 86) u112 112),(R u87 Z1616 87),(R u87 Z1616 87)⟩,(R u109 Z2325 109)⟩,⟨⟨(R u8 Z356 8),Z3260,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u87 Z1176 87),(R (R Z4196 u22 22) u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1782,(R (R (R (R Z5501 u22 22) u86 86) u112 112) u126 126),Z1782,Z1782⟩,(R Z2456 u64 64)⟩,⟨⟨(R u43 Z531 43),Z3460,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u8 Z1218 8),(R Z4560 u96 96),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u8 Z2059 8),Z6869,(R u8 Z2059 8),(R u8 Z2059 8)⟩,(R u113 Z2552 113)⟩,⟨⟨Z724,Z3618,Z724,Z724⟩,⟨(R u12 Z1419 12),(R Z4708 u112 112),(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R u107 Z2230 107),Z2763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u87 Z2822 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z776,Z3654,Z776,Z776⟩,⟨(R u12 Z1432 12),(R (R (R Z5217 u22 22) u86 86) u112 112),(R u12 Z1432 12),(R u12 Z1432 12)⟩,(R u43 Z2243 43)⟩,⟨⟨(R u8 Z160 8),(R u45 Z3108 45),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R Z959 u23 23),Z3861,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R (R Z5470 u22 22) u86 86) u96 96) u124 124),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u45 Z2332 45)⟩,⟨⟨Z459,Z3318,Z459,Z459⟩,⟨(R u87 Z1182 87),(R (R Z4296 u84 84) u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1887,Z6742,Z1887,Z1887⟩,(R u49 Z2491 49)⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3500,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R (R Z4580 u96 96) u124 124),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7058 u16 16),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2605 113)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u49 Z2902 49),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z3759,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R u29 Z1490 29) u30 30),(R (R (R Z5318 u22 22) u84 84) u86 86),(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,(R u43 (R u12 Z2249 12) 43)⟩,⟨⟨(R u1 Z206 1),(R u109 Z3145 109),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z991,Z3874,Z991,Z991⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5483 u22 22) u86 86) u112 112),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u45 (R u43 Z2383 43) 45)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3395,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u87 Z1188 87),(R (R (R Z4360 u22 22) u86 86) u124 124),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1994,Z6800,Z1994,Z1994⟩,(R u113 Z2516 113)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3553,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R Z4656 u112 112),(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,Z2202,(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2958,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3764,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1576 29),(R (R (R (R Z5324 u22 22) u84 84) u86 86) u124 124),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u107 Z2270 107)⟩,⟨⟨(R u87 Z343 87),(R Z3232 u64 64),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1065 u22 22) u23 23),Z3881,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1756,(R (R (R Z5494 u22 22) u86 86) u112 112),Z1756,Z1756⟩,(R u109 (R u107 Z2419 107) 109)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z3434,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨(R u87 Z1192 87),(R Z4496 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2054,Z6842,Z2054,Z2054⟩,(R u49 Z2530 49)⟩,⟨⟨(R u94 (R u78 Z709 78) 94),Z3614,(R u94 (R u78 Z709 78) 94),(R u94 (R u78 Z709 78) 94)⟩,⟨Z1392,(R Z4676 u112 112),Z1392,Z1392⟩,(R u43 Z2214 43),(R u49 Z2688 49)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u107 Z3044 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z908 u22 22) u26 26),Z3847,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1617,(R (R (R Z5452 u22 22) u86 86) u126 126),Z1617,Z1617⟩,(R u109 Z2327 109)⟩,⟨⟨(R u8 Z372 8),Z3261,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u87 Z1177 87),(R Z4216 u96 96),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u43 Z1789 43),(R (R (R Z5502 u22 22) u86 86) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R Z2457 u16 16)⟩,⟨⟨(R u107 Z554 107),Z3488,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1278 u26 26),(R Z4564 u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u8 Z2064 8),Z6870,(R u8 Z2064 8),(R u8 Z2064 8)⟩,(R u113 Z2553 113)⟩,⟨⟨(R Z746 u16 16),Z3619,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1420,(R Z4732 u126 126),Z1420,Z1420⟩,(R u107 Z2238 107),Z2772⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9300 ok9300)

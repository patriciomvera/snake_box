import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s34575 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205113) (lf 8175856285416508) (lf 3589)) (node (lf 6587435529) (lf 8459662894612504) (lf 6587435529) (lf 6587435529)) (node (lf 5840189336398889988) (lf 8458843629594688) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 29151847) (lf 12113701527566) (lf 29151847) (lf 29151847))) (node (node (lf 27022144137) (lf 209261) (lf 27022144137) (lf 27022144137)) (node (lf 14911036971) (lf 16522768597020) (lf 14911036971) (lf 14911036971)) (node (lf 28105873095) (lf 15352397864974) (lf 28105873095) (lf 28105873095)) (node (lf 25028547102796) (lf 12254120535076) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 76309) (lf 16514593382430) (lf 76309) (lf 76309)) (node (lf 10840917301282836) (lf 7894103744345128) (lf 10840917301282836) (lf 10840917301282836)) (node (lf 42519) (lf 14315161690120) (lf 42519) (lf 42519)) (node (lf 125557) (lf 8315628480913444) (lf 125557) (lf 125557))) (node (node (lf 81439) (lf 58820192) (lf 81439) (lf 81439)) (node (lf 8809175004828826) (lf 58769454) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 25475661) (lf 6273007517968396) (lf 25475661) (lf 25475661)) (node (lf 209815) (lf 8598066337709098) (lf 209815) (lf 209815)))) (node (node (node (lf 83603) (lf 198981) (lf 7331843934292030) (lf 83603)) (node (lf 23800924809) (lf 13216704909340) (lf 23800924809) (lf 23800924809)) (node (lf 8106588688450694) (lf 28506630216) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 15194165801) (lf 8175712672446478) (lf 15194165801) (lf 15194165801))) (node (node (lf 53288587) (lf 211867) (lf 53288587) (lf 53288587)) (node (lf 14914706959) (lf 15414394379294) (lf 14914706959) (lf 14914706959)) (node (lf 13040393805) (lf 14525085546532) (lf 13040393805) (lf 13040393805)) (node (lf 32409243343) (lf 23664291888) (lf 32409243343) (lf 32409243343))) (node (node (lf 6565383) (lf 99886) (lf 6565383) (lf 6565383)) (node (lf 33201942183) (lf 44079144) (lf 33201942183) (lf 33201942183)) (node (lf 126615) (lf 11700579357704) (lf 126615) (lf 126615)) (node (lf 17075645566134) (lf 16239836557348) (lf 17075645566134) (lf 17075645566134))) (node (node (lf 25946308249) (lf 39860248) (lf 25946308249) (lf 25946308249)) (node (lf 8740697631) (lf 17066889353270) (lf 8740697631) (lf 8740697631)) (node (lf 30257029793) (lf 6626363069977612) (lf 30257029793) (lf 30257029793)) (node (lf 214297) (lf 16791205081136) (lf 214297) (lf 214297)))) (node (node (node (lf 51712645) (lf 213327) (lf 51712645) (lf 51712645)) (node (lf 49108619) (lf 33317477404) (lf 49108619) (lf 49108619)) (node (lf 28104297097) (lf 28508203086) (lf 28104297097) (lf 28104297097)) (node (lf 32407669417) (lf 13078214245396) (lf 32407669417) (lf 32407669417))) (node (node (lf 20725263) (lf 21918923804) (lf 20725263) (lf 20725263)) (node (lf 91699) (lf 7894514719031326) (lf 91699) (lf 91699)) (node (lf 30253883081) (lf 31197024312) (lf 30253883081) (lf 30253883081)) (node (lf 29679153) (lf 31180509240) (lf 29679153) (lf 29679153))) (node (node (lf 9857679021583380) (lf 48842298) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 17068569) (lf 13768878748718) (lf 17068569) (lf 17068569)) (node (lf 56994457) (lf 13074970472456) (lf 56994457) (lf 56994457)) (node (lf 32298555) (lf 12254361707558) (lf 32298555) (lf 32298555))) (node (node (lf 91811) (lf 20421041176) (lf 91811) (lf 91811)) (node (lf 13219823971486) (lf 8457468434743354) (lf 13219823971486) (lf 13219823971486)) (node (lf 120551) (lf 7331287467587596) (lf 120551) (lf 120551)) (node (lf 198949) (lf 8601365677923376) (lf 198949) (lf 198949)))) (node (node (node (lf 43851399) (lf 213345) (lf 43851399) (lf 43851399)) (node (lf 62218917) (lf 15418957791260) (lf 62218917) (lf 62218917)) (node (lf 14649955909) (lf 28355620872) (lf 14649955909) (lf 14649955909)) (node (lf 28628523) (lf 12251945788436) (lf 28628523) (lf 28628523))) (node (node (lf 21240329) (lf 32263430172) (lf 21240329) (lf 21240329)) (node (lf 16016933) (lf 30106239006) (lf 16016933) (lf 16016933)) (node (lf 15725791765) (lf 9776433994760) (lf 15725791765) (lf 15725791765)) (node (lf 32408720081) (lf 5992772710976548) (lf 32408720081) (lf 32408720081))) (node (node (lf 7616019) (lf 28505319500) (lf 7616019) (lf 7616019)) (node (lf 8471209515) (lf 52465710) (lf 8471209515) (lf 8471209515)) (node (lf 113363) (lf 8386955540200456) (lf 113363) (lf 113363)) (node (lf 32811104444) (lf 8175029235770410) (lf 32811104444) (lf 32811104444))) (node (node (lf 15829951401634) (lf 13214560583704) (lf 15829951401634) (lf 15829951401634)) (node (lf 25954181793) (lf 32261070906) (lf 25954181793) (lf 25954181793)) (node (lf 28625477) (lf 6274107298039822) (lf 28625477) (lf 28625477)) (node (lf 208171) (lf 8600953629495346) (lf 208171) (lf 208171))))) (node (node (node (node (lf 69253) (lf 208189) (lf 7331843665856572) (lf 69253)) (node (lf 14103628297) (lf 12528165338140) (lf 14103628297) (lf 14103628297)) (node (lf 15696547384002) (lf 30115151936) (lf 15696547384002) (lf 15696547384002)) (node (lf 64869095) (lf 6626913094231054) (lf 64869095) (lf 64869095))) (node (node (lf 7048439726935172) (lf 205711) (lf 7048439726935172) (lf 7048439726935172)) (node (lf 8468585999) (lf 62971932) (lf 8468585999) (lf 8468585999)) (node (lf 28105870991) (lf 14523739169812) (lf 28105870991) (lf 28105870991)) (node (lf 63298277) (lf 14315704852516) (lf 63298277) (lf 63298277))) (node (node (lf 22297109) (lf 13424769657896) (lf 22297109) (lf 22297109)) (node (lf 7664854567) (lf 7472303592996904) (lf 7664854567) (lf 7664854567)) (node (lf 111315) (lf 6274106492733448) (lf 111315) (lf 111315)) (node (lf 64349909) (lf 6626916047021092) (lf 64349909) (lf 64349909))) (node (node (lf 10069198377856014) (lf 63014512) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 17070651) (lf 6768205708162102) (lf 17070651) (lf 17070651)) (node (lf 24418845) (lf 12116139466764) (lf 24418845) (lf 24418845)) (node (lf 198921) (lf 12255703884848) (lf 198921) (lf 198921)))) (node (node (node (lf 3412485) (lf 209221) (lf 8390123883911230) (lf 3412485)) (node (lf 12117354301576) (lf 15415736553500) (lf 12117354301576) (lf 12117354301576)) (node (lf 14112033289) (lf 33338486856) (lf 14112033289) (lf 14112033289)) (node (lf 6489131342348980264) (lf 8386956345506830) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 72205) (lf 26212317208) (lf 72205) (lf 72205)) (node (lf 17064495) (lf 6767927609027614) (lf 17064495) (lf 17064495)) (node (lf 21274185) (lf 14525086070822) (lf 21274185) (lf 21274185)) (node (lf 32275027150) (lf 16378899782704) (lf 32275027150) (lf 32275027150))) (node (node (lf 41759383) (lf 14594749278262) (lf 41759383) (lf 41759383)) (node (lf 16929599868054) (lf 28498241576) (lf 16929599868054) (lf 16929599868054)) (node (lf 23374409) (lf 8385581150655496) (lf 23374409) (lf 23374409)) (node (lf 16271069753) (lf 7331290688813092) (lf 16271069753) (lf 16271069753))) (node (node (lf 25812090008) (lf 21246262296) (lf 25812090008) (lf 25812090008)) (node (lf 8471211567) (lf 7895892329801782) (lf 8471211567) (lf 8471211567)) (node (lf 15491736379552) (lf 12250872046604) (lf 15491736379552) (lf 15491736379552)) (node (lf 211229) (lf 8175717235849264) (lf 211229) (lf 211229)))) (node (node (node (lf 43330181) (lf 221519) (lf 43330181) (lf 43330181)) (node (lf 46487205) (lf 13768341875740) (lf 46487205) (lf 46487205)) (node (lf 29180138121) (lf 8459670947676244) (lf 29180138121) (lf 29180138121)) (node (lf 33483510473) (lf 16789066016788) (lf 33483510473) (lf 33483510473))) (node (node (lf 14177456166022) (lf 51141660) (lf 14177456166022) (lf 14177456166022)) (node (lf 5516420955310408722) (lf 7472852006637598) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 16522794081480) (lf 16247776401468) (lf 16522794081480) (lf 16522794081480)) (node (lf 15195230769) (lf 14318926078012) (lf 15195230769) (lf 15195230769))) (node (node (lf 21649239701) (lf 14594751899712) (lf 21649239701) (lf 21649239701)) (node (lf 31748633) (lf 15418152481838) (lf 31748633) (lf 31748633)) (node (lf 65385161) (lf 16236078460936) (lf 65385161) (lf 65385161)) (node (lf 65922747) (lf 15965226037286) (lf 65922747) (lf 65922747))) (node (node (lf 60117669) (lf 39869464) (lf 60117669) (lf 60117669)) (node (lf 98881) (lf 26892341306) (lf 98881) (lf 98881)) (node (lf 124651) (lf 7331837223405580) (lf 124651) (lf 124651)) (node (lf 207141) (lf 15966836650034) (lf 207141) (lf 207141)))) (node (node (node (lf 70153) (lf 220075) (lf 70153) (lf 70153)) (node (lf 49629837) (lf 16519547359260) (lf 49629837) (lf 49629837)) (node (lf 14651005453) (lf 14527762571272) (lf 14651005453) (lf 14651005453)) (node (lf 62248651) (lf 8175026282980372) (lf 62248651) (lf 62248651))) (node (node (lf 9575653212428296) (lf 34332) (lf 9575653212428296) (lf 9575653212428296)) (node (lf 30696997) (lf 13216704912424) (lf 30696997) (lf 30696997)) (node (lf 32940337861) (lf 8383657005292552) (lf 32940337861) (lf 32940337861)) (node (lf 16593399697616) (lf 6626091413294116) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 41760403) (lf 99916) (lf 41760403) (lf 41760403)) (node (lf 25685227187) (lf 33317492782) (lf 25685227187) (lf 25685227187)) (node (lf 114379) (lf 8388192490790920) (lf 114379) (lf 114379)) (node (lf 29672001) (lf 14316489175082) (lf 29672001) (lf 29672001))) (node (node (lf 86569) (lf 8457463871340568) (lf 86569) (lf 86569)) (node (lf 25953919136) (lf 7472856570040384) (lf 25953919136) (lf 25953919136)) (node (lf 26511909) (lf 8314800894396430) (lf 26511909) (lf 26511909)) (node (lf 199987) (lf 13494268229688) (lf 199987) (lf 199987))))) (node (node (node (node (lf 99973) (lf 208191) (lf 8177093236006972) (lf 99973)) (node (lf 14107824649) (lf 14177439071260) (lf 14107824649) (lf 14107824649)) (node (lf 15696546595972) (lf 14183076239432) (lf 15696546595972) (lf 15696546595972)) (node (lf 62770887) (lf 13075775778830) (lf 62770887) (lf 62770887))) (node (node (lf 11278859) (lf 214393) (lf 11278859) (lf 11278859)) (node (lf 6319525391) (lf 7048440515153950) (lf 6319525391) (lf 6319525391)) (node (lf 32132402831) (lf 29973626916) (lf 32132402831) (lf 32132402831)) (node (lf 122479) (lf 12941583743014) (lf 122479) (lf 122479))) (node (node (lf 14588969297028) (lf 16515252375587) (lf 14588969297028) (lf 14588969297028)) (node (lf 5588619561984091158) (lf 25813876776) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 111255) (lf 8174062599686152) (lf 111255) (lf 111255)) (node (lf 64342741) (lf 8175028430464036) (lf 64342741) (lf 64342741))) (node (node (lf 25677872791) (lf 12527360030744) (lf 25677872791) (lf 25677872791)) (node (lf 21723960603676) (lf 13218587115574) (lf 21723960603676) (lf 21723960603676)) (node (lf 49759) (lf 13078212148236) (lf 49759) (lf 49759)) (node (lf 206093) (lf 8386136275182640) (lf 206093) (lf 206093)))) (node (node (node (lf 9705989) (lf 216393) (lf 8390126299830352) (lf 9705989)) (node (lf 15966585310344) (lf 24979725340) (lf 15966585310344) (lf 15966585310344)) (node (lf 5912387943877872648) (lf 55617612) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 33483510503) (lf 8319473818849294) (lf 33483510503) (lf 33483510503))) (node (node (lf 20199949) (lf 13426107645976) (lf 20199949) (lf 20199949)) (node (lf 29647401) (lf 6768202486936606) (lf 29647401) (lf 29647401)) (node (lf 15187876425) (lf 14525088692272) (lf 15187876425) (lf 15187876425)) (node (lf 15195757161) (lf 13080633310258) (lf 15195757161) (lf 15195757161))) (node (node (lf 48049811) (lf 13426116558906) (lf 48049811) (lf 48049811)) (node (lf 14970409) (lf 32256352296) (lf 14970409) (lf 14970409)) (node (lf 31769177) (lf 7330462296989704) (lf 31769177) (lf 31769177)) (node (lf 33484559065) (lf 8597928093448228) (lf 33484559065) (lf 33484559065))) (node (node (lf 30115185304) (lf 7048439709847576) (lf 30115185304) (lf 30115185304)) (node (lf 11193036841708590) (lf 30112530486) (lf 11193036841708590) (lf 11193036841708590)) (node (lf 54887) (lf 13487825776652) (lf 54887) (lf 54887)) (node (lf 218397) (lf 8177091625394224) (lf 218397) (lf 218397)))) (node (node (node (lf 69127) (lf 217429) (lf 69127) (lf 69127)) (node (lf 49632933) (lf 13219120837660) (lf 49632933) (lf 49632933)) (node (lf 8177095005538440) (lf 33341632596) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 8742248285587656) (lf 6625951826855956) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 14177456166022) (lf 26222821404) (lf 14177456166022) (lf 14177456166022)) (node (lf 16655125669538) (lf 17063668127774) (lf 16655125669538) (lf 16655125669538)) (node (lf 16522794081480) (lf 5216926054750216) (lf 16522794081480) (lf 16522794081480)) (node (lf 29676113) (lf 16792827258940) (lf 29676113) (lf 29676113))) (node (node (lf 29167530633) (lf 26894702664) (lf 29167530633) (lf 29167530633)) (node (lf 5624718865320136728) (lf 14182002491438) (lf 5624718865320136728) (lf 5624718865320136728)) (node (lf 47691) (lf 6909074462504968) (lf 47691) (lf 47691)) (node (lf 64346845) (lf 8175715893671974) (lf 64346845) (lf 64346845))) (node (node (lf 7394316839) (lf 24467500056) (lf 7394316839) (lf 7394316839)) (node (lf 17071665) (lf 48797754) (lf 17071665) (lf 17071665)) (node (lf 100003) (lf 11015017736206) (lf 100003) (lf 100003)) (node (lf 202023) (lf 6909080099649586) (lf 202023) (lf 202023)))) (node (node (node (lf 19149321) (lf 199017) (lf 19149321) (lf 19149321)) (node (lf 16243075667108) (lf 30089975836) (lf 16243075667108) (lf 16243075667108)) (node (lf 5984586550283113484) (lf 29972568076) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 62772907) (lf 14313536385044) (lf 62772907) (lf 62772907))) (node (node (lf 75283) (lf 13424767036446) (lf 75283) (lf 75283)) (node (lf 30702137) (lf 16515252378664) (lf 30702137) (lf 30702137)) (node (lf 8600134121530564) (lf 6906325683415048) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16593130201264) (lf 6274522567693348) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 49100427) (lf 16521179750484) (lf 49100427) (lf 49100427)) (node (lf 25684698795) (lf 17070110579758) (lf 25684698795) (lf 25684698795)) (node (lf 128723) (lf 5991120222297100) (lf 128723) (lf 128723)) (node (lf 197891) (lf 6697972791801898) (lf 197891) (lf 197891))) (node (node (lf 14103629349) (lf 26883428376) (lf 14103629349) (lf 14103629349)) (node (lf 102083) (lf 26893914176) (lf 102083) (lf 102083)) (node (lf 61196965) (lf 6204150870201358) (lf 61196965) (lf 61196965)) (node (lf 214325) (lf 16380497262648) (lf 214325) (lf 214325))))) (node (node (node (node (lf 99975) (lf 215361) (lf 8389848737566780) (lf 99975)) (node (lf 31317118629) (lf 41434140) (lf 31317118629) (lf 31317118629)) (node (lf 60658375) (lf 52467784) (lf 60658375) (lf 60658375)) (node (lf 8671741968485542) (lf 16374323245070) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 44898955) (lf 221561) (lf 44898955) (lf 44898955)) (node (lf 14910510607) (lf 8737290388000798) (lf 14910510607) (lf 14910510607)) (node (lf 8389164252630158) (lf 29980442686) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 12885191691901998) (lf 15965777612842) (lf 12885191691901998) (lf 12885191691901998))) (node (node (lf 28494080644) (lf 51204136) (lf 28494080644) (lf 28494080644)) (node (lf 33201942195) (lf 8458015774642216) (lf 33201942195) (lf 33201942195)) (node (lf 126687) (lf 6696456399899656) (lf 126687) (lf 126687)) (node (lf 65400551) (lf 12941289091108) (lf 65400551) (lf 65400551))) (node (node (lf 7821947101064334) (lf 14176633763864) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 99005) (lf 25817546806) (lf 99005) (lf 99005)) (node (lf 114383) (lf 6625950753114124) (lf 114383) (lf 114383)) (node (lf 216337) (lf 14317294481456) (lf 216337) (lf 216337)))) (node (node (node (lf 18106885) (lf 215373) (lf 18106885) (lf 18106885)) (node (lf 10492234943714850) (lf 27669322780) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 31327621831) (lf 17074673999948) (lf 31327621831) (lf 31327621831)) (node (lf 33481412265) (lf 12116141563924) (lf 33481412265) (lf 33481412265))) (node (node (lf 20717067) (lf 14594741413912) (lf 20717067) (lf 20717067)) (node (lf 63267497) (lf 8738527338591262) (lf 63267497) (lf 63267497)) (node (lf 29663821) (lf 14525089216562) (lf 29663821) (lf 29663821)) (node (lf 29679209) (lf 25274906680) (lf 29679209) (lf 29679209))) (node (node (lf 78361) (lf 15419384053818) (lf 78361) (lf 78361)) (node (lf 8739122713) (lf 15417615608878) (lf 8739122713) (lf 8739122713)) (node (lf 31765017) (lf 6626912288924680) (lf 31765017) (lf 31765017)) (node (lf 17144231350488) (lf 6626366559638566) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 26147) (lf 8455814603886616) (lf 26147) (lf 26147)) (node (lf 25954184863) (lf 13219123986490) (lf 25954184863) (lf 25954184863)) (node (lf 118501) (lf 16374054809612) (lf 118501) (lf 118501)) (node (lf 215327) (lf 8319478382252080) (lf 215327) (lf 215327)))) (node (node (node (lf 37556871) (lf 212315) (lf 37556871) (lf 37556871)) (node (lf 62225067) (lf 13769684058140) (lf 62225067) (lf 62225067)) (node (lf 20748875) (lf 33348972656) (lf 20748875) (lf 20748875)) (node (lf 8742248285573288) (lf 6626089265810452) (lf 8742248285573288) (lf 8742248285573288))) (node (node (lf 12852745) (lf 28496930844) (lf 12852745) (lf 12852745)) (node (lf 16020019) (lf 7895889108576286) (lf 16020019) (lf 16020019)) (node (lf 108227) (lf 7327988395808776) (lf 108227) (lf 108227)) (node (lf 32409246441) (lf 16248977021032) (lf 32409246441) (lf 32409246441))) (node (node (lf 14864921996424) (lf 16519569137736) (lf 14864921996424) (lf 14864921996424)) (node (lf 16525326907) (lf 17068231524398) (lf 16525326907) (lf 16525326907)) (node (lf 38427) (lf 8386818101245960) (lf 38427) (lf 38427)) (node (lf 33618516156) (lf 12117459623978) (lf 33618516156) (lf 33618516156))) (node (node (lf 5299825683971458054) (lf 7894101596861464) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 17068593) (lf 8740317803096122) (lf 17068593) (lf 17068593)) (node (lf 30724709) (lf 13078212672526) (lf 30724709) (lf 30724709)) (node (lf 199979) (lf 8597929972496434) (lf 199979) (lf 199979)))) (node (node (node (lf 22722974343) (lf 199021) (lf 22722974343) (lf 22722974343)) (node (lf 16243075664012) (lf 54041628) (lf 16243075664012) (lf 16243075664012)) (node (lf 6020685853485732934) (lf 29972569102) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 121453) (lf 8175713477752852) (lf 121453) (lf 121453))) (node (node (lf 47000211) (lf 14590448019486) (lf 47000211) (lf 47000211)) (node (lf 16009749) (lf 24471694376) (lf 16009749) (lf 16009749)) (node (lf 45639) (lf 12116138418184) (lf 45639) (lf 45639)) (node (lf 64349875) (lf 6274934884556836) (lf 64349875) (lf 64349875))) (node (node (lf 9998687764228108) (lf 55674452) (lf 9998687764228108) (lf 9998687764228108)) (node (lf 33737762475) (lf 17070915889198) (lf 33737762475) (lf 33737762475)) (node (lf 128667) (lf 8172551308057612) (lf 128667) (lf 128667)) (node (lf 201987) (lf 8316453919946794) (lf 201987) (lf 201987))) (node (node (lf 7661178377) (lf 27688737816) (lf 7661178377) (lf 7661178377)) (node (lf 13576213061) (lf 50370624) (lf 13576213061) (lf 13576213061)) (node (lf 64342725) (lf 8174475721856014) (lf 64342725) (lf 64342725)) (node (lf 213303) (lf 16248963387448) (lf 213303) (lf 213303)))))) (node (node (node (node (node (lf 5639) (lf 210235) (lf 8316593774820412) (lf 5639)) (node (lf 14105727525) (lf 30104666136) (lf 14105727525) (lf 14105727525)) (node (lf 5840189336935760900) (lf 28504533056) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 27577895) (lf 6626775655276558) (lf 27577895) (lf 27577895))) (node (node (lf 11565309168772) (lf 197999) (lf 11565309168772) (lf 11565309168772)) (node (lf 8468586023) (lf 17072526508060) (lf 8468586023) (lf 8468586023)) (node (lf 32132931275) (lf 16383592684558) (lf 32132931275) (lf 32132931275)) (node (lf 25028950542412) (lf 22053679140) (lf 25028950542412) (lf 25028950542412))) (node (node (lf 7614997) (lf 16518888349726) (lf 7614997) (lf 7614997)) (node (lf 10844766130430996) (lf 25008567336) (lf 10844766130430996) (lf 10844766130430996)) (node (lf 60999) (lf 15964429144072) (lf 60999) (lf 60999)) (node (lf 31779413) (lf 8385997225615396) (lf 31779413) (lf 31779413))) (node (node (lf 10069194215795726) (lf 62971939) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 8809037429298330) (lf 17074673999918) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 25475613) (lf 6624851241478156) (lf 25475613) (lf 25475613)) (node (lf 218023) (lf 8319477576945706) (lf 218023) (lf 218023)))) (node (node (node (lf 99987) (lf 200005) (lf 8176268870715454) (lf 99987)) (node (lf 31319216805) (lf 13766462820380) (lf 31319216805) (lf 31319216805)) (node (lf 102985) (lf 8459669337063496) (lf 102985) (lf 102985)) (node (lf 16267907625) (lf 8316450161850382) (lf 16267907625) (lf 16267907625))) (node (node (lf 44906123) (lf 199041) (lf 44906123) (lf 44906123)) (node (lf 90673) (lf 16513910201374) (lf 90673) (lf 90673)) (node (lf 21274189) (lf 15349987703844) (lf 21274189) (lf 21274189)) (node (lf 16524813913294) (lf 12942925920304) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 14430743) (lf 13426115510326) (lf 14430743) (lf 14430743)) (node (lf 13081309170838) (lf 7473265665678376) (lf 13081309170838) (lf 13081309170838)) (node (lf 8670640303869078) (lf 6626362533106696) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 127609) (lf 16789594468388) (lf 127609) (lf 127609))) (node (node (lf 30241275545) (lf 5921852599843864) (lf 30241275545) (lf 30241275545)) (node (lf 8740695599) (lf 47749174) (lf 8740695599) (lf 8740695599)) (node (lf 30255981217) (lf 7330050516997132) (lf 30255981217) (lf 30255981217)) (node (lf 217369) (lf 6697973597108272) (lf 217369) (lf 217369)))) (node (node (node (lf 39131781) (lf 215375) (lf 39131781) (lf 39131781)) (node (lf 61699755) (lf 23580) (lf 61699755) (lf 61699755)) (node (lf 31329718981) (lf 30118821966) (lf 31329718981) (lf 31329718981)) (node (lf 33481411273) (lf 13490531108884) (lf 33481411273) (lf 33481411273))) (node (node (lf 20733455) (lf 26213891100) (lf 20733455) (lf 20733455)) (node (lf 15494707) (lf 8457464676646942) (lf 15494707) (lf 15494707)) (node (lf 32401366729) (lf 15971287879740) (lf 32401366729) (lf 32401366729)) (node (lf 15195742769) (lf 31717382200) (lf 15195742769) (lf 15195742769))) (node (node (lf 5047131659050690568) (lf 51213370) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 31752761) (lf 24984450094) (lf 31752761) (lf 31752761)) (node (lf 59093705) (lf 13487288905736) (lf 59093705) (lf 59093705)) (node (lf 128755) (lf 6697285060158502) (lf 128755) (lf 128755))) (node (node (lf 84517) (lf 14176633773080) (lf 84517) (lf 84517)) (node (lf 25819968670) (lf 25818595386) (lf 25819968670) (lf 25819968670)) (node (lf 124647) (lf 8175712404011020) (lf 124647) (lf 124647)) (node (lf 199973) (lf 12943168139314) (lf 199973) (lf 199973)))) (node (node (node (lf 52240007) (lf 215393) (lf 52240007) (lf 52240007)) (node (lf 49635981) (lf 16518473613340) (lf 49635981) (lf 49635981)) (node (lf 10354461197) (lf 29966233608) (lf 10354461197) (lf 10354461197)) (node (lf 29152811) (lf 6626913899537428) (lf 29152811) (lf 29152811))) (node (node (lf 21258765) (lf 33337176092) (lf 21258765) (lf 21258765)) (node (lf 16016917) (lf 8742238190362654) (lf 16016917) (lf 16016917)) (node (lf 6128983214411523140) (lf 6624438387743752) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32408720049) (lf 6203878945082404) (lf 32408720049) (lf 32408720049))) (node (node (lf 7616011) (lf 30115938380) (lf 7616011) (lf 7616011)) (node (lf 5658706694147429402) (lf 27669338158) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 113355) (lf 7331836686534664) (lf 113355) (lf 113355)) (node (lf 31777377) (lf 8315766725174314) (lf 31777377) (lf 31777377))) (node (node (lf 15828072088710) (lf 7261195211407384) (lf 15828072088710) (lf 15828072088710)) (node (lf 25953657505) (lf 33334816826) (lf 25953657505) (lf 25953657505)) (node (lf 28625445) (lf 11289067800590) (lf 28625445) (lf 28625445)) (node (lf 198961) (lf 8601228507404338) (lf 198961) (lf 198961))))) (node (node (node (node (lf 71301) (lf 201023) (lf 8176268602279996) (lf 71301)) (node (lf 7663276553) (lf 12803044293660) (lf 7663276553) (lf 7663276553)) (node (lf 14595424355460) (lf 8742242753765440) (lf 14595424355460) (lf 14595424355460)) (node (lf 61198023) (lf 8315762967077902) (lf 61198023) (lf 61198023))) (node (node (lf 13766483841670) (lf 209263) (lf 13766483841670) (lf 13766483841670)) (node (lf 14914708015) (lf 65073180) (lf 14914708015) (lf 14914708015)) (node (lf 32132931215) (lf 28358766612) (lf 32132931215) (lf 32132931215)) (node (lf 63298277) (lf 15964972306468) (lf 63298277) (lf 63298277))) (node (node (lf 28628560531) (lf 13426111840296) (lf 28628560531) (lf 28628560531)) (node (lf 8470687271) (lf 7894516061208616) (lf 8470687271) (lf 8470687271)) (node (lf 114393) (lf 11288262494216) (lf 114393) (lf 114393)) (node (lf 65399525) (lf 6697284791723044) (lf 65399525) (lf 65399525))) (node (node (lf 5155429569463331854) (lf 65111672) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8740173341) (lf 7894105623393334) (lf 8740173341) (lf 8740173341)) (node (lf 59095765) (lf 12253578421260) (lf 59095765) (lf 59095765)) (node (lf 206089) (lf 6626917657633840) (lf 206089) (lf 206089)))) (node (node (node (lf 5509637) (lf 211273) (lf 8601367556971582) (lf 5509637)) (node (lf 15966585310372) (lf 16515252375580) (lf 15966585310372) (lf 15966585310372)) (node (lf 14114132489) (lf 16520352668748) (lf 14114132489) (lf 14114132489)) (node (lf 6489412817325690920) (lf 7331837491841038) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 7608843) (lf 13421544225816) (lf 7608843) (lf 7608843)) (node (lf 15183667759) (lf 7893827524258846) (lf 15183667759) (lf 15183667759)) (node (lf 25469519) (lf 15352405205034) (lf 25469519) (lf 25469519)) (node (lf 32275025102) (lf 16791216646192) (lf 32275025102) (lf 32275025102))) (node (node (lf 40185479) (lf 15419383005238) (lf 40185479) (lf 40185479)) (node (lf 16930540702870) (lf 8459665042096168) (lf 16930540702870) (lf 16930540702870)) (node (lf 31765077) (lf 12112896221192) (lf 31765077) (lf 31765077)) (node (lf 31773241) (lf 8175715625236516) (lf 31773241) (lf 31773241))) (node (node (lf 30107057304) (lf 11565285265432) (lf 30107057304) (lf 30107057304)) (node (lf 8471211551) (lf 8740317266225206) (lf 8471211551) (lf 8471211551)) (node (lf 15491735330976) (lf 8597237677450252) (lf 15491735330976) (lf 15491735330976)) (node (lf 212253) (lf 8316454725253168) (lf 212253) (lf 212253)))) (node (node (node (lf 51718789) (lf 211285) (lf 51718789) (lf 51718789)) (node (lf 49636011) (lf 15417615608860) (lf 49636011) (lf 49636011)) (node (lf 31327621769) (lf 8741145926484052) (lf 31327621769) (lf 31327621769)) (node (lf 33483510441) (lf 6203739358644244) (lf 33483510441) (lf 33483510441))) (node (node (lf 27686409350) (lf 24470383644) (lf 27686409350) (lf 27686409350)) (node (lf 25146779283) (lf 8458014432464926) (lf 25146779283) (lf 25146779283)) (node (lf 30119664840) (lf 16383604743228) (lf 30119664840) (lf 30119664840)) (node (lf 29678161) (lf 15968193531964) (lf 29678161) (lf 29678161))) (node (node (lf 21649239689) (lf 16518897262656) (lf 21649239689) (lf 21649239689)) (node (lf 8739115545) (lf 17067426214958) (lf 8739115545) (lf 8739115545)) (node (lf 56988313) (lf 16373517938696) (lf 56988313) (lf 56988313)) (node (lf 65918651) (lf 6697972254930982) (lf 65918651) (lf 65918651))) (node (node (lf 60115589) (lf 6767926803721240) (lf 60115589) (lf 60115589)) (node (lf 17071677) (lf 15418152491066) (lf 17071677) (lf 17071677)) (node (lf 120515) (lf 8317824282959884) (lf 120515) (lf 120515)) (node (lf 208165) (lf 16241715605554) (lf 208165) (lf 208165)))) (node (node (node (lf 19141127) (lf 221537) (lf 19141127) (lf 19141127)) (node (lf 62225061) (lf 17069305270300) (lf 62225061) (lf 62225061)) (node (lf 12502469133) (lf 15352396292104) (lf 12502469133) (lf 12502469133)) (node (lf 62248619) (lf 8597238751192084) (lf 62248619) (lf 62248619))) (node (node (lf 18702447680524) (lf 99868) (lf 18702447680524) (lf 18702447680524)) (node (lf 30696981) (lf 22568524840) (lf 30696981) (lf 30696981)) (node (lf 32940337813) (lf 11015016163336) (lf 32940337813) (lf 32940337813)) (node (lf 16593399697584) (lf 6696460157996068) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 41760395) (lf 15420862808142) (lf 41760395) (lf 41760395)) (node (lf 25685227163) (lf 38958) (lf 25685227163) (lf 25685227163)) (node (lf 128735) (lf 8599298724896776) (lf 128735) (lf 128735)) (node (lf 51571122240) (lf 15965762908202) (lf 51571122240) (lf 51571122240))) (node (node (lf 6587436581) (lf 8738938850148376) (lf 6587436581) (lf 6587436581)) (node (lf 25953394848) (lf 7895069038252096) (lf 25953394848) (lf 25953394848)) (node (lf 62247653) (lf 11426506755086) (lf 62247653) (lf 62247653)) (node (lf 202035) (lf 14318905096248) (lf 202035) (lf 202035))))) (node (node (node (node (lf 71303) (lf 209815) (lf 8317830725410876) (lf 71303)) (node (lf 5335924988247820296) (lf 15414394371100) (lf 5335924988247820296) (lf 5335924988247820296)) (node (lf 101959) (lf 15420031539272) (lf 101959) (lf 101959)) (node (lf 62770855) (lf 14312731078670) (lf 62770855) (lf 62770855))) (node (node (lf 11279883) (lf 215971) (lf 11279883) (lf 11279883)) (node (lf 14910510631) (lf 7470652983365662) (lf 14910510631) (lf 14910510631)) (node (lf 8389164252632262) (lf 29977296946) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195741743) (lf 16377557605414) (lf 15195741743) (lf 15195741743))) (node (node (lf 28494080658) (lf 16515265781800) (lf 28494080658) (lf 28494080658)) (node (lf 5588619561984085014) (lf 13766463885352) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 108231) (lf 6203875186985992) (lf 108231) (lf 108231)) (node (lf 17075377129684) (lf 8315765919867940) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 25677872783) (lf 12802238986264) (lf 25677872783) (lf 25677872783)) (node (lf 50690747) (lf 7472305472045110) (lf 50690747) (lf 50690747)) (node (lf 48719) (lf 14315162738700) (lf 48719) (lf 48719)) (node (lf 211217) (lf 8597242509288496) (lf 211217) (lf 211217)))) (node (node (node (lf 18094597) (lf 221513) (lf 8390129521055848) (lf 18094597)) (node (lf 15966585309320) (lf 25786604572) (lf 15966585309320) (lf 15966585309320)) (node (lf 5912387943877871624) (lf 16522768597068) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 32407670473) (lf 11291507836948) (lf 32407670473) (lf 32407670473))) (node (node (lf 9434638161548292) (lf 13770107686936) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 29655601) (lf 7471889933956126) (lf 29655601) (lf 29655601)) (node (lf 21273161) (lf 15971284734000) (lf 21273161) (lf 21273161)) (node (lf 29679213) (lf 14317583900722) (lf 29679213) (lf 29679213))) (node (node (lf 41758343) (lf 13768902611002) (lf 41758343) (lf 41758343)) (node (lf 14970393) (lf 33330098216) (lf 14970393) (lf 14970393)) (node (lf 25473561) (lf 8174887233413128) (lf 25473561) (lf 25473561)) (node (lf 17144231350488) (lf 8177090014781476) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 18979) (lf 11565293129752) (lf 18979) (lf 18979)) (node (lf 11192967450090526) (lf 32260022326) (lf 11192967450090526) (lf 11192967450090526)) (node (lf 58983) (lf 14312462643212) (lf 58983) (lf 58983)) (node (lf 220445) (lf 8317829114798128) (lf 220445) (lf 220445)))) (node (node (node (lf 3936775) (lf 218453) (lf 3936775) (lf 3936775)) (node (lf 44911245) (lf 15418152481820) (lf 44911245) (lf 44911245)) (node (lf 8177644761352328) (lf 8742247048732768) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 8742248285587624) (lf 6696320571557908) (lf 8742248285587624) (lf 8742248285587624))) (node (node (lf 3938825) (lf 26894700572) (lf 3938825) (lf 3938825)) (node (lf 16654588003474) (lf 41457694) (lf 16654588003474) (lf 16654588003474)) (node (lf 32271082184) (lf 11013942417416) (lf 32271082184) (lf 32271082184)) (node (lf 29676081) (lf 15968461967422) (lf 29676081) (lf 29676081))) (node (node (lf 11015690987656) (lf 14183106911304) (lf 11015690987656) (lf 11015690987656)) (node (lf 95803) (lf 14594320924718) (lf 95803) (lf 95803)) (node (lf 63069) (lf 7331286930716680) (lf 63069) (lf 63069)) (node (lf 64346813) (lf 8316453383075878) (lf 64346813) (lf 64346813))) (node (node (lf 5298136284355380230) (lf 6768201681630232) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 8740172337) (lf 7473268081597498) (lf 8740172337) (lf 8740172337)) (node (lf 8530729332999330) (lf 6695220254615566) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 208167) (lf 7331292567861298) (lf 208167) (lf 208167)))) (node (node (node (lf 19157513) (lf 201065) (lf 19157513) (lf 19157513)) (node (lf 16241463478412) (lf 32241653788) (lf 16241463478412) (lf 16241463478412)) (node (lf 5984586550283110412) (lf 12938073896972) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 65918635) (lf 16787446984724) (lf 65918635) (lf 65918635))) (node (node (lf 13380115) (lf 13426109218846) (lf 13380115) (lf 13380115)) (node (lf 14961173) (lf 17065010289704) (lf 14961173) (lf 14961173)) (node (lf 7755433910044820) (lf 7328538151626760) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 124531) (lf 11704337454116) (lf 124531) (lf 124531))) (node (node (lf 12803069781130) (lf 55617571) (lf 12803069781130) (lf 12803069781130)) (node (lf 25684694683) (lf 54041646) (lf 25684694683) (lf 25684694683)) (node (lf 108187) (lf 9776970865676) (lf 108187) (lf 108187)) (node (lf 199555) (lf 6909079025907754) (lf 199555) (lf 199555))) (node (node (lf 7663276583) (lf 17062862821400) (lf 7663276583) (lf 7663276583)) (node (lf 104131) (lf 15418957797440) (lf 104131) (lf 104131)) (node (lf 64346853) (lf 11701384664078) (lf 64346853) (lf 64346853)) (node (lf 219445) (lf 16792815695928) (lf 219445) (lf 219445))))) (node (node (node (node (lf 75403) (lf 217409) (lf 8600954971672636) (lf 75403)) (node (lf 23800925833) (lf 22560657436) (lf 23800925833) (lf 23800925833)) (node (lf 52792967) (lf 7473269960645704) (lf 52792967) (lf 52792967)) (node (lf 119401) (lf 6697969033705486) (lf 119401) (lf 119401))) (node (node (lf 53287563) (lf 199555) (lf 53287563) (lf 53287563)) (node (lf 8468057615) (lf 22590017566) (lf 8468057615) (lf 8468057615)) (node (lf 8389164117101710) (lf 15348108648484) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 12885191690853422) (lf 16240655521834) (lf 12885191690853422) (lf 12885191690853422))) (node (node (lf 77335) (lf 26220194862) (lf 77335) (lf 77335)) (node (lf 24608853655) (lf 26887622696) (lf 24608853655) (lf 24608853655)) (node (lf 114327) (lf 7329775102217224) (lf 114327) (lf 114327)) (node (lf 65400503) (lf 13078728568868) (lf 65400503) (lf 65400503))) (node (node (lf 7824008820896918) (lf 14588952197144) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 97855) (lf 8739492632498230) (lf 97855) (lf 97855)) (node (lf 114335) (lf 8596275604768780) (lf 114335) (lf 114335)) (node (lf 220433) (lf 15966568214576) (lf 220433) (lf 220433)))) (node (node (node (lf 37032581) (lf 216397) (lf 37032581) (lf 37032581)) (node (lf 10492233332311050) (lf 28476202012) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 31325523593) (lf 62971980) (lf 31325523593) (lf 31325523593)) (node (lf 31333388969) (lf 12253580518420) (lf 31333388969) (lf 31333388969))) (node (node (lf 12328455) (lf 15419375140888) (lf 12328455) (lf 12328455)) (node (lf 63275697) (lf 25005945886) (lf 63275697) (lf 63275697)) (node (lf 25469513) (lf 15349991373874) (lf 25469513) (lf 25469513)) (node (lf 15195755089) (lf 25543343160) (lf 15195755089) (lf 15195755089))) (node (node (lf 7656974857) (lf 17067437518906) (lf 7656974857) (lf 7656974857)) (node (lf 7664849433) (lf 17066889341998) (lf 7664849433) (lf 7664849433)) (node (lf 59093717) (lf 7330599735944200) (lf 59093717) (lf 59093717)) (node (lf 33484820696) (lf 12116922753062) (lf 33484820696) (lf 33484820696))) (node (node (lf 84643) (lf 8737289582694424) (lf 84643) (lf 84643)) (node (lf 25684700831) (lf 7261199774810170) (lf 25684700831) (lf 25684700831)) (node (lf 120549) (lf 16786373242892) (lf 120549) (lf 120549)) (node (lf 217375) (lf 8389847126954032) (lf 217375) (lf 217375)))) (node (node (node (lf 43848327) (lf 221531) (lf 43848327) (lf 43848327)) (node (lf 62215821) (lf 25789759516) (lf 62215821) (lf 62215821)) (node (lf 61710027) (lf 9639002118152) (lf 61710027) (lf 61710027)) (node (lf 8742248285049000) (lf 6274932737073172) (lf 8742248285049000) (lf 8742248285049000))) (node (node (lf 21241353) (lf 28505319452) (lf 21241353) (lf 21241353)) (node (lf 14968357) (lf 8740314044999710) (lf 14968357) (lf 14968357)) (node (lf 124627) (lf 5217063493704712) (lf 124627) (lf 124627)) (node (lf 32409244369) (lf 16386415975528) (lf 32409244369) (lf 32409244369))) (node (node (lf 14864921995400) (lf 52528712) (lf 14864921995400) (lf 14864921995400)) (node (lf 8202774059) (lf 50364462) (lf 8202774059) (lf 8202774059)) (node (lf 63003) (lf 6909211901459464) (lf 63003) (lf 63003)) (node (lf 33618507964) (lf 6626779413372970) (lf 33618507964) (lf 33618507964))) (node (node (lf 31052354215) (lf 8738526533284888) (lf 31052354215) (lf 31052354215)) (node (lf 11263474171670576) (lf 28502960186) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 27576901) (lf 14315163262990) (lf 27576901) (lf 27576901)) (node (lf 203051) (lf 8316592432643122) (lf 203051) (lf 203051)))) (node (node (node (lf 27017941639) (lf 200045) (lf 27017941639) (lf 27017941639)) (node (lf 6589011495) (lf 15421642156060) (lf 6589011495) (lf 6589011495)) (node (lf 6020121941324106766) (lf 28357193742) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 25028950545508) (lf 8316450967156756) (lf 25028950545508) (lf 25028950545508))) (node (node (lf 47001235) (lf 14594742986782) (lf 47001235) (lf 47001235)) (node (lf 30702117) (lf 6768203829113896) (lf 30702117) (lf 30702117)) (node (lf 61017) (lf 21510516744) (lf 61017) (lf 61017)) (node (lf 64874163) (lf 12116654317604) (lf 64874163) (lf 64874163))) (node (node (lf 9998691925767188) (lf 16522790363232) (lf 9998691925767188) (lf 9998691925767188)) (node (lf 6697975103968410) (lf 55617582) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 8811378329097370) (lf 8383657542163468) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 203659) (lf 8386822664648746) (lf 203659) (lf 203659))) (node (node (lf 14107824679) (lf 7895888303269912) (lf 14107824679) (lf 14107824679)) (node (lf 10353936901) (lf 8739906291539008) (lf 10353936901) (lf 10353936901)) (node (lf 64342693) (lf 8315213211259918) (lf 64342693) (lf 64342693)) (node (lf 214327) (lf 16799258171448) (lf 214327) (lf 214327)))))) (node (node (node (node (node (lf 9739) (lf 212283) (lf 8386962519522364) (lf 9739)) (node (lf 7661177353) (lf 32252157976) (lf 7661177353) (lf 7661177353)) (node (lf 30791799493) (lf 8459668263321664) (lf 30791799493) (lf 30791799493)) (node (lf 29150759) (lf 7330463102296078) (lf 29150759) (lf 29150759))) (node (node (lf 13764332424324) (lf 201071) (lf 13764332424324) (lf 13764332424324)) (node (lf 6589009423) (lf 58769436) (lf 6589009423) (lf 6589009423)) (node (lf 28105873039) (lf 28361959444) (lf 28105873039) (lf 28105873039)) (node (lf 63298283) (lf 12941315307556) (lf 63298283) (lf 63298283))) (node (node (lf 11416121877) (lf 42810398) (lf 11416121877) (lf 11416121877)) (node (lf 10844766130423828) (lf 7050091124785192) (lf 10844766130423828) (lf 10844766130423828)) (node (lf 36375) (lf 5851894024521736) (lf 36375) (lf 36375)) (node (lf 30722645) (lf 8597103459721252) (lf 30722645) (lf 30722645))) (node (node (lf 10069198377858070) (lf 62998128) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 8809174868251802) (lf 62971950) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 24422989) (lf 7328538688497676) (lf 24422989) (lf 24422989)) (node (lf 220075) (lf 8600952555753514) (lf 220075) (lf 220075)))) (node (node (node (lf 6836920372497540) (lf 202053) (lf 8177093504442430) (lf 6836920372497540)) (node (lf 31317117577) (lf 22568521756) (lf 31317117577) (lf 31317117577)) (node (lf 14114132549) (lf 30117249096) (lf 14114132549) (lf 14114132549)) (node (lf 6489413298765219912) (lf 8386818906552334) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 53302923) (lf 203137) (lf 53302923) (lf 53302923)) (node (lf 8737021481) (lf 17063668112414) (lf 8737021481) (lf 8737021481)) (node (lf 13040393801) (lf 15972892200996) (lf 13040393801) (lf 13040393801)) (node (lf 32275027174) (lf 15966582919216) (lf 32275027174) (lf 32275027174))) (node (node (lf 14433815) (lf 13770115551286) (lf 14433815) (lf 14433815)) (node (lf 16930540709030) (lf 7895890450753576) (lf 16930540709030) (lf 16930540709030)) (node (lf 111193) (lf 6696731277808648) (lf 111193) (lf 111193)) (node (lf 31779433) (lf 6697971986495524) (lf 31779433) (lf 31779433))) (node (node (lf 30249665183) (lf 6414433812757528) (lf 30249665183) (lf 30249665183)) (node (lf 8740695583) (lf 8739904949361718) (lf 8740695583) (lf 8740695583)) (node (lf 15491736383696) (lf 12113433092108) (lf 15491736383696) (lf 15491736383696)) (node (lf 218393) (lf 6909079831214128) (lf 218393) (lf 218393)))) (node (node (node (lf 43326085) (lf 216399) (lf 43326085) (lf 43326085)) (node (lf 61691531) (lf 12806265531420) (lf 61691531) (lf 61691531)) (node (lf 31325522569) (lf 32266313806) (lf 31325522569) (lf 31325522569)) (node (lf 33481411241) (lf 15964432289812) (lf 33481411241) (lf 33481411241))) (node (node (lf 10615537167) (lf 26216517660) (lf 10615537167) (lf 10615537167)) (node (lf 15492627) (lf 8738939655454750) (lf 15492627) (lf 15492627)) (node (lf 32405562063) (lf 15972898492476) (lf 32405562063) (lf 32405562063)) (node (lf 29678185) (lf 32791128120) (lf 29678185) (lf 29678185))) (node (node (lf 9857679021583368) (lf 13770118172736) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 14963225) (lf 14181197181998) (lf 14963225) (lf 14963225)) (node (lf 65389273) (lf 14311925772296) (lf 65389273) (lf 65389273)) (node (lf 128747) (lf 12941557526566) (lf 128747) (lf 128747))) (node (node (lf 10280713976038404) (lf 16513104895000) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 25819966622) (lf 7261749530628154) (lf 25819966622) (lf 25819966622)) (node (lf 118467) (lf 8316449893414924) (lf 118467) (lf 118467)) (node (lf 202021) (lf 13080607617074) (lf 202021) (lf 202021)))) (node (node (node (lf 43855495) (lf 217441) (lf 43855495) (lf 43855495)) (node (lf 62225073) (lf 17068231524380) (lf 62225073) (lf 62225073)) (node (lf 14651005509) (lf 14525078206472) (lf 14651005509) (lf 14651005509)) (node (lf 62773995) (lf 6697282644239380) (lf 62773995) (lf 62773995))) (node (node (lf 21258761) (lf 17948) (lf 21258761) (lf 21258761)) (node (lf 30702131) (lf 32253730846) (lf 30702131) (lf 30702131)) (node (lf 6128138514200037396) (lf 6694807132445704) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32408707761) (lf 6274247689784356) (lf 32408707761) (lf 32408707761))) (node (node (lf 15481371) (lf 38947) (lf 15481371) (lf 15481371)) (node (lf 5660817894048293930) (lf 30089975854) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 128733) (lf 8177086256685064) (lf 128733) (lf 128733)) (node (lf 31777345) (lf 8597241703982122) (lf 31777345) (lf 31777345))) (node (node (lf 8104935117636742) (lf 7472301445513240) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 25953925296) (lf 13769685110848) (lf 25953925296) (lf 25953925296)) (node (lf 30722629) (lf 6625951021549582) (lf 30722629) (lf 30722629)) (node (lf 201009) (lf 8601365946358834) (lf 201009) (lf 201009))))) (node (node (node (node (lf 75397) (lf 203071) (lf 8317006091683900) (lf 75397)) (node (lf 14107828777) (lf 13215362726940) (lf 14107828777) (lf 14107828777)) (node (lf 15694935983236) (lf 32262643776) (lf 15694935983236) (lf 15694935983236)) (node (lf 61197991) (lf 8597237945885710) (lf 61197991) (lf 61197991))) (node (node (lf 13766483841668) (lf 218023) (lf 13766483841668) (lf 13766483841668)) (node (lf 14911036943) (lf 11566090571806) (lf 14911036943) (lf 14911036943)) (node (lf 27836386959) (lf 14525081352212) (lf 27836386959) (lf 27836386959)) (node (lf 123629) (lf 16789606033444) (lf 123629) (lf 123629))) (node (node (lf 28628560517) (lf 13770111881256) (lf 28628560517) (lf 28628560517)) (node (lf 5586648824694721558) (lf 8457466018824232) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 111303) (lf 6625950216243208) (lf 111303) (lf 111303)) (node (lf 65399509) (lf 6908391025828900) (lf 65399509) (lf 65399509))) (node (node (lf 21650814607) (lf 10878086297624) (lf 21650814607) (lf 21650814607)) (node (lf 16021021) (lf 8738530559816758) (lf 16021021) (lf 16021021)) (node (lf 115421) (lf 21511565324) (lf 115421) (lf 115421)) (node (lf 198925) (lf 7330605104653360) (lf 198925) (lf 198925)))) (node (node (node (lf 9703941) (lf 213321) (lf 8319482677219408) (lf 9703941)) (node (lf 8174891678910600) (lf 44060700) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 5912387943877872708) (lf 17070110579788) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 6489413298765205544) (lf 8317824551395342) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 20191755) (lf 13424765463576) (lf 20191755) (lf 20191755)) (node (lf 29647407) (lf 8738252460682270) (lf 29647407) (lf 29647407)) (node (lf 29663823) (lf 28366106672) (lf 29663823) (lf 29663823)) (node (lf 32139496654) (lf 23932727346) (lf 32139496654) (lf 32139496654))) (node (node (lf 48050839) (lf 47793718) (lf 48050839) (lf 48050839)) (node (lf 8668436843023510) (lf 30108860456) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 23374361) (lf 6626774849970184) (lf 23374361) (lf 23374361)) (node (lf 6777679273082794040) (lf 8316453114640420) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 15418974878872) (lf 6415121007530008) (lf 15418974878872) (lf 15418974878872)) (node (lf 8471207455) (lf 28501911606) (lf 8471207455) (lf 8471207455)) (node (lf 52837) (lf 12938067865612) (lf 52837) (lf 52837)) (node (lf 215325) (lf 8386823469955120) (lf 215325) (lf 215325)))) (node (node (node (lf 51726981) (lf 212309) (lf 51726981) (lf 51726981)) (node (lf 46487181) (lf 17066889341980) (lf 46487181) (lf 46487181)) (node (lf 8177645701663940) (lf 30120394836) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 32407655081) (lf 6274108103346196) (lf 32407655081) (lf 32407655081))) (node (node (lf 27690344074) (lf 26220194844) (lf 27690344074) (lf 27690344074)) (node (lf 32664022707) (lf 8739489411272734) (lf 32664022707) (lf 32664022707)) (node (lf 32267148488) (lf 16385220598864) (lf 32267148488) (lf 32267148488)) (node (lf 29678129) (lf 16243071440956) (lf 29678129) (lf 29678129))) (node (node (lf 21649238665) (lf 50415168) (lf 21649238665) (lf 21649238665)) (node (lf 16257413657) (lf 48788526) (lf 16257413657) (lf 16257413657)) (node (lf 65385113) (lf 16785836371976) (lf 65385113) (lf 65385113)) (node (lf 65923821) (lf 6909078489036838) (lf 65923821) (lf 65923821))) (node (node (lf 15690632610948) (lf 7893826718952472) (lf 15690632610948) (lf 15690632610948)) (node (lf 8740696625) (lf 16517668313146) (lf 8740696625) (lf 8740696625)) (node (lf 120483) (lf 8388193027661836) (lf 120483) (lf 120483)) (node (lf 197927) (lf 16791473516594) (lf 197927) (lf 197927)))) (node (node (node (lf 6558213) (lf 197987) (lf 6558213) (lf 6558213)) (node (lf 62212749) (lf 52465692) (lf 62212749) (lf 62212749)) (node (lf 14649952781) (lf 16383591111688) (lf 14649952781) (lf 14649952781)) (node (lf 65920747) (lf 12939141607444) (lf 65920747) (lf 65920747))) (node (node (lf 18702447680520) (lf 26213899294) (lf 18702447680520) (lf 18702447680520)) (node (lf 16020005) (lf 14591099690024) (lf 16020005) (lf 16020005)) (node (lf 32941386389) (lf 10188750858248) (lf 32941386389) (lf 32941386389)) (node (lf 16593399685296) (lf 7329778860313636) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 49102491) (lf 54101582) (lf 49102491) (lf 49102491)) (node (lf 25416263339) (lf 14596199980078) (lf 25416263339) (lf 25416263339)) (node (lf 114331) (lf 11014211902476) (lf 114331) (lf 114331)) (node (lf 51571114048) (lf 16240641863722) (lf 51571114048) (lf 51571114048))) (node (node (lf 7661178405) (lf 25809682456) (lf 7661178405) (lf 7661178405)) (node (lf 35395) (lf 8458018995867712) (lf 35395) (lf 35395)) (node (lf 64344805) (lf 6626088460504078) (lf 64344805) (lf 64344805)) (node (lf 211253) (lf 15968178829368) (lf 211253) (lf 211253))))) (node (node (node (node (lf 75399) (lf 211265) (lf 8388199470112828) (lf 75399)) (node (lf 23800925861) (lf 16513910193180) (lf 23800925861) (lf 23800925861)) (node (lf 20746823) (lf 16519547361352) (lf 20746823) (lf 20746823)) (node (lf 64868007) (lf 15962004811790) (lf 64868007) (lf 64868007))) (node (node (lf 37558923) (lf 217465) (lf 37558923) (lf 37558923)) (node (lf 8468059663) (lf 7892865451577374) (lf 8468059663) (lf 8468059663)) (node (lf 7825252091006094) (lf 55394360) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 12885191691914286) (lf 22858985514) (lf 12885191691914286) (lf 12885191691914286))) (node (node (lf 14588969297028) (lf 16515252389416) (lf 14588969297028) (lf 14588969297028)) (node (lf 25683650215) (lf 7472853348814888) (lf 25683650215) (lf 25683650215)) (node (lf 126675) (lf 11425701448712) (lf 126675) (lf 126675)) (node (lf 31780407) (lf 8386134664569892) (lf 31780407) (lf 31780407))) (node (node (lf 25677346447) (lf 13214557419544) (lf 25677346447) (lf 25677346447)) (node (lf 50690747) (lf 7894517940256822) (lf 50690747) (lf 50690747)) (node (lf 48671) (lf 6274107029604364) (lf 48671) (lf 48671)) (node (lf 213265) (lf 12942899703856) (lf 213265) (lf 213265)))) (node (node (node (lf 9710085) (lf 211277) (lf 9710085) (lf 9710085)) (node (lf 87595) (lf 26862443548) (lf 87595) (lf 87595)) (node (lf 28104298181) (lf 17072526508108) (lf 28104298181) (lf 28104298181)) (node (lf 32407670441) (lf 11428946791444) (lf 32407670441) (lf 32407670441))) (node (node (lf 37033092) (lf 26212341784) (lf 37033092) (lf 37033092)) (node (lf 10703754299202600) (lf 7894102402167838) (lf 10703754299202600) (lf 10703754299202600)) (node (lf 15192072781) (lf 15972895346736) (lf 15192072781) (lf 15192072781)) (node (lf 15195757137) (lf 16241729263666) (lf 15195757137) (lf 15195757137))) (node (node (lf 48053911) (lf 26221254714) (lf 48053911) (lf 48053911)) (node (lf 31748663) (lf 12806265531438) (lf 31748663) (lf 31748663)) (node (lf 31765065) (lf 8385993467518984) (lf 31765065) (lf 31765065)) (node (lf 33484826856) (lf 8599302482993188) (lf 33484826856) (lf 33484826856))) (node (node (lf 20003) (lf 7470652178059288) (lf 20003) (lf 20003)) (node (lf 25954186935) (lf 33333768246) (lf 25954186935) (lf 25954186935)) (node (lf 52803) (lf 15961736376332) (lf 52803) (lf 52803)) (node (lf 210207) (lf 8388197859500080) (lf 210207) (lf 210207)))) (node (node (node (lf 10228231) (lf 221525) (lf 10228231) (lf 10228231)) (node (lf 62215845) (lf 17067426214940) (lf 62215845) (lf 62215845)) (node (lf 8177645701663880) (lf 32271032416) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 8460291869348008) (lf 7329639273875476) (lf 8460291869348008) (lf 8460291869348008))) (node (node (lf 12852749) (lf 42768412) (lf 12852749) (lf 12852749)) (node (lf 16655124874386) (lf 7473264323501086) (lf 16655124874386) (lf 16655124874386)) (node (lf 43603) (lf 9638995040264) (lf 43603) (lf 43603)) (node (lf 15194169905) (lf 16793095694398) (lf 15194169905) (lf 15194169905))) (node (node (lf 14864921996436) (lf 14595423774792) (lf 14864921996436) (lf 14864921996436)) (node (lf 8471737907) (lf 15418957791278) (lf 8471737907) (lf 8471737907)) (node (lf 47643) (lf 8175711867140104) (lf 47643) (lf 47643)) (node (lf 64338621) (lf 8386822127777830) (lf 64338621) (lf 64338621))) (node (node (lf 5299825684777029154) (lf 12802243720216) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 17070649) (lf 27697650746) (lf 17070649) (lf 17070649)) (node (lf 117349) (lf 12116139991054) (lf 117349) (lf 117349)) (node (lf 220457) (lf 8175717504284722) (lf 220457) (lf 220457)))) (node (node (node (lf 9808654857) (lf 202089) (lf 9808654857) (lf 9808654857)) (node (lf 16243075667084) (lf 33317492764) (lf 16243075667084) (lf 16243075667084)) (node (lf 106063) (lf 12938077042700) (lf 106063) (lf 106063)) (node (lf 61707947) (lf 6697969839011860) (lf 61707947) (lf 61707947))) (node (node (lf 39660179) (lf 13770109259806) (lf 39660179) (lf 39660179)) (node (lf 30700069) (lf 44063784) (lf 30700069) (lf 30700069)) (node (lf 8600134121530516) (lf 8172963088050184) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 64875251) (lf 6626366291203108) (lf 64875251) (lf 64875251))) (node (node (lf 8194894349) (lf 55658068) (lf 8194894349) (lf 8194894349)) (node (lf 33738815147) (lf 15421642156078) (lf 33738815147) (lf 33738815147)) (node (lf 128715) (lf 6624438924614668) (lf 128715) (lf 128715)) (node (lf 199939) (lf 7331291494119466) (lf 199939) (lf 199939))) (node (node (lf 6587436553) (lf 39884824) (lf 6587436553) (lf 6587436553)) (node (lf 100933) (lf 16518473619520) (lf 100933) (lf 100933)) (node (lf 62245573) (lf 6626363338413070) (lf 62245573) (lf 62245573)) (node (lf 220469) (lf 16793084132408) (lf 220469) (lf 220469))))) (node (node (node (node (lf 83595) (lf 219457) (lf 8390123615475772) (lf 83595)) (node (lf 31319216807) (lf 12529507520540) (lf 31319216807) (lf 31319216807)) (node (lf 60661447) (lf 8458432386473032) (lf 60661447) (lf 60661447)) (node (lf 16270021193) (lf 6909075267811342) (lf 16270021193) (lf 16270021193))) (node (node (lf 40705675) (lf 201607) (lf 40705675) (lf 40705675)) (node (lf 14914706983) (lf 13215362735134) (lf 14914706983) (lf 14914706983)) (node (lf 107089) (lf 14523743364132) (lf 107089) (lf 107089)) (node (lf 12885122300288046) (lf 16378094476330) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 6565395) (lf 28505319470) (lf 6565395) (lf 6565395)) (node (lf 33199842983) (lf 15415736571944) (lf 33199842983) (lf 33199842983)) (node (lf 126663) (lf 8174200038640648) (lf 126663) (lf 126663)) (node (lf 64874167) (lf 14315683868708) (lf 64874167) (lf 64874167))) (node (node (lf 7824008820894862) (lf 15413589063704) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 8740697655) (lf 26891292726) (lf 8740697655) (lf 8740697655)) (node (lf 115297) (lf 6626088192068620) (lf 115297) (lf 115297)) (node (lf 211225) (lf 16241447170096) (lf 211225) (lf 211225)))) (node (node (node (lf 39129733) (lf 218445) (lf 39129733) (lf 39129733)) (node (lf 10492234942923786) (lf 30089960476) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 29180138181) (lf 65073228) (lf 29180138181) (lf 29180138181)) (node (lf 33483510501) (lf 21513662484) (lf 33483510501) (lf 33483510501))) (node (node (lf 20717063) (lf 16518886776856) (lf 20717063) (lf 20717063)) (node (lf 32397157033) (lf 7261196016713758) (lf 32397157033) (lf 32397157033)) (node (lf 29663817) (lf 28369254456) (lf 29663817) (lf 29663817)) (node (lf 15195755057) (lf 26348652600) (lf 15195755057) (lf 15195755057))) (node (node (lf 9855475836790792) (lf 17068651507770) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 16255315481) (lf 47737902) (lf 16255315481) (lf 16255315481)) (node (lf 56994505) (lf 8597237140579336) (lf 56994505) (lf 56994505)) (node (lf 33484296408) (lf 6626778876502054) (lf 33484296408) (lf 33484296408))) (node (node (lf 85667) (lf 22588444696) (lf 85667) (lf 85667)) (node (lf 13219823971486) (lf 7472306008916026) (lf 13219823971486) (lf 13219823971486)) (node (lf 124645) (lf 6697968765270028) (lf 124645) (lf 124645)) (node (lf 218399) (lf 8390122004863024) (lf 218399) (lf 218399)))) (node (node (node (lf 52236935) (lf 207763) (lf 52236935) (lf 52236935)) (node (lf 49636005) (lf 14182002491420) (lf 49636005) (lf 49636005)) (node (lf 61707915) (lf 14523467587592) (lf 61707915) (lf 61707915)) (node (lf 120427) (lf 12114506833940) (lf 120427) (lf 120427))) (node (node (lf 21258767) (lf 30107549724) (lf 21258767) (lf 21258767)) (node (lf 14968341) (lf 28495620126) (lf 14968341) (lf 14968341)) (node (lf 108179) (lf 11014210853896) (lf 108179) (lf 108179)) (node (lf 32409244337) (lf 16798732839016) (lf 32409244337) (lf 32409244337))) (node (node (lf 79387) (lf 27700010060) (lf 79387) (lf 79387)) (node (lf 8202774043) (lf 14595394670638) (lf 8202774043) (lf 8202774043)) (node (lf 6237280849675981850) (lf 7331424369671176) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 33616410812) (lf 8597104265027626) (lf 33616410812) (lf 33616410812))) (node (node (lf 31052353159) (lf 25004373016) (lf 31052353159) (lf 31052353159)) (node (lf 25954187953) (lf 8459667458015290) (lf 25954187953) (lf 25954187953)) (node (lf 27576869) (lf 5992632319232014) (lf 27576869) (lf 27576869)) (node (lf 204075) (lf 8598067411450930) (lf 204075) (lf 204075)))) (node (node (node (lf 27022135943) (lf 203117) (lf 27022135943) (lf 27022135943)) (node (lf 8468586027) (lf 16521157978140) (lf 8468586027) (lf 8468586027)) (node (lf 6020685853485732878) (lf 29967806478) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 12814822679300172) (lf 8597925945964564) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 47003283) (lf 15415081746462) (lf 47003283) (lf 47003283)) (node (lf 30702101) (lf 7049678807921704) (lf 30702101) (lf 30702101)) (node (lf 45591) (lf 12940772145160) (lf 45591) (lf 45591)) (node (lf 65922739) (lf 6626778608066596) (lf 65922739) (lf 65922739))) (node (node (lf 9998691925767180) (lf 17072546181216) (lf 9998691925767180) (lf 9998691925767180)) (node (lf 8809175004832938) (lf 16522768597038) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 113245) (lf 11015017211916) (lf 113245) (lf 113245)) (node (lf 207763) (lf 8175853869497386) (lf 207763) (lf 207763))) (node (node (lf 14103629321) (lf 8740313239693336) (lf 14103629321) (lf 14103629321)) (node (lf 5839625836689654788) (lf 27699223616) (lf 5839625836689654788) (lf 5839625836689654788)) (node (lf 60132005) (lf 8596688190067726) (lf 60132005) (lf 60132005)) (node (lf 219447) (lf 6909218880781372) (lf 219447) (lf 219447)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 198973) (lf 8598068753628220) (lf 4650039322884967428)) (node (lf 14107824677) (lf 33325903896) (lf 14107824677) (lf 14107824677)) (node (lf 28641168005) (lf 8741143242129472) (lf 28641168005) (lf 28641168005)) (node (lf 62771943) (lf 12251140482062) (lf 62771943) (lf 62771943))) (node (node (lf 13766479907972) (lf 204143) (lf 13766479907972) (lf 13766479907972)) (node (lf 14911036967) (lf 17074673999900) (lf 14911036967) (lf 14911036967)) (node (lf 32132931271) (lf 14521860114452) (lf 32132931271) (lf 32132931271)) (node (lf 121579) (lf 13078754262052) (lf 121579) (lf 121579))) (node (node (lf 22295061) (lf 51199006) (lf 22295061) (lf 22295061)) (node (lf 93751) (lf 13216708067368) (lf 93751) (lf 93751)) (node (lf 60951) (lf 6203737748031496) (lf 60951) (lf 60951)) (node (lf 65399539) (lf 12254093272100) (lf 65399539) (lf 65399539))) (node (node (lf 10069198377858062) (lf 62971971) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 96829) (lf 65073198) (lf 96829) (lf 96829)) (node (lf 24422941) (lf 8595176093132812) (lf 24422941) (lf 24422941)) (node (lf 222127) (lf 8601364872617002) (lf 222127) (lf 222127)))) (node (node (node (lf 68101) (lf 206149) (lf 8389849006002238) (lf 68101)) (node (lf 31319216777) (lf 14591099686940) (lf 31319216777) (lf 31319216777)) (node (lf 10890807817) (lf 32264740936) (lf 10890807817) (lf 10890807817)) (node (lf 6489413298765219880) (lf 7331425174977550) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 7118946179815563) (lf 209281) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 12869161) (lf 41442334) (lf 12869161) (lf 12869161)) (node (lf 15187877449) (lf 29974097958) (lf 15187877449) (lf 15187877449)) (node (lf 16524813913294) (lf 16241460828208) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 40185491) (lf 26220206134) (lf 40185491) (lf 40185491)) (node (lf 16930540709014) (lf 8458840408369192) (lf 16930540709014) (lf 16930540709014)) (node (lf 25473621) (lf 7330049980126216) (lf 25473621) (lf 25473621)) (node (lf 31779385) (lf 6909078220601380) (lf 31779385) (lf 31779385))) (node (node (lf 30249665177) (lf 7469964983286808) (lf 30249665177) (lf 30249665177)) (node (lf 8740691487) (lf 27696602166) (lf 8740691487) (lf 8740691487)) (node (lf 15491736383648) (lf 6626775386841100) (lf 15491736383648) (lf 15491736383648)) (node (lf 220441) (lf 7331292299425840) (lf 220441) (lf 220441)))) (node (node (node (lf 51714693) (lf 218447) (lf 51714693) (lf 51714693)) (node (lf 16105366963338) (lf 13218583964700) (lf 16105366963338) (lf 16105366963338)) (node (lf 31329723081) (lf 33340059726) (lf 31329723081) (lf 31329723081)) (node (lf 31332864681) (lf 16239310198804) (lf 31332864681) (lf 31332864681))) (node (node (lf 21243958406) (lf 42753052) (lf 21243958406) (lf 21243958406)) (node (lf 15449482771) (lf 25811255326) (lf 15449482771) (lf 15449482771)) (node (lf 32405562057) (lf 16246165788732) (lf 32405562057) (lf 32405562057)) (node (lf 15195230801) (lf 13494292351036) (lf 15195230801) (lf 15195230801))) (node (node (lf 9857679021582344) (lf 26222827584) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 31748649) (lf 14593515615278) (lf 31748649) (lf 31748649)) (node (lf 59093657) (lf 15961199505416) (lf 59093657) (lf 59093657)) (node (lf 128699) (lf 13078997004326) (lf 128699) (lf 128699))) (node (node (lf 44386949) (lf 17062862806040) (lf 44386949) (lf 44386949)) (node (lf 25684438174) (lf 7472855764734010) (lf 25684438174) (lf 25684438174)) (node (lf 118435) (lf 8386818638116876) (lf 118435) (lf 118435)) (node (lf 204069) (lf 14317562916914) (lf 204069) (lf 204069)))) (node (node (node (lf 52252295) (lf 218465) (lf 52252295) (lf 52252295)) (node (lf 62218893) (lf 50364444) (lf 62218893) (lf 62218893)) (node (lf 10891856397) (lf 15349711927304) (lf 10891856397) (lf 10891856397)) (node (lf 65919723) (lf 7330601346556948) (lf 65919723) (lf 65919723))) (node (node (lf 18702438766600) (lf 83484) (lf 18702438766600) (lf 18702438766600)) (node (lf 13388309) (lf 33327476766) (lf 13388309) (lf 13388309)) (node (lf 6128983214411523092) (lf 7328125834763272) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32407659185) (lf 11429459545124) (lf 32407659185) (lf 32407659185))) (node (node (lf 15482395) (lf 38979) (lf 15482395) (lf 15482395)) (node (lf 5660817894048293914) (lf 32241653806) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 113307) (lf 8317823746088968) (lf 113307) (lf 113307)) (node (lf 31769153) (lf 12942094397482) (lf 31769153) (lf 31769153))) (node (node (lf 15829951136902) (lf 7894513913724952) (lf 15829951136902) (lf 15829951136902)) (node (lf 25953925280) (lf 7261750335934528) (lf 25953925280) (lf 25953925280)) (node (lf 30722597) (lf 7329638468569102) (lf 30722597) (lf 30722597)) (node (lf 203057) (lf 13081949796408) (lf 203057) (lf 203057))))) (node (node (node (node (lf 83589) (lf 205119) (lf 8387374836385852) (lf 83589)) (node (lf 14105727497) (lf 13765120637980) (lf 14105727497) (lf 14105727497)) (node (lf 8036632260609156) (lf 33336389696) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 64872167) (lf 12938336301070) (lf 64872167) (lf 64872167))) (node (node (lf 71179) (lf 203659) (lf 71179) (lf 71179)) (node (lf 8468059687) (lf 6555859302240286) (lf 8468059687) (lf 8468059687)) (node (lf 32132404879) (lf 14525349788692) (lf 32132404879) (lf 32132404879)) (node (lf 121573) (lf 11704633152550) (lf 121573) (lf 121573))) (node (node (lf 20440228996) (lf 15419379335208) (lf 20440228996) (lf 20440228996)) (node (lf 5588619561984091174) (lf 8738940997632040) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 126681) (lf 7329637663262728) (lf 126681) (lf 126681)) (node (lf 33484557013) (lf 7330603494040612) (lf 33484557013) (lf 33484557013))) (node (node (lf 21650812559) (lf 11565283686424) (lf 21650812559) (lf 21650812559)) (node (lf 17070621) (lf 25012237366) (lf 17070621) (lf 17070621)) (node (lf 113365) (lf 12940773193740) (lf 113365) (lf 113365)) (node (lf 203021) (lf 8315767530480688) (lf 203021) (lf 203021)))) (node (node (node (lf 18092549) (lf 214345) (lf 8389851421921360) (lf 18092549)) (node (lf 15965644998792) (lf 24441805852) (lf 15965644998792) (lf 15965644998792)) (node (lf 5911824443228325896) (lf 54041676) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 6489413298764681256) (lf 8388193296097294) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 7608837) (lf 13425302336536) (lf 7608837) (lf 7608837)) (node (lf 17064489) (lf 24469072926) (lf 17064489) (lf 17064489)) (node (lf 13040392777) (lf 29976719408) (lf 13040392777) (lf 13040392777)) (node (lf 123505) (lf 12943194355762) (lf 123505) (lf 123505))) (node (node (lf 41758355) (lf 51211318) (lf 41758355) (lf 41758355)) (node (lf 17068599) (lf 8742239532539944) (lf 17068599) (lf 17068599)) (node (lf 25473609) (lf 6697143594672136) (lf 25473609) (lf 25473609)) (node (lf 33485089513) (lf 8386821859342372) (lf 33485089513) (lf 33485089513))) (node (node (lf 30115185310) (lf 6766964731039768) (lf 30115185310) (lf 30115185310)) (node (lf 8470158879) (lf 8741141899952182) (lf 8470158879) (lf 8470158879)) (node (lf 54885) (lf 13075507343372) (lf 54885) (lf 54885)) (node (lf 217373) (lf 8598067143015472) (lf 217373) (lf 217373)))) (node (node (node (lf 6907426824589445) (lf 214357) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 62218923) (lf 47737884) (lf 62218923) (lf 62218923)) (node (lf 7614145052117128) (lf 32267886676) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 33481396905) (lf 11289873106964) (lf 33481396905) (lf 33481396905))) (node (node (lf 27690344070) (lf 26221245468) (lf 27690344070) (lf 27690344070)) (node (lf 12806297306258) (lf 26885001246) (lf 12806297306258) (lf 12806297306258)) (node (lf 32271082190) (lf 5005819820644360) (lf 32271082190) (lf 32271082190)) (node (lf 15195218481) (lf 16380510395452) (lf 15195218481) (lf 15195218481))) (node (node (lf 29167530645) (lf 51216448) (lf 29167530645) (lf 29167530645)) (node (lf 16255308313) (lf 25789759534) (lf 16255308313) (lf 16255308313)) (node (lf 8741146621743256) (lf 6697968228399112) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 65923773) (lf 7331290957248550) (lf 65923773) (lf 65923773))) (node (node (lf 85543) (lf 8738251655375896) (lf 85543) (lf 85543)) (node (lf 17071673) (lf 17067426224186) (lf 17071673) (lf 17071673)) (node (lf 124611) (lf 8319473550413836) (lf 124611) (lf 124611)) (node (lf 200999) (lf 6697973865543730) (lf 200999) (lf 200999)))) (node (node (node (lf 10760713) (lf 200035) (lf 10760713) (lf 10760713)) (node (lf 12942928595084) (lf 27669338140) (lf 12942928595084) (lf 12942928595084)) (node (lf 5984022775292528652) (lf 21511579148) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 62772939) (lf 13076581085204) (lf 62772939) (lf 62772939))) (node (node (lf 18702447679496) (lf 12528863702046) (lf 18702447679496) (lf 18702447679496)) (node (lf 16019989) (lf 15415736556584) (lf 16019989) (lf 16019989)) (node (lf 32939281045) (lf 6624850704607240) (lf 32939281045) (lf 32939281045)) (node (lf 16593398636720) (lf 8174203796737060) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 49100435) (lf 15421668114516) (lf 49100435) (lf 49100435)) (node (lf 25416263323) (lf 16520352668718) (lf 25416263323) (lf 25416263323)) (node (lf 108235) (lf 5850382732893196) (lf 108235) (lf 108235)) (node (lf 26404414603328) (lf 16790399774762) (lf 26404414603328) (lf 26404414603328))) (node (node (lf 5513169417) (lf 7472851201331224) (lf 5513169417) (lf 5513169417)) (node (lf 101059) (lf 8739493974675520) (lf 101059) (lf 101059)) (node (lf 61196997) (lf 6696457205206030) (lf 61196997) (lf 61196997)) (node (lf 212277) (lf 16243057784888) (lf 212277) (lf 212277))))) (node (node (node (node (lf 83591) (lf 213313) (lf 8319479992864828) (lf 83591)) (node (lf 22726658697) (lf 17063668104220) (lf 22726658697) (lf 22726658697)) (node (lf 54366919) (lf 17069305272392) (lf 54366919) (lf 54366919)) (node (lf 60657319) (lf 16236883767310) (lf 60657319) (lf 60657319))) (node (node (lf 40704651) (lf 219513) (lf 40704651) (lf 40704651)) (node (lf 14914706987) (lf 8455815409192990) (lf 14914706987) (lf 14914706987)) (node (lf 8389164252632206) (lf 58540088) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 6597218146260130862) (lf 12942120613930) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 28493292676) (lf 16518890971176) (lf 28493292676) (lf 28493292676)) (node (lf 25683650199) (lf 7895065817026600) (lf 25683650199) (lf 25683650199)) (node (lf 108183) (lf 6626087655197704) (lf 108183) (lf 108183)) (node (lf 65400563) (lf 8597240898675748) (lf 65400563) (lf 65400563))) (node (node (lf 25677344399) (lf 13764315330584) (lf 25677344399) (lf 25677344399)) (node (lf 96955) (lf 8738942876680246) (lf 96955) (lf 96955)) (node (lf 115423) (lf 11288799365132) (lf 115423) (lf 115423)) (node (lf 215313) (lf 13080339181616) (lf 215313) (lf 215313)))) (node (node (node (lf 18098693) (lf 212301) (lf 18098693) (lf 18098693)) (node (lf 10488934797427722) (lf 19946524) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 31325523653) (lf 58769484) (lf 31325523653) (lf 31325523653)) (node (lf 33481412297) (lf 11703824700436) (lf 33481412297) (lf 33481412297))) (node (node (lf 73231) (lf 14590446446616) (lf 73231) (lf 73231)) (node (lf 50684585) (lf 8457052359783454) (lf 50684585) (lf 50684585)) (node (lf 25469517) (lf 29977243698) (lf 25469517) (lf 25469517)) (node (lf 15195757105) (lf 16791485081650) (lf 15195757105) (lf 15195757105))) (node (node (lf 48049799) (lf 14594750326842) (lf 48049799) (lf 48049799)) (node (lf 8739122729) (lf 13218583964718) (lf 8739122729) (lf 8739122729)) (node (lf 23368217) (lf 12250335175688) (lf 23368217) (lf 23368217)) (node (lf 33484826840) (lf 8601226628356132) (lf 33484826840) (lf 33484826840))) (node (node (lf 22051) (lf 7892864646271000) (lf 22051) (lf 22051)) (node (lf 25954186911) (lf 7050093540704314) (lf 25954186911) (lf 25954186911)) (node (lf 6381115388755739682) (lf 16236615331852) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 213279) (lf 8599304093605936) (lf 213279) (lf 213279)))) (node (node (node (lf 10231303) (lf 210267) (lf 10231303) (lf 10231303)) (node (lf 49632909) (lf 48788508) (lf 49632909) (lf 49632909)) (node (lf 8177645701662856) (lf 33344778336) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 8741766846058664) (lf 8596276678510612) (lf 8741766846058664) (lf 8741766846058664))) (node (node (lf 21241357) (lf 51157020) (lf 21241357) (lf 21241357)) (node (lf 8527424342803602) (lf 27690310686) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 109267) (lf 6624300948789256) (lf 109267) (lf 109267)) (node (lf 29663793) (lf 14319999819844) (lf 29663793) (lf 29663793))) (node (node (lf 14863981684872) (lf 15420057501768) (lf 14863981684872) (lf 14863981684872)) (node (lf 8471737899) (lf 16518473613358) (lf 8471737899) (lf 8471737899)) (node (lf 63051) (lf 8316449356544008) (lf 63051) (lf 63051)) (node (lf 33618516188) (lf 8177090283216934) (lf 33618516188) (lf 33618516188))) (node (node (lf 5299825134215644166) (lf 7471889128649752) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 17070641) (lf 8458842824288314) (lf 17070641) (lf 17070641)) (node (lf 28627557) (lf 12940773718030) (lf 28627557) (lf 28627557)) (node (lf 197931) (lf 8316454993688626) (lf 197931) (lf 197931)))) (node (node (node (lf 4758337233296296964) (lf 209257) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 16243074091148) (lf 38940) (lf 16243074091148) (lf 16243074091148)) (node (lf 14919441935) (lf 16383592160268) (lf 14919441935) (lf 14919441935)) (node (lf 8812479994762410) (lf 6909076073117716) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 40708755) (lf 26213914654) (lf 40708755) (lf 40708755)) (node (lf 30700053) (lf 7893828866436136) (lf 30700053) (lf 30700053)) (node (lf 8600133718083732) (lf 8313700577454088) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65923827) (lf 8596691142857764) (lf 65923827) (lf 65923827))) (node (node (lf 9996488740972556) (lf 55617603) (lf 9996488740972556) (lf 9996488740972556)) (node (lf 25145726619) (lf 16521157978158) (lf 25145726619) (lf 25145726619)) (node (lf 104091) (lf 7328126371634188) (lf 104091) (lf 104091)) (node (lf 201607) (lf 8175716430542890) (lf 201607) (lf 201607))) (node (node (lf 14105727527) (lf 7473263518194712) (lf 14105727527) (lf 14105727527)) (node (lf 11428729413) (lf 17068231530560) (lf 11428729413) (lf 11428729413)) (node (lf 62245541) (lf 7330050785432590) (lf 62245541) (lf 62245541)) (node (lf 210231) (lf 16795500060728) (lf 210231) (lf 210231))))) (node (node (node (node (lf 99979) (lf 222127) (lf 8601229849581628) (lf 99979)) (node (lf 31317118601) (lf 12804386476060) (lf 31317118601) (lf 31317118601)) (node (lf 60657287) (lf 8740319682144328) (lf 60657287) (lf 60657287)) (node (lf 16270021161) (lf 7331287736023054) (lf 16270021161) (lf 16270021161))) (node (node (lf 44899979) (lf 213919) (lf 44899979) (lf 44899979)) (node (lf 14910508559) (lf 14589757512734) (lf 14910508559) (lf 14910508559)) (node (lf 10892384841) (lf 29973573668) (lf 10892384841) (lf 10892384841)) (node (lf 32409245391) (lf 12255731147824) (lf 32409245391) (lf 32409245391))) (node (node (lf 8139287) (lf 83502) (lf 8139287) (lf 8139287)) (node (lf 25683644055) (lf 16515252394024) (lf 25683644055) (lf 25683644055)) (node (lf 102039) (lf 6204150064894984) (lf 102039) (lf 102039)) (node (lf 64868023) (lf 15964957601828) (lf 64868023) (lf 64868023))) (node (node (lf 7824008685366414) (lf 16513104885784) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8740697647) (lf 15417615620150) (lf 8740697647) (lf 8740697647)) (node (lf 12391577405141072) (lf 8385306809617420) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 213273) (lf 16378886647856) (lf 213273) (lf 213273)))) (node (node (node (lf 43324037) (lf 210255) (lf 43324037) (lf 43324037)) (node (lf 5372024291182003210) (lf 32241638428) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 31327621829) (lf 8740320487450702) (lf 31327621829) (lf 31327621829)) (node (lf 32407669449) (lf 12940775290900) (lf 32407669449) (lf 32407669449))) (node (node (lf 12336655) (lf 51195928) (lf 12336655) (lf 12336655)) (node (lf 32262677160) (lf 7472302250819614) (lf 32262677160) (lf 32262677160)) (node (lf 29672017) (lf 29980392504) (lf 29672017) (lf 29672017)) (node (lf 29679185) (lf 27959271480) (lf 29679185) (lf 29679185))) (node (node (lf 9857674860046344) (lf 48788515) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 17068585) (lf 13219120837678) (lf 17068585) (lf 17068585)) (node (lf 65385173) (lf 12937530994696) (lf 65385173) (lf 65385173)) (node (lf 128635) (lf 8174891259944998) (lf 128635) (lf 128635))) (node (node (lf 87715) (lf 12802238995480) (lf 87715) (lf 87715)) (node (lf 25819968694) (lf 7894518477127738) (lf 25819968694) (lf 25819968694)) (node (lf 117443) (lf 6909074999375884) (lf 117443) (lf 117443)) (node (lf 220447) (lf 8601228238968880) (lf 220447) (lf 220447)))) (node (node (node (lf 39657095) (lf 211297) (lf 39657095) (lf 39657095)) (node (lf 46484109) (lf 14594320924700) (lf 46484109) (lf 46484109)) (node (lf 16108059722890) (lf 15348101308424) (lf 16108059722890) (lf 16108059722890)) (node (lf 29153899) (lf 6626776460582932) (lf 29153899) (lf 29153899))) (node (node (lf 12851721) (lf 30115938332) (lf 12851721) (lf 12851721)) (node (lf 30700083) (lf 8741138678726686) (lf 30700083) (lf 30700083)) (node (lf 109141) (lf 5991119685426184) (lf 109141) (lf 109141)) (node (lf 32409232049) (lf 16386952846444) (lf 32409232049) (lf 32409232049))) (node (node (lf 8141339) (lf 28496930892) (lf 8141339) (lf 8141339)) (node (lf 16524801587) (lf 17069305270318) (lf 16524801587) (lf 16524801587)) (node (lf 114397) (lf 8175849306094600) (lf 114397) (lf 114397)) (node (lf 17212680288444) (lf 12254898578474) (lf 17212680288444) (lf 17212680288444))) (node (node (lf 12529537205382) (lf 7050088977301528) (lf 12529537205382) (lf 12529537205382)) (node (lf 25954187937) (lf 30113579066) (lf 25954187937) (lf 25954187937)) (node (lf 30726757) (lf 6203738553337870) (lf 30726757) (lf 30726757)) (node (lf 207147) (lf 8599304362041394) (lf 207147) (lf 207147)))) (node (node (node (lf 22722974341) (lf 207213) (lf 22722974341) (lf 22722974341)) (node (lf 6589011471) (lf 55617564) (lf 6589011471) (lf 6589011471)) (node (lf 6020685853485730830) (lf 15349981936654) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 25028950545484) (lf 12116681580580) (lf 25028950545484) (lf 25028950545484))) (node (node (lf 7400970914441363) (lf 15419376713758) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 30689813) (lf 7471891276133416) (lf 30689813) (lf 30689813)) (node (lf 42567) (lf 13490527963144) (lf 42567) (lf 42567)) (node (lf 8813030826419378) (lf 8174890991509540) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 9998691925764108) (lf 58803808) (lf 9998691925764108) (lf 9998691925764108)) (node (lf 8809175004832922) (lf 17072526508078) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 25475669) (lf 5780426305054732) (lf 25475669) (lf 25475669)) (node (lf 208131) (lf 8316591358901290) (lf 208131) (lf 208131))) (node (node (lf 7663276581) (lf 28494047256) (lf 7663276581) (lf 7663276581)) (node (lf 5840188786643076100) (lf 7895893671979072) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118375) (lf 6274931931766798) (lf 118375) (lf 118375)) (node (lf 198969) (lf 7331431348993084) (lf 198969) (lf 198969)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1349aa617285fa69d99e682ea07243ca1823b98fae850616f04888da6948479852c3760268bfa0e661232ef8d032368d0143fcefa6b59ace3309a4e3c8c4a23334efb6b382ea0dd8bf60e6804e022809a02499b26b199e63c88efa330a1213c8e18a6b34efb6b38bc223687da33e90fa43f8ef63be904a3c888060848166048a121067c2ea69883d20679a7685b9a8a16c85ba16fa14a6a999e66b59a4e0e384d2135a14266c9ace3eb8fb23308ee63bb8fc643c8f9e859a18e15a8cfa1978b5a2eb83aa6b2843268d618f0baa18b3669a61861d0f233e4fa33bd8fa185bc19e69d82ea698a14e693a0fe10c9a8a6b285b216e85be6a999e66b5809213484d666c9ace0488bae3648cc211e8fae3b990f233ea167236a0fa6b1614f6a2a14b16c84a26a9500f27589de29188a23ffc7e203189223088841333e1666a947a73308471067da8a861a14a6798376067a07237c9ad6178872e6a9419f85b9a4e0e4a14a67981f202483d20ba9a62183a1828508fae3b98fc63ff900e410a18a13584da6a999b217887a66b5856a0678e461a8827208747fb3338cd22bd419f35782ea698983a26f89de8539ac6058815e1f68da636087fa6b29ad2211819d862e16e69382ea860a1423eb8ee63f1a1860f49a626b3a18e6a986d26ae879a862618f6b383d20ba9a621e9a18b3668569860da4e8609a61861e16e693a14a67981f20ba9a620dda1121679ad66a285e26a984d213599b26b38122330847a3eb8fb23b98eee3f18f9e85ea18383f84fa18a9ab985eda8a07c837616a8dfa2e7859e02483d20ba9a6285ea17f10c862a6b29aba364879a15a617b18398d26359a360e980a202b804a673814204e8af62c7822d85be14a67981f20dd84a26a9a16e85ae11285a616f1289aa60e486e21bc86ee120848685b8df285a617715aa1733e691363f1616f6a9a16285adad6859c5e26a261630dda07207c809263498d685787e62bd89da08b615f2e9804a0ee8ba60128e3e09b8655856c83e012614b852a12369384a284861571779a89854c03612085a9853c7ae1c8614b8529a89850e14211c99b233084da6b3614b11a82ea69885de6a984d213599b26b38122330847a3eb8ee63f190f285184326b28bae3648cf5851c3d2698a0fe36687b215a6143048846d84fcf9e84ed13a3ec61373a99acd84ccfd2403612f1f7809a2fe881984ac7de0268bfa20761271f7809a2fe88213f4d1363eb4f1b44e8fd10bac4c212e84be1249ace6a999b269382ea3c69ac66a2a122679a12608b89de1789ad5849c1f216c9a75848da8a1779aa5847c3260d4611b43f8d01845cd0205990fe69ad0ba3c84f1f2c789e93c6c4be66c80661309ace2368bc21f684ba6a9849269382ea0488cc20db83763c6839a2de8bf66b58d0243c90fa3b98ef63eb904a11e88061a986b62709a7669a99e53c6c4be66c84c26b388da2f084ba1249a4e330837610a844668d9a8a6b28c063c68ee643c8d013c6dace66c8bc21f68122330836e6a98fae436847a2db86a61ad8de669d85aa07c85de67942eb0488cc20db8376006804e02680926b199e61f68bc223682ea0598f1a3c78ee63bd8fae412847a20186a61ad89c269d9ad6844cdf216a610f1f09a01842d0fa841d11e3e25ac307c8df21b685a969ac1f216a5a5f3c6904205982122015a5333e8fae44d90f1692c8da5fb5a3f0db80ae14883ad674cf26615d1423da419f303a0ad066c19a009819d60ecdf23895823615982260a894660e582325c895a608585725e89662549855672c0aa30183ad566d59a6729a5e14b9a69672c50213e9ac1566da3e6948516692552332884462f584ed44bc14a2bd512b2858a1204e81422bd506304f8cd61234f0b3c29062674852a6945063150852e66f4f0b69299ca14c9ac132dccb6548959a30f95953c1d12a44b8f063c290623d288622828285840d11a41860ff68d9a6213d9a4d32dccb654c8c3a54b4cb73108c465714cb332d8b7232c5dc32cb89ae29d8a453a5c3ee0f59a21221c36a0d9836e770486f221886e2914d4f3388d4d22bce963a48ba50b5e0b20cf82d601248a322b8a1a22860fb1f789de2fc882183dccde3368af583cca960ab60ef2a582b183ad0c2317d13e4264c5b3178b5a31660e72c389ca0bca0e342791263d660df2c182f22cfa0db3d5913e43060d71c786861ed60d322c88dd423cf0a42360cf3a38ebd832da2669583f66994d57338848d354cd562e08d51831c28a830cf6a4508f3982fca9a0ac46fb0b2871a1b342b733a8af50a9c2b628882a51bdc6fa2bc86f582eccc233d60b73008cc634b60b309782d20cf60af2f68ca182ac56625c816207560a72ca82be82160a33438d1e2e9609f0b68335826c65e1cea0971618621824ca3a287a08f04088a5822c5861c48605821c74a81f608335d8d6a80b572f8208682199972d820d3d6197939d81fc24a0c2607b2c0896e237607704b81362bd607307c85a581bc3660e2606b0218169) (ReplayFast.packedGroup 6 0x3e091363eb87a684d4b5f0678b5e68759b31b4a191635ce5631358d30e0a145371ca922914d032a682ad2d7cbd239e9ac51b6c6da867486f37d8e6d1decdc62f58c1a10e8ca516ada8a0679a1e17985ea67991026b54397864849669384c666c819e68783661329ace0188bc66a283966b2840e0e28f8a44790fa85a439716aa1921259a4e13199b20679a1e01884ca6b38cc22f183966a2836663498d62d786d21eea0fa68d83da0e28f8a44790fa1de886e3409ac583ec38218a8c1a10e83c12d7e1921259a4e6a283826aea10e2d79a3614aa0f916ae1921259a4e0e59a8a0e08a1e2908df60ab81f216aa0721b4863a8439a351dec25218b877921bcbde1f7886e204881a2a080960ab51030e0910183edad26735a030e0a152123459f33284ed11eccc614c812611d43976809a3616780c20e59a8a0679a1e11ea19d6b4cc1a10e8ba90e5da8a0e0819e68783d210383960f1447b8659a4e13199b2048819e68780621329ace3308bc66a283820d9838a3e091363eb847a1a9a1a684485ea6b5459f6809a368659a4e0e099ce83e852a14c9aba6b4862a30983ce00aa18e6a986d216760fb8659a4e0499a8a0679a1e8679a0268da1966939a8a0679a1e0d984ca1318b5e6b399b218a87ba2f18cc201884763ed911e3e2838a19f866259b5a038659a4e6a2819e68783da8439a02673812614880ae17985ea17699e66b59aa637ca0f9843c19e6879aba147a19e2d7c19e687836613284c66b38b5e66c5a03843a11e68061bb07ca1b70e0859d86ccc0e35261af049852211d61ab0e085a9869c19e6879a8a07c85e667961a32c589e9867c5da6a9619b0d983da14e83a9865c496864daa6863c19e68785da6a2618b3f48f81860c012063504f42e904d85fc6f23e04b5f33081222d78fd211d617b021821d85acd8a82e4eef3588eed855c3822e08b920f3802a16b614700980360f38b8616b60fb07c83820679a1e0d9a07216a860e1a986da0e99a4e3e7a13a11b4fb30679a1e013807201a9ac667989de07c822d3bbccbe33d4b5f048819e68780626ae83663e08eee11d846e2d78cc21aba06e6b39aa6132a17d3bbe0fa68d8fb23bb8f9e3e0819e68780626ae819e6878366851a06e2d683aa1859a89851c19e68783da6a2614329e8a4583ecf820679a1e018837a83e9aca306a0fe69da14281ba1466b1a16a6b3a1560f4819e6878df285e8dc685fda620ff9a8985ecbd63298caa398889e1f8a0a185ac7da0679a1e3e0806281b83d243c904233082ea236a12235787fe6b588462f68ca9851c19e687a1466b59a8a17999e6859c1f2858c096277822d851c19e8519a1d855dad6851c5ea6a261430679a1e2f18bce2f49ace6b59ac637c87de82860ff0679a1e16d9a8983ecf820679a1e0188bba81b840e6a24e7b025a0f939ace6a2878e79697cfce43ad11e43a5a530b882de01250ff03083cd3e6cfb63e89a3d3b8cee20034f4f14585693baceea003432f0cb818d3c8cd7a3134f0f3398af53bed11e43e4ec33c38f4d3acceb22b28ec13bdc0ce2914ee73038ca9333cc0e32948231f788212f2ccf615a86ee43d42eb330836e04888da0ba4bab03083c51bbd13a3f243973069ac90bada5211d419f0dd86ee06786a63e683960e6801a0ba9ad63bea11212a84d669d9a4e1ad9aa50bacf9a0dd83960e68092679808a66c804e006a14a6b187da1bb819e1a982ea2f285d617e9a766a9859e12884d68609a4e6b390fe04888da11d8fd269743972fd9ad60e599b21348ccd0e5cf9a2fb8f2269382ea6988be26b29ace3648bf66b590fe0e58baa2dca14a6b187da1bb837601981222368cfa43c90fa3b98ef63eb904a11d880683f89be27083c6679900f00a822d3e6da8a4039a761bb819e1a983763e69ace1359aa617785e26799ad6440c1f28444f9b4039a764409a4e1bb819e1a982ea0dd8cc23e69aa613499b2048a1426b585ee67981f2167a18211d8fae3ec8ee63bb8fc63e7a179850d102693900e69d8f9a6a984d266c812233083d21bb819e1a982ea698837637c85a286084763eb8ee63f1a17e851500f6a285be6b585ba67986ee440819e69386b66a984d266c81221359ace3309a8a1b09aba0e383920ba9a620dd98d2635a16685084326b28bae3648cfa43c8ee63eb847613f85026739ad20308c260f3863e190900e8558e2639d8a9a08c6157378a14f2e48d49850da4e330a0fe11d8fae3b98fc685151031289aa63e6a14e69d4f033c091013e6cf9a07ca1553e6c6ee06786a60dda1691bcd1363e646ef0dd836e0dc9a4e69da1426a283921289aa617785e26799ad607ca11237c848212186e21bc86ee85861430db9a4e12a8f233be8f226b5419f06783768508bee0e684d60249aa6855e1566796143067a14a6b187da0dd9ace3be9ad62ef90fe3c89a4e850839a013808a02499b267981222369a5e3f48479850c19e3be9ad63c89a4e43f9ace2efa14a6b182ea69883762de8be26b28d9285b99b2)) (q (ReplayFast.packedGroup 6 0x4484fe34498fe13bfd13e3bf506f44f906d3f7d13e3f750af45090ad401d1424015027409914d436d02644550bb40990ed414d0264144f1742e8f15407d112407500344490012dbd1362db4ee344d8ee142dd1364414b6f4368b6d42cd0de2db4abb42d8ab942bd0ae2ae4eff42c8ab9003cefe0034ef33bc800d8e7cc060ecc36a0ec639b092830b2ca83098e5ca662cfcb222cf63930948335821cb2a821480b2c788098c9ca9a8c947a70de87a511ec36e11e4bab0de8ba9418c37e418583b2fd9839844c3828444d570df8d550e6c3760e648131f78811207c7de2074dff26d8dfd07fc9ba07f43cb0de83c90f3c37a0f34b532cb8b512d3cb2e2d34b4b2cb8b490f1c37a0f143c30de83c10efc37a0ef49ef26b89ed279c9ae27948bf1f988bd205c7de205481b1f7881924acb3224a4b572cb8b55210c7e2210448f0df848d24bcb3224b49272cc892524ccb3224c49372cc893516bc38216b45a70e085a5168c38216860730e0a0718e3c25a82f433b2cd83390cccb360cc43372cd833589fc77689f5ad30de9ad182ccb3682c638b0458cb2699638739b8e6a2788e2e88d433f2cd833d8e0c832291637f1fb885d8dec3062ac88f508ac02a08a63772a48c92399637301d81058dbcb8632946270918625202c9ae38888098dacc1232b63672cc882e291636317b85fe78c635f21d8a458d6c77609a864d8d5c676091a169412c7361bf4efb33e8efa412507b43490798d4ce0239a619320aa0d2217a19241b634f2f88ca98d2c25a0ab620788182798d1c34686f63432ca823e0c2633f2c3820a882633b3a28e862e9505f449905d272c9aa082a20a83889c9874c0ea1a5a32d342cd123424f7b3dea1d21ed6337882a3338c187b53d9d03e3d9632f2c3820a09ea2028824f5744f8f5689d63032c6a301342cd0a2e962a72c6a24d19bc66e8a94fd74478fd58cacf5a3d08279843cb0e294a10d8c9ce3639d63230589b258c7c28e415631b0758416073631726a89c98c4c1620be630f22c88e18c2c2062c38e0685a630769d902d8c0cb2e0d48b4d8bfc82a21862fb0a38f2589ccb1289c4f1f29f8f1d8bdcb0e84362f32a68e6d8bbce763058a458bac7ee21662e72f58ba58b8c23e0a049eb26b8b1e27a62df03782898b6c25a83b607f2ca875e81f62d72c4816207782fe8b4da763ca62cf8408f458a8cb128a850a743490a53cdd03e3cd62cb09e907f3d08f2d0a3d14241f427b0a389fa09e62c72c6a2532cb834689462c32ad8aa60bd62bf3d090313c7c9ae3c762bb2558b062c888b28ab8f263cc9142446907e43288f627c8b3d8adc9fa27d86258acc9aa29582123818b0e27362af058894607562ab3118a6a039882a25488618a9c54a1d187b58a8c1620bf629f2888a4239b49e338c8c62399480b20289e18a6c36286f6297081a1693c7ce1a3c76243296a2418a4dea62349b39832de7e108a0c98a3c2060a0628b3448ba58a1c20a0bd6283880828189fcb3609a82da0cf627b30e886189dc2ca1c682060bd627305882f189bc216012626b3848ba5192c2122c38e0684346471918a42192626708fa169898c25a2a082a9897caca2b386fd86fcb3686f625b24581991b3c6221b38ff2402d13e402625726a87ee2714fef4508fed894ca8e2d349eb2a089e9893cb2e2638a862d2624b1709d05422d11a42262470388289890c20a0a05a632cb9a61825ce2a19aa09588fc5861be623b38d8e6d88dcc7a88b8ba5879c72a8796233038827d88bcd0a3a28ead827cb36827622b29789762cf609f1dba09d868c9ae8684f7f40f8f7d889dd7276885ea74262232bc8eb53fdd1263fd621f4318f434498f41886ce3238b8ba5879ce8e3ad4f6b8798f69885c5327d6621326b89e9883c9ae27850cf43490cd882c2ca1c582f5881c2f6880da763cf61ff0af823e68d8309046e0c20a04117045801204661fb2c68eb587dc21284361f3082a10f26aa10d87bca9a0aa61eb1998621879d14242f61e32cd877209a8335877ca9a83e61db2cd8346698616b29689aa85a61d7433a1d34349039873ce36872ca923248e75871cc9237861c306982f186fc77609aa09d847cb2e84761a720b88a9867cb2a1d082ce0c2619b05880e26696197219909b426a19344f905983fca9a83f618f08482f5427d126427616b2738282851d09a44f8f3d84dd09a44f8f6d847ca8a698610f273909e4498f5a0bd60ff0d082520aa60fb09682a96b5c1820765acf3838e162e95ac74348f7969dd13e3d55a632c68b4d693c2be8299a370bd9a1f3da91423d459e729f8e6d0e2c0720e259b330b8c2a29150ff3388d492eccbb23928c4d2e6cb9a2e080b60f14f4b4348f493ecc39683f9a753ebcbd63294f8b3e2911e43e8cf516acd7234a43970e585a91bbc01205a46db1bb8f850e5da8a0679a1e0e586da6934b5f1858c0a86647a730690fd0e5e19266c9aba0e59a6213e86a60e59a620679a1e6a283fe0d985e617a99e66b58fb22d7838a) (ReplayFast.packedGroup 6 0x993e33a3ae664b04a8195915e4568906647314a64342e8f95216c7ee20a8afe216663f1db82da1bf4a3f2888a3e229663b85f83ad98dd3ba1d593a198ccb923894623171862197ee63297e85ce1719d0998cdc7675785f274063ab94a87fd8e8c2d28ea4dfb1688dfa37c8eb52c8ca4e2c3896e0588b3e2c890c22ac906e31788e28e889cd963c15e963662f0818b068a0e28289d662b245899d989c07605a66233b19409987ce8e986cd1a3ae5ac78259ac691d66173a386fd984c2de16965c7091a5c58f1c2668f1660f0589af9982c24608f9411941ce2a527485b834a50641c905e39288598a5cb0e091a295981c2be8d066033468eb1825c24a82565ff22f8af56b1dac63fe48e72c287ee23965fb71f85c271960971d5a09597dc9ce3f9cfe618165f334684f197be57e3288b86389422b0048229899cafe899411b08f811a8d065eb2c289cd223c88e21c8a45305cc163048a45979cafe2736197258a195978c23e04665df2fd8e25976e33a95fcbda95f65d73b195c9974c24682565cf0918281972c7ee8c565c708f95597e8c98a2d450a71218ba53f9d0a63f949c373189c27e865c31408bc996fc56a6eae13a3f259bb6b699ba06f9ba996ec82e26188a996dca622c862db040a2d996ce55e22665af1caa58195ac20695a65ab69d82f9969c0de66a65a33daa549967c69e08cc0de09e422708c801a089659b25b81622c865972a48c92226659330683cd8d8ca8a88e61c308f82be296820a2c3a362273909642a98563d9a1c20c163a3380a3a184dc30a84d89cd963c16205587fe962d052003658704f8049960c76a1f2657f2f58eb195ec55a076657732789a595ccac62d2439f034839e118656f083a56b19982818b7c69e8b765673fb8f39958c0b68dc655f0208821956c7e62bd655715e87c9954d0ba003654f03981d9952cafe2cf654715181dd950c75e05f831194fc75a0c34c8f31d8c8e2e9653b2f98cca2e96473060a47223e65373278e7594cc182073652f060830594ad0523e5651b294a519949e2128838eae086a5232fa8819947ce2a19a8e59946c7ee084911d945c97222c81820c18f6e3dd906e42288e235988f9944c16e1cd8339943c2be0c248432108a45942c1828f848e7271a3ce23965072c2a0d28f389c5940d0923df830d93fcf52615828e91ee47a0c164fb8ab8d6e23864f72fc88116edc1826ed64f3344881992fcb1e386a4bd93bc2020ab64eb09682b1939c82e24964e38ce8ead937caae23864db0af82f5935c0f20958d01934c8b242b64cf0238815932ca9a92ea4c729082a9930c08e2fc881d92fca9a8e164bb2a6a4b73258e7592cc0c20f364af3da8b3d92ac59a37f5b930589b91929ca1a28f82ad928cc8a2e9649f2cf90c2317a2b1926c10283c6497094835d924c96e2cf648f29082b1922c2520ac648392089cd921e316920cc5e91fd0c22cf647b28288f591dc7560b3a39991ccab20c1646f20b899d91ac0b611564672a1898e2d564632c6a445917da760bc645b3a38eb9915e21e87d64531fa88dd865c7ee2c2a1968c5644f0238819912cc9639a63638d889cd911ca862d364431fa8202279643f282828990ec3b638f8c3190dd0763d764333278c8a206622b88a827990bc0b2042642b042a42700a821d908d08a3dd616b083a169907e1f2229641b2ac88dd905e14609e641322d8d3e249640f43b90e5902c2da0cf640701e8109900c036087509b219909a27163ff3b88f818feca7e3c78e1a080a20e09f87ea8fdca0a21763f320b89298fbc9e28fae33a3ad63e709186660a263e320a88f58f7c08220563db2a28b498f5c23e0af83058f4d0be61583058f3d07642863cb29d9a618f1c25e01263c30cc82da1df63bf2fc88198eecb1a2d463b722c88f58eccab223d63af2eea06d8eac25e07f63a730983cd8e8ccf23ac46bf1af90ad839cb12082a2421fba0e58a3ca728a3637b2f788198d8e14609f62372c58a762d2622b39389cd87fc8b223c61f72c1a39587cca3a39d61af025881985bcb1e88361533868e69839e1468c560df28e8e71822c82e22659cb01e8082279426f09b80bb02e8a45548cbe62fa8e6628e8899453cc6288d51435488cb144fcb268de513b2f0a16d44dcb0e87d51272caa1fd448cb0e87c4f0729b8f050b5cb360b5511f26aa0e52c8cb2283745ab30085a9446c65e822511717ea361444cb2288a438b2f483893bbcbae3bb51070daa1ad3a5c3ea3a550f700ea151434c3fa672503f1db954d0c3cb2a0c343a70da83a5164c37216443af0da83ad0eac36a0ea44770db847511bc36e11b44730db847111fc36e11f47ff1f687fd200c7da20048071f6880523dcb2623d49cf26a89cd271c9aa27143172ca83150c1cb2a0c143132ca831123fcb2623f48f32c988f123ecb2623e4fab40f8fa93fad03e3fa4f634348f613bcd11e3bc50b344e90b13bad13a3ba504744e90453e1d13a3e150ef44e90f541dd11a41d4f334468f31437d126))) (q (q (ReplayFast.packedGroup 6 0x2c807604358f763e98f629151e326a8b0a3bf51b346c91b6012519b466919601251df47791e201265cb2c2a5c94d8cc3e30e93619efc73a5574ff31618ff18c4cb128c4656b091a5698b7ca728b76197294a195548cbd654867479ef96b59b6c07a9b66563103a745920cafe920593717b9935950c24a95064db2c1a4d91b2cbf21b24faf10da5610e2cc0e3eb43670d983896b0c3826b064872938afe9216143094a141207ca7620766c72a3a6c595ecb1a8f6480b29e8809850c3428275ff726ba14179bc0e295e52371d5875a48d5e4379b9ff617885f67905ff77f7a03e17a9e5979bdff679b85da80f684f29d8b16883605f8169f6235ba05da12e6a273985b672b68473528935a08caf23ae4a9f2a78a45689cd264904e97689a8223a59dde1009a39a10c7de1f88a96229683f28fa0eda0ec57a1f546e71b98af584dddbe138608f2a587de1f88c9a8235ee72c3a1354aedf4a70e84fe7b952a724ea5964ae894225792a54aed2ba25292a1a0dd29e3b39315a08da266999dfe0f79e7d965c7de1f8a595a01e8063b48ba69ffa821a0cca9a26c87e238da82f0968a45a09c25287b68232e9929e1f79316475a71e2c192f2084a8227c390c269da8264a1a82b1c682ca0bd68271ca8b224b4682325a92d1a07e1f6836a275a06c20e08191b5968e5a20c2613708482be84d680b1c7a809a05c7de9c7681399b8af5a03ca9294d680b0848b0e69368074c08ba5a00c56e0e667ff3b19301822d2d24ad87ee4bc4ab7261a089207cb1627946cb277881d1b1c6ca2ad86c5928cc72928512329691219fecc0e3368ba59fdc08e9fccbea20867ef5f989665f567eb4309f0d9f9cad63ae67e30e0837e1c150d30da90d19f7c0b604167db9908c4d9f5c08e20846bf1e486bd9f4cc1a0f063430b3a341216ca6a21667cf3c58f919f2cad63ad67c72258ee59e2c89604358f306098f19dccb369e2a7c69dc958d9f1e78a5cc42eb2f082e99f0ccc211d67bf9d98b36563875a5e167bb30983c19edd70e9ecd70a3b197019eac0c20ef67679d9a7a95b7cb322cd954606096dd5a8c1825a867af32f8cf99ead69a2cd874255360b723ba0b59e9c07a04367a302d83c59e7c0b60ef679b02da79730683c59e4cc0e0f167872b58abe986593335e85691afe78664c46bb1ae86bd9e3ca5e5f4678b2cda78a5c78742557678b2cd873a1d295759e1cb2e9e0cb360d7677f0ee86519decb361e1677702aa7499dcc7565e1676f30983c59dac6160ea67672cd874e1cf95750ecc0aa0ec67632cc8b36066675f22589a19d6cb32354675733184759d4cd7a3008c519d3c0ae14fa74b30283ad952c1825b960573388c263565f8304f8d557d7c2be2c182f17c3ca4e9525f0342e8fa57aecc262ea59832cc8b3604f80c2068461f1879982657840664f594b2a68e7564dc5de1799e61187c61e65a840e64d461f0ff841a65244fb13e9f5e7ae852e7e044fb13ea0561409f0113ec4fa1459f0d186c61e28386199d1c4061049a55044ca922a681119d0c05a81b673f03380c224a673b8428cf99cdc06281b6733220a12d2d6cb5a2d88cf9730e73273085f2783673317185c272752bf4b092be012672f37c85a572adcaa7389e3a1739f8d9cac0769a25cab72a9cce1799e1d72ac5b616e9ca99c9c1f618b85a59c8c9a6249671f29f8b1e386a20d9c6cd4220e892594cc94694c6717273a0e289c48e729488e59c4c1ee04e804976fc48e04c84f176dc0822f7888a2065d5376f9d523649db59c3e70e78f9dde0fc9a219c3e70e0f6840a68e670f6a383de7a4670b2c788219c1cbea2fc8eb19c0d4d230f9445216c95e21666ff5158c3a51166af2129829689da2610183ee1079a09689e6ae10483e268966af9ab9a0d860e18205a66fb00681699bdc1625b366f35159656593963e25b821292066ef2c78e259bac16a13b66e77ed86ae7b166e30f883ee77e4faf36c8fad9b7c31a04e818d9b6c29a04152d713087c9253d2f64ab894e4b56483293a4819b5ce566d65efb7be86c21aa9eed7bee0021ad9ef99b4cf3643565a3293a5a19b3c71a44d66cb05881dd9b1c34e6984feb3818fe99b0e57e32966bf0828b2196ae5aa3db66bb0829cb99addf127cb86c27ac66b369d82ed91fda7691f4feb8ac821242a8fea18266af0fe9dc5825dd7616d9d0d3fcc2ce82587563fc66ab091a62f299a62d9a9c03608b66a39a8a6a678b85ee72666a717a85e673566a37e69cc217f9e0d6d5c5ea6d55fc39a89fc23939f919a8ce563929f9992cca56192500b021822d3fccff240286c50bfcc2692c42ef0bb8aaa0bf669f2c78d123888ead9a6c8fa9a5caa22cf6693326a5b99a3c08e9a2c12a05a668704c81699a0cde22458dd599fc09202689e5917cf6e0588b12917667b29c828199dca762c5a667883a66688466738288eb999bc2da0d5666b884a20e07ca667025821d998caca2b38701997c16225981cd996ccd222f665729e88a9994c08602389e5) (ReplayFast.packedGroup 6 0x1a1972daa8c206449647b0a3985691e48fb22c894606188faaa7e2fa8ab68a7a2993e9aa6c1ee08769a325ba4ae9506267255aa5e899831342f831193ec8b225181822c481620af8306a688f6e3dd906e3cca4f911bc12611b6a971b88d5557ec0de57e6a93a8797d625e9809aa3dcda73985f67276a8b2c78e1a87966cf0b2a6cda34c6462e18e3aa346a870b387420c36a831cd830da9fc25a38da865a80c65e1ed68cb324a325a1cd7aa1d097f9a1aced262767bf3b497c10c4c3120c389faa8064730a3985691c654f157a54d899cf76899908a27c88fd9d9e8729ef55232a49521979ca4e97967470b7a869271ca4e27164ab38ea4a9972ca5297261579d9a74533acceaa3258d318a86e2634a15612363fb2c7a3f99c5cb0e9c565272c7a525426ca5242660e7296a0e5864c93e864513b0db9139a9ecc6e39966972978976060a695a9cca7ea9c6a7732788a5a9cce1a88e61f3286a1f15b8c18205f96e1a9bcc2643f6a6b1d29759a68c182a6888f9a99c43a15f669720aa695a98cc7a39c6a5f255a3b1a96c6667996a57083a481a94cc9239a513f2558182297911220a90be9a5828e44f6a4f38c8e75a92c0222e96a47928846558ac0e258a6a4331b8e75a8fc6d21956a3b0389635a31c59aa315c0b6bb81be7026a3726e89b61696a3303786760a26a2f00c803e1f8818e24a6a2b31e8e698ecc28e61581820c4830e282a3b14e5c69219a9395a55c17ea554c6731f8c65a89c75a5c44c673198ba5956c9b29566a230a68461a87c97625f97d9a86c25aa646a172df8b9e3896a1326d8e25a1ac596a1a6a0f03da0f1271cafe2716a0b326889991cc18291c8a0a23f5e6f05f9e6d7abc2ce7ab66973dd985642290be9a588f5a81c9562c08b3e42f98560a3a53d924cb029246a032aa8b3d94fc8b291ec18291e62673dd985642290be9a65eaf05fa53d799c20e8995acb6b29e660f79eada7fc83a29169fb1d782be8e669f7836a4d9923ca1e92369f308289cd8c2c23e1a4a309a7bc01e010821d231c8c647869eb88489ee29ea12da79c6921a3935da78c09208b69df1fb92c5a76c6f20eb46cb02586c9a75d0da3e969d3279a3be88469cf43b9109a72c74a52769c7092874a0c469c3384a4a9a6fc3ea9dd69bb08394fda6dc3820df86f5a6ce70620869af024a891a6ac82a24f885da69c08608869a34248f7e0c1699f1d696b5914c8b291457d325797d1831c23e8318305a66c0b201263078c182f9a65c1621fb911d3bfcefe0c369931e1864da63c0c2063698b9948169203c80e672a65299f809d90dc8b290d88dda61c20289869831a6811993fc18222ca4fe0be697f1579435a5eca5638182be084871e8bd694f22ca94da5dce3e8e069731579655a5bd9ca0ab696b2fa8811926c25a926696705f81824e16963262a2358bac9628ba69372a1a935940c2ce1d08182940a509a4fe12ea4f8819a57ccea22f695b251a0d1a55c552075695380488da6e0694f25188f5942c96622ca509a52df2a1269ecd868ca7686869472a1882e260889da50c966077693f2fa84e1a4ecf26076692729da652a3565b38cea925908c98220b8a8696ca4213bfd9d207549ff2ca88b206089467ed830627f8efe3db69372608b49a4cc74e5c0692f1d3874a59c692b3888d123af69273ae8eb6384a0a1a48d7be1d09811a47c08aa24691b7f985f27915cc37309e327e185ce73669173098461a44d9b20f24e432e28b9e390a701328cb7e2e28ca1a43c4521e98465a11cb8a1f88b961f9a845a42c12aa4069075d8875e5c0690302c818da3fc6561918e3a86a536b0399369a3ec56e1f568f7220887e8498465205c816204a12e0208bde11955fb03895f9a3ce706204507f41f81d9a3bc0920e668eb2258cb1a39c12a06368e307ca1a9a37ce3e38ea0a1a36c3be0f080ca66c68d729da1a28ef881da34c3c6032864da33c8826728819a32c14a123483720d9ff582bc3760df84dd323c466323a0ada31c382165a15da30c88e26968bf22d8af5a2edf2a1719f1182bc4661148c1a82b637b21fa379998c49e99868b705f855a07568b32fb8399a2bc5761f540fb20d80fa22968ab02c8105a29d3fe1fb93e1a28ce2a5d942631918656098a1a99f5cbf29f5689f08fa52d18cc63218b8a45285ca162bd689b1fb92b9a25c4821c068932fd8399a23d7be1d69701a22c4e23a29dbd91ae46a119688715d87c991ae46a042646f1d69391228c8a691b88a1a20c436a1fc0b6043492f24b893620b89a5a1ec0e258c66332dda631a1dc17e0c368731d287425c767bf9ef9575937c012005818d908ca86260a1a57edc8b2060830690888f57bfcaa69375ec77b19efe7ed86b68015ec7a1c9ef21aa9ec5a1cc6c21ab9fad9c0c7e226c8a459bfe702311a6fda1bdf3270088ee7cf686b09381fd931ca1e93168670e0837a194686328a89b6a17e1aa194685b7d29f4e2329f55a15e0067fe88ca7ff67bf1d0a7bda14c8aa2278bde20858fb)) (q (ReplayFast.packedGroup 6 0x466c7b0d4a3c9875c7b68759f0d1b3c9f61b36c771548186aa7c82aaa7507f038a246154818641f6c731548186aa76c6f2c08b3d959e56689163032a2a301b1ac7fa3ab6c672529f0d9abc8ce9ab6c632f7a44db17cd8e39488561088c59b16cc060fd80ae1489f01015c27601580edb15cc0231490e21bc8526434436f0db81260298ee1a60ca8288364c79319949987cf1203b5dbb3019f01415c082948504b4129d8a3959db9412ce4e3929d812a8cdf241248ff53ba57256982be98793ea3b38eca61b98762c68a8e2d2a2a6a60893a26298326178a6a060882a346ab625e88742aa1a3b23dd902a4158f52422a2aa23d88fe5908aa234885720be8dd630da2fe06fa0d5a60c716af597a1987e57256982be29c8206a60874e5b56573b1696d62c6a5721cf97a23a3ac5595cd6d6b1793ea53b869a1548ece61ba61e40c8f42081a57209e661fb1793ea1a694ee3b3986e2c687b63b2870e1c5987698797a1b17e2c6b16cece61b6c571cba61a3b2987595cc0e23b2a571b14e2be1ed657360ca2a661d64e72a1898295ca4e5907ca9290765372a48e3694d652b2f4880294a8365b13dad239a6c4b0308195b11c7329866c430d8835e094a409449cb0e08287421c59125b0fc0e225481cdb0ee3c62916c37082a315b0ccb0ea7c6533081a32b8ca82ed827c16294f8f2694c4a230d2a09e288ac1d201cee24108805b0bc076042ac2b00981690bccb0e08282f1b09c72e3ad6c238b482ed2c8c1620bb870e2c86c1f0d29a61b01e84e86880962c58a76b018b49b06c93a88d6c172c48162a566c131c782edb03cb1e2bd6c0b2a38b1a2d28e1a9c78f1e086ac078de8e69938e0a29385daf615a50d6c9c8461fb89666c9a4ce76b6c0338c8e2e8286bff084a5e5afec6f61c082de9cb6957a1d99d2a5564ff0af8162251a4fdafde53e3d46bf37ab896e92b68771d3a875afbc20e0466beb2a4a365af9c24e87b6be32a488a9af7c9163546bdb581875a54d6b370e0837a1915ddb3028cc6149ab35441c6f23f49a3e2d891056b2deee7a8852271043870e19dda0fe9ac90e1c3861049ac97c0c3ae7c08c4daa7c8b2aa788f5af5cd1aad86bd32579f0daf3ea362bd60ef040a0ed03ac69608280ea905412f04b8169af2c74a1d097197f1c5b67f16bc73308f99af0c9b686a67a702da7a5aefc5525c159f3050819559fdb1206999f102ec25602e566f59f953a1d5966d371cb1a2d24ca732a8ca638d8dc5820ebbe820a022358a025aefe02a80c8d8e80e6bbb296823e0af8212aa8811a1789ee5aedca7e2c78c11aecc3f267e6a8f10283f2774691b7a783da7945117aa39116a466baf17d9e0daeac5ca7e66ba7ae985be17a9e11ae9de321749f85a25c1f281c876a86a5a530129a52a256ba3259909b1fb9099863cb0e8636b430d1ab41ae7ca9a94d6b9b1c78b066936b970c98199ae4c05a0eca17e81b6b8f2f1a735ae2c50e34b6b8738d864dae0c76a1ca83561f367139c48339adfc34a8476b7b08b82adaddcd3e2656b731cca885adbce36096a2f2652a4ba195864e31883c600aa111adac96a2cf6b6703383c5304ceb639a8e6e304a339ad8ce8e1cb8eb98a0c2061a0a2813dec65e3dea399ad7d9caa746b5b2c599caa356b572f58e69ad4c56a3f38fa29d34bb33628bb13e6cf9a4416b4f3068ba958ad62a71f9da217b9d7158ad62a71e85e2724562b17785fa762536b4da80de58a536b4da93ddad2c8ca21387fdad1c87e2046b432a38b55ac4eb12ac1ab0a3b19811acbc25a2a5a9758f0c88aacb5fb38f08789798cd8236b8d9a8185cd7009801604345d71759fb2ad085f61709cd5175eb46ad29e621759e11ad2c5c617e9e2dad1dc9a72885ca72b6b437ec9cc61749cf97ecc5fe17c85ce7ec6b3f00980160416b3b3e98fc2acdc3ae0018475acce68e9ca889d973c6729736b2f2f78cad891ca6e8916b2b2c0896e8e56b2702ca649905e416972653f0a398560afa53d90dcb12868a84e08087ea90d82edac8eb1e22889a5ac7ca922a289a5ac6c55e15896adac5c02a00d8195ac4d81eac3d8b23b498adac2d81aac1ceca3b398a9ac0c1ee0b967ff9ff92f5abfc3760de8451abec13e123647f2988b0691fa4d9abdd666abcd65a3b19661abbe6d20756aeb1198456aabc0b60f35d17aab9d15ab9e8b213a67132a682ab0ac82aa02c807a9c46ae301faadf2f88399ab6c9ba26b822dab5e2129a7cdf216843170b3824a1d5831589acb1e9a7a26a3ab6ad32eb8c062158d8e3146acf06f99f93d9e2b208490aa3d982edab2c0160656ac727e8a0a218480f29e880d7f9c3e69da5f9b7f99e2e7ec85da7e65fe7ab19e6216d9fe5ab1c5b21709e45a92c376a92a8017a0c6620e885867a048230208bf23868821a8ace3238b8ba66b3aa29ab0c0260f16abf01fa801aaec0ae14283adaadddf678f83ee7735d1773f9d061069d15aacdc9e1759e45aabeaae10183fe7606aaf752840e7506aab66c8841aa9c792) (ReplayFast.packedGroup 6 0x164ce36002849e132852e5c38cc61de863a18385aa443901e1d886ae1b09f067e144cb38d877a0028e3a30a837a7b58d72132859262c93123928ba62f99edd164ce361de8d2230a8a3a3729ed21648baa6f989321d944cb38d877a7b5800a30a8a3a1328dca9049ed21648baa6f9876715088ee5b945937b49ed628e8a1e10d857a69088aa21597e1132cd7230a981a132856e2ea44cb35c9be612cc5425c2400b38d800a12c879e1e587661648cd61329ecd1d9c77a1e7849e7b5459330a8e3638e800a12c879e1e5837a35c859239287663a9849e7b347671e7849e7b7459362c93168a244b31e8879e1e59f2a12c9eb1002ce3614b800a11cd70e3b29709002c79e1e8901a14b9f963488a3a4089f36370800aa1b89325b9400b40687a21e79f9675090227cd8dc2357863a7c48cc614b879218380c211c8d2a34c8b6623a800a11f8fb63ee8fd640785921d981e2079830272e8192005835e88d822d002c11e002819216483023c690161d95023331852e16a8473442a13a11c501b14b9f961e7863a38d860e287877a34e87665c38eca3b3970aa4c8dca3714d3b331852e40690164088fd684e90da11f85aa00281260489f921649c2a6da8b66030a64a23a8d397e5c7a21e7879618e8e361cfa2c27f086c27e562c318e86429ad84b27ca5fc31279ece1de9ed65c38e4a3a99edd7e5c77a7e1970e7c1cea67f05bc718e86427b686f66f18d6660697c21e79ece1b09f857b6c63a38da2c23598d72918981e1cb97867b6868e588843a5ad852e7c15edb7b686c27e564631e78eca7b69f961b0872e5f162c3606872e864d7c21cf97096f1c6f67f79ec61e797855a2cc2a6f1a7a25a25bc72ea9c325b1cdbe15f568b18e864230a8baa6709c2215f8dce3729c2a5a2849612e9be66f1852e10495e95a2dc0e7089c1e1aa87965e19687897ab615a0c7ca1f5966b0c9a90134eccc634e42871db87720a1834a0d0ad292d5ed1e5be42872d5966a0a1a7b159ad66a5c3a71e38699e639aac6a76da48d59ac2865c296f62d5970225f8afe293876e5a6877259e87362cf90be430900669d94864dfc71a88f82128b04b5791896c24df8b565b5a6c64e4911e521537f8f296f52d5c76e5a642871db877298b834a919a3ca5b1966a5a096865a3aaca4df82460388b562a2969619e82852d5d6868f2968e2c2a4665a087ee2948b56518898a058a1925a26acb5a1a3ca5a38b0a91996821fb8a52094ab422a3946226282b2058968a034a1910a1eaca29482869726acb0829461669c1aa66946ef04a86ee992547751a946e1fb94758c7c22e004aac95b1e62e9b196c523dc82a1fb88b2a6aa31e23d56c798b834a8f2a466847ac1e2c69fa22928b5224e96c64e46d2f41d88dd5b1d4865bd82ca5b0820a038a9965b4905a5b1511f0b28a6e1fb911d98bd702a2b83421db877298b6d2b5c0a62f4e4967a98b9485a2bc732a2b63efa05a3edb49c9862086d233258dd58fbca7e8fb6d1f3b1970998bc246199a62e5a66d1b199820671e6d17011822d252d6c25b9894a5c06d1368683ea7746593114a5921196d0f3258de109bc26e6728105b42c16e82a6417038a415b41c3da7cd6d030afa955a7cce36a7c64b738da4b587ac246161a1e9a7cca8a92d609f251a09d825e09675864fb41a88e18f3c23e93e62ff081a272880a23188ae3168f3ac15416c20a2c38a6a416a2fe3958e4a09ea146a7c505b41690663178ec288a6c07386ac05905c6829056cff1a0820e8b86bf70afabf689c6aab2a2a24e2638c928728b1639a8a3aaaa623329ba231447c20a058911db3ec1620bb8f5a3d78f423cc827a1eca6c9b3dded67cd84f613f9e920bf9c29b3cde9270a85227b5507f091907db3bc37a0dd84558a1cb0e8a165ab2c481620afa5aa8216aab226abe22fca55d3bdcef6aaa6ceb19ca295b2cc2be05facb1b39c2be4486ce3025a379687c2be9369a1e0c248232a6a1ca3248a3a39a889a20888a93f9ce063f960db2cfa0da8c46cdf22589a50adc2b61c2669709686521da910194ecdf281c4acb2b28ced0c4c1829a5aa5e0c460f338c8c6239d4ddf38c8e2e3776093290a0920408e7a83c4ddf378a53a3776cdb6959a2a0f59a15b35cfee8266cd30d89c79b1acb1e26ba71e3868f1e39a99e61f78bde025a9ee28c8e3238baa9a2e9a33ab1a66ab199a6a9892dd5a8929d71b33e1aa193642b01ea429b32c12a81a6cc71ca876a1f36cc32c78a7e386a3853f9e2b21c682123f969a31a09c7992bcb02a68607f2c182be92ba07db2fc672091acbb8cfacb7880a241b2cc55a0588efdb14ec528916caf7a4840679d6cabaa39a2db29de7a70185227ad6ca31fba1917a1c3a27a16c9f091a245905c20e9056c9b2a48c9296e6c97299a569a8cc246a8c63ef9c78e1a2c7a7068fb5e8716187527a142e700f80460b9a559b24c0e6ae8cb0aae86c8f037a205b22cb0608182ca1c6a2050a1e1460a16c8703782ce8316c832c4a4fdb1fc2be)))) (q (q (ReplayFast.packedGroup 6 0x1b087961e788fe0589b591b0d81a5fc8d6635c81626e746ab09d800a18e86426f19eda1e586f6606978635986aa9b9464b09d8e3630a864a1b08ba91c2eaee2cf46c315c856eac4464b1908e3618e800a08a827613e86c21c28a42192ab12373893222a981124ccece5e196b61d68aee563833e1258b65192c27615d864218e800a08a827613e86c21c2893a29089321c387c60ce864a319e88e570464b3b18b0629897c257282ca91f864aa078202627a2625024933190863a002822a13e86c21c28a3a29089323b197c22d9833e572875a5c24b672b3a82124ccd2262a97be3599ec633a970224d8d26621470b89f870a57096861caa932604470b3b38a6289f893a5a1870e1ca958e0afa47e192820208198064f6ac4289846c338d89322d9827638d981e1b0857662c46c338d864218e800a09d870a5f18a3a3598c667b187c675a86c274d4c673488cea5c38936349988d1c2ce8e1c2493338d827630a8baa24c856e607493315cab0d13ec27638d84fa24c4aef150852e2bb4933545950a3b38ec6533857654444fb38d84fa24c8b4f5458eca5334933544948608a84fa533879e09d854215c968913ec2760028a1e2c69a62b0787c650c8eba3a384f909dc00a09d8d5e3608d6635c9f727ce863a7c78c2a28e8a3228a8a4216f9f7e2f68ca610c85b678044cb5fe8d265ad4277002822a1328642adc82751decd322d88d351d9d5ce61eac8262344fb52b875a5214277002822a13284fa1d9827614596b509dc00a08a84ca13e8766533958e24c877a38d981e56394ce6048a620af893a0d797f22c18b3e4358f362908a1e9b2a59a03482760ac93d924cc93a26297f25fea53e0608f268ab477b0d79d411d9ce361e5879e1e89f2a1cb876655d873e55347671e587421d994ae26297a2b20a87113ece3613e981e1e5879e1e89f2a1cb877913ec4fa1e5879e1e89f2a1cb87a21e7863a19089329ad9eb214b969924cc79e1e887967ca800a08a84ca24c9c02150948612b9b4a058a57124cc0c224c813e262819513ec63a19084fa3a382da22ec72e1bf44fb4a7800a348822a1328dd638e864230a837a5ad8516150852e2d39be213e80c22f68ba68ce8cee24288ba0654b4f18e86422908b4e700833e6ff8ace2bc8eba12885b66ef4b4f33a94ce5e182ca24e864230a8a3228a8a42287837a2ea8c9a320843e5f88a6a3198ace0c6a48a2d393da6048c7f2c1a81d319d29e8ce94ce0cd8af62d097f20d8981293ba59924ccece22ad7be1cf97011ded81e5f1873e5c347671d0a9223b397c51abe5da3ae45931a4a169132c64238d8a1e164ab126988b42606ab62864422b0028d2238d8642287822a37684c916acd7e3608d667d9422b0028d2238d8c2a287822a6b48baa3748c6508ac5aa0028d22287822a3748766b4786ad1d9cd22002822a3748a3a24c85aa18e8e361908a1e150852e2bb84921d9849631f848e3398e361908c2a28e8a422878dc63aeab122b3856e0cfa7a2af688aa608877931fcd22002822a3748e3630a8a1e00983c6319c56e371ab111d9ce8e1d94aef6fc8e566f94767371ab121c2c72a8978eb908acd2228e85aa002863a38e8e361908c2a2908a1e0de843a372822a150852e0f1a7a200480321d98c7e319889e8cea70a3ae84ba1258f0a33b9be66ee8aee102833e1c2abd91d9ccae2f6a57e1259be63939bf908aca1e1d98dc610e8a3a24c8e3608aa36a34e8c2a28e8a1e0f1a7a2004a85134ece3610ea36a38e8c2a287837a2c7894a34ea67eab74d3b18e8c2a28e8a1e34e89de5c096e65b5894272a494b2c7a22e88387de2e9422b10e8a1e31f8be22f78bda95fa16e5ad863a30a8a4228787c60f1a7a225282b208a9ca9372c43a38d8c2a28e8a3228a8a422878ca632c8bde34ee7a222747672878ece1abcdc65c045ab0028d2238d8c2a28e86ae62c8dda3749ad210e8932623876616a4b675c387631d3873e1d84767251987916ad6661d985aa124970e9e885421dedc266f3840a67345ab16a9bed1d9c52e5c34763573a27e5f146af0028e3635f8d823598d727d9a05a6b49c5a16ac5425c344cb3718592ac4400b002837a132929ea3744fb348851614b84fa3939eb1132c64213285931cc87c9132c4ca38d877a002863a1908c2a16a86ae1d885925f1970e150849e1bd87c61d9857a62c8d7274c47672eaa7a25999bf210899bd164c49e1328e4e395864238d863a002877a16a86ae1d89f0a1d99bf215085925a647672f9863a38e864230a837a1d98ba63a986f64a147671908a3228a8ea63a887ce1fe831a04ea98d1d8d81e5e18e56393849e1bd8ea67c246af1908e3618e800a1de84ca16a849e1d886ae60747631908e3618e800a1de84ca16a837a1d89316a3747631278e361de863a1908e567b09efa1f19d311abce563939ec27c28ea67be45ab11a852e5ad970e39585925a686ae1b09f067ea45931ca86f5132c49e132852e38d877a002863a18385927e486c234e8761) (ReplayFast.packedGroup 6 0x47543cb0b3a89d0c4cd329a885be174aab109fc27e0c483421b0a8250c4c3162e58b9e2e88b8a2df8aba2538aba0c483ca0c589aa2e58b9e2e88b8a2df824aa0192f63ee82812aec3120c5827e4b68aba0f2920e060824a26a85764c0895644fa2669688d222bb8c92442cd1a375494fa019205192df9a15eabaeae9457b7e685e2ae943cb1d5920d09fc27e4a743132a6831609f92da00f80320c49246a0c864a47981920d798f10c4ca9a0c586a64b68b9600f8b8a00c83ca4428312a0c8e36192a4ba064848e356910e268857a255894d443c102327a84115ed99a640995668985325b743132e58b9e2e88b8a2df925645492da25587360088b96011803e2e28032325a08e15e924a0c491de0d0a83aaba8d5a1358dd5442c6a64978b9e01191090f2c6a62e78046443915a4428b8a00c92120f29155456c03e00c834209481960ce51570c592564b68022011803e00c8192477923606089567089bdea9783f20f9a939443d10e4978a9a0088b8a00c825a38da1ce88e810e0f1a6960ab510f0c586a62e58b9e2e88b8a2df910e454e8065d9510f2e780462e280320968e360f1a85d442c25a38daccd406c5e675650171f790193eed10a9684abb2ae91be2c390152bbc7de9c792a92aecb062bf8fd526ac2ce0b291850c5c27e4b68aee3ee831648691e50c5cb2ea0c92461a98b261f783020b381820c58f7e9c78b1a46882e64a48e7e26a8b0e2ae88b24a34fbb9b18aef2a2827e2bb8fba3c2910eb0791f5443d2da2bb827e3ee910e45488b20088f0a01182222cb86a62c9803e26a8b0a847834a461816a0b2820a251816289c9b0a3d48b4242b8e7e0b951532a2ac1e455510f2bb827e3ee8a8ab0791ed3eed1e64a386a63c2929245891a20828a8a19292460118b9e16b8022088803e05a81621619b012bbd2da2bb8b1a0b383022cb86a60b98e7e45f8f563f58b1227f4f570b38b0a27fc23e27f4aef1f7a71e0b392da008804600f803245a92be08fa52e46b8f6e2c38f5509fc7de09f910e48382ce3ee91e248c915a9c78aee45c823686787123db9a76863915148cd1e23ee8b2e443920e4b687de008804600f8032a0ca71e46692521c58b0e93f924d478d2da443920e3ee92d20b386a622c8b268218f6e2cb8b1a0b98e7e478901d459cb1a0b94fbb3ee9301443cfba09f92da48c910e4869301443d17645e910e3c2915245a916645c87160b2a3121fb8f5e41dac1548cc27e45f8b962e78ba22e28b7ea01921b0d1a11d406e71e47d4fbb3ee920e40686a61d082ce3b4910a40780222e780462dfa5a27c3824a430925e3179312a0c8e3692ea2f286a839a48c8e0219fa5e665b85ce64f510b25592d9406c27e45f4fbb2cd827e3b4901e4c491d645f92a6a0c9f0e49790be430873a4019a764df427f442901a2cd827e08d89fa09191d63ee92561928e4a2a492de4ab8b0ea7789c93eed10a40691d62e78ba22df8b962e2a806407a33e69d90c27c392a64c4427f09f8fd609f910a40690162998b068a042831f7a71e4b8427f2e78ba22df8b962e292da442901aa018a5a0a0864a2a491d61c582ca448a33e0828b0eb2e8e023d69a7627286963d090c239a827e3ee8c964bdac664ac4fbb487921a2139f0d0a0ca5a26f8b9e2e88b7e2e58b8a442901aa018022011803e00c8fba59891be46686724a99f0e4318f42a068281598c7160b29122b2e8e0219c86969129211406c2723c2966240692f13eed1c23ee9765406cb3a4758fba40656632ce824640655fb880a245443c98e965510b483901e44991d5408c942b1b501f1f7a71e4bc50171f79015406d302497826a2bb50179c792dd3f5c7de008804600f80329c791b13eec672b2e4f1b161873a7e24f0b1f78022011821e2074aef38d8aed34dce8e34d4e4b29f8e369c04dcb2a089e534dcb360b6a55934ce6a2a1285ba1739e452bbcb2e2a2a7011b0e816008ad151aac44aab8464b38d8b3609aa70118ec2be917a50d13ecae22b58a4511ccabe2b08c1509dcbaa195422b32f8bc633da10a9d0400b38d8c2a08a827613e864a1b0800a373898e262857215d83c69e88012009816a11c968a34c879e05897f111cc5425b5816234d400b19282760028e3630a847215ba7a2372863a150970a5c395ea4e48d661a780de6a4463b192847209d8c2a15ba7a237286c20028e3618e8aee1aa852e3599bf5372c34e9234aef5c28aee1cca6c118ec27611c8c2a15ba7a21b0864a002863a38d864212484961f3834e1aa8d667059bd216d9c2d1aad8b250296621a780de67044731b0864a09d800a38d8c2a0de86aa1258472606929e5ad8d6635c85422c68eba3ac9c622f6a33911cc7961e784721509c1d34ed5fa4ee4d375ad96c25b9879e06099aa6c6954e03883464e44d336bc9ae66678e5610896652bbcd6635c9c6124cd5ca06098891b0c2760028e3630a9ad22ea86c215c856e62c981e3598d721e79ff11b0c27630a8baa6b484fa002857215b86aa125849a)) (q (ReplayFast.packedGroup 6 0xa3d8815469ca2ea18513b3309139467ea2e0625193299a2e145fce3aa7051771a1a9e545acb1a98651672c5a925458cb1ea4a515f10fa7a1456ce323069949454ce9292a4f4f1e88f4d447d04e846510b2f4a3aa0d9505b02da76d407c96625e8cf9406c77e0a1878d405c08e9fda6569484fd72f1a06d1b7c4fe049a7c107ec6de07ea1113d5de3e0fe9dcd3c9cf263d5a0ca106841668e4f573c99a2a79d841e7a44f273c98f560fa83ee6a34f573c99a560fe9f353c9c3e60fd83f26994e433c98e42aad83e60fd9dfd3c9cf26b2b83fe1039e7d3c9ddce771841a7774e430f583e2b414d472f1a7412dfdd522df8d6e35e9db12dfdd4e3589d492d4eaf25974abb2ae850e1429af52aedb3e1469add26ac5ce40647573f285691b3c56a85c83a90c5c3167498502747431714384f674e42e72dea36d088ca9a0d0a489064c71a16187560b3824a199aaa2b1f8aa61b3418b47581920af818a4b682e608893010b9ca62a8192d1088caba068822109fcb1a2d48dc62a38351088d3120888eca06242234a7818a0888ec64c442232ae872a3a381924c08b1a9b191d63ad8f0a45f8e0287092f1064c27e4a1818a064831626a9176483802201182e608891be4b7820a0b992de4b191be39180222e7803e2df8e2605a8e0634dc1626c349ab26a920d2bcc02200c810a00f816a458928e468a19a4a243174838b360628e460948aba2bc8a8e0c54af34c08193064920d0b9cb1e34d41930628e46a0d827e4a1a142475917e34d872a4b48b1e9af92f1062caf2483818a4a782e60649316475a6c62c6a1e6407917e380a1c10b9c18a0648b2e2bc827e4b6926246782be9b1915e3c2926e2c38b1a0b98e7e27f9269062d316064818a2bc8b2ea0c8ca31e4a301062c18a4974ba30af830d068cb1aaf5418b4c5818a46487de9c7a80a48e418b47592da062874a1e4803200f8af206893161f78022011a71e08b878a6e98212407419306493012bcc1924c0827e4a189ab2c68d3518cc41a1039a0d064d3162bc863200c803e0648b3a4b687de1f88ba22658a9232488a603489aa2558ca247b90162c08a4e4618b3e05890d63cd81cd328c7de9c789563288fd682792c1328df0e42f90d691c8f3634881da15191092e8c7de255a5962e8818271587de9c7a0892e8c7de008803e47b901647a87ee05a9b924614af32e7804600f80322ae82da2bc876e3a3872a1bf819689f85a52bcd29e4b68b3a2e58b8a2bc899e351802200f816a25592d24c491d60589a266e64af34c587de9c792da25587e240792d24759f0e43090d641b8f36b05a08a2a48c9222980d29b285524904abb09f9285279ca9222949ab0608ab9254cc968d4485b290a4b91b0c73694346bb082a5cd0c5e346390427f454831609f86332ce8b962e78ba22e28b7e16be8064c4427f0c586c209f92da16ba6c64c491d63c2802201182222c6917e4bc820a18ca44632892b630e9c8918cc20a29c834a483a1c20f28e4e97845af9ff831716b83164c045af16b92da475917e2c192d2250a81d16bd2d20c592da00f8032216a08e16b83020b3819218c8a62a8146330b3802200f816a22c91be4878162251818291e8f268c69ae516bc85a2a5831616b8f5647f45af254885a2a5802200f816a4b688b22c98b9e26c80461f88a622c0902242f90c269d91d61a982ca058a31263898de1ae90ae6c586b216b86326c849534b68946008803e05a88b20c586c21a98b960d089aa46191fe2c1816229890224309a7641ba312238870e33c8576235c48e13a485b0c586c24b6803e00c8996279834226a8192235918647a91fe058885a25491f5235c02200f816a22c87de251818291e9aee71590be2358162469911246f49e70c589964b6803e00c905a27989be0c589962bc918647a81626c94af31b0803e00c825206583322b38af2b1149e70c5899627992da00f8032416c30206489466ed49e74b683162658952008803e05a92de46d89428c849530c592da1f78a822c789e60808f5625189513d5c6c209f8b360948e421dc9159254c9aa46191fe058a5b50c5c6c29b1917e0c5802200f816a3d586c24b68952416834a46191ea4478f0a47d505b008803204287de011803e8f2822241691a646c87ee03899fd416d05a86692a9416c20a983495346b91ee4a8834a03889528f2905a4b04f572cb86a64b683020c58f0a4598e7e45f92d23d591b64aa80e282751570088d3300f81692aec18647646c34548aba4a7915634c43171f780221f880322a1831626386c1455cece8a99301454c27e4c5513f1f780220118b1e08789e534ccd324c4510f19ca24534cc27e4c58eca4a74abb4a7827e4b68aba4ad8d324754fbb1fb89c934cd3164b48b120b287161f7a31293f8f5e41dac16483a08a2078a760808d32876917d34cc69a2bbc0e28814abb09f894f4a7894e3b39301253e8364be46c3041889d1a7ca721a7ac850c5c7de1f88a86263aa0909fd2da0c5827e45f93022558c7e) (ReplayFast.packedGroup 2 0x487cb0eaee510b01c9109486c13e59a521301ca529483ca5ab0d51ef29dab5947acbc2ad251a726e91a5479ca5ab0c519f2c69fa145fc7e64674e933a4917d478e846062414b052a95d323ea4632351df29ba3f9476eb3685751b71f6a58d46cca829494817))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,16998316432959),(3,7316170302288301060),(21,4758338403678032390),(46,4439367835569164935),(58,1533938095213525529),(62,8177644760814215),(68,8775843361131652),(69,26887663753),(70,1587452352362197524),(75,40704644),(82,54105771),(98,105667),(100,2079661692826132),(102,54082703),(103,14315832778760),(104,63292091),(126,32932980379),(127,12252775786643),(136,17137095488136),(137,55652501),(138,3948292176103945),(140,19248980439572),(152,8672011197443750),(155,595841901650061528242663561),(157,4439647520219540623),(158,19248976242696),(159,30253613214),(160,17143413137492),(161,25954172462),(163,211791),(169,21515020424),(170,1995748864155709680783),(173,1182763120097559780877466),(181,1792762621681473227908),(185,17075108172456),(186,3948149370017293),(187,19524392069132),(188,9998206727893516),(191,32125832847),(193,19657937923086),(194,19662099985430),(195,19662099985422),(196,32795871380),(197,8385585190298159),(203,13145724490886),(204,11016497343630),(205,13078217176214),(206,13078217174158),(207,13078081645710),(217,39209685029),(219,7009926146103710212),(225,2143575159334315774473),(226,17074570515112),(229,14317711826952),(230,30645766788),(231,15966585245193),(233,10347922430381574),(234,10351222040580135),(235,10351220965264902),(236,10351222039006729),(239,24471752326),(240,30917873831),(241,30914203270),(242,19664389029401),(243,30917873286),(283,20486200776207),(284,16042700419222),(285,20492643227146),(286,40026002959),(287,10492234943714826),(291,31455794826),(300,16507735932431),(306,14182011690560),(318,17281662946454),(350,16792832002105),(356,4265292852376086),(359,8425239283845260),(360,32529542323),(361,32528492178),(362,16245759992431),(363,2236387737540340319906),(373,16792832002196),(390,10911423485731878),(391,15972895377449),(392,2861373216079587585045),(393,5588619561984085017),(396,3176313734648058376),(398,2713461426760724),(401,25549431974),(402,16792832002098),(411,11263473901919785),(423,4261368982942222),(426,61164169),(427,4259611841992947874),(430,5047133657292880409),(431,29980394046),(432,19679414073878),(433,11052161512006698),(434,32935873173),(435,1034857392292956229671),(438,156453),(439,20493046666767),(441,2309849960702910756523),(443,54075021),(444,199463),(445,13081982624938),(446,11056284949046301),(450,1750639675715886092),(469,13799979043019816),(472,4474019344732683823),(473,8739901728127005),(478,25166390008878),(489,31320526479),(510,8354875116201114),(511,11406618723912196),(512,11406619797654020),(513,242182544929079690695019524),(514,60140233),(515,15146926024837),(516,30657319109),(517,14596632305833),(518,30654171780),(519,30254925972),(520,17143550808729),(525,8670639898832007),(528,1163827537165161588665478),(534,17143540560535),(539,17143962644659),(545,22860613667),(547,4439755275993715350),(552,4331633838806894728),(554,15418152485439),(555,8847113526539938),(558,17205419664538),(559,31461054090),(561,3848347209169083053069),(565,4259644135578867850),(569,2093475991198667276),(572,11759150178276422),(573,813190783305485917192),(574,3875720115805725),(575,31758401),(585,16383207118022),(586,14321487285390),(587,8460634655921294),(588,16520364744719),(589,16383071587470),(594,2254870756701671369378),(595,33344816832),(596,33483477621),(618,23932717589),(624,1811173899147758827570),(625,23380216818244),(626,850138489812765391385),(627,11970670340647444),(632,17143962128088),(633,8776878598490248),(634,32805040788),(635,16797136160916),(639,2200999019570541593),(645,8811240487490714),(648,30249678495),(655,15969947823752),(679,600790978725648272820088982),(680,4512236522647139391),(685,8495405637407428),(686,4293277227992505868),(690,8390129952855210),(699,849867393396346728980),(700,7050300527554624),(712,9999038891178516),(719,24202299093072),(722,30256771280),(723,33336386076),(724,8742247061315624),(725,16522770964526),(726,25028950543948),(727,10351841726713381),(729,61962395),(731,7011619336587609122),(735,8390129538383985),(742,31585291913),(744,19662099986958),(746,30914203279),(748,12674428788067368),(754,1034984973989260319784),(772,2301023187597315897506),(773,8213862748890262),(790,12674635349135400),(791,213845),(793,15418168754239),(799,6676542143001),(803,593518682131518731651728520),(808,17141390192705),(809,581386830296207356271087766),(812,17074703667368),(813,4476028846138249758),(819,8742249091680424),(826,53310635),(832,17131724417160),(834,8531211309384866),(844,51190404),(845,4400730159698950676),(846,7049678828893193),(849,20080727443977),(851,16524812852395),(852,63037134),(853,32126883466),(881,59093200),(882,15146924716692),(887,1178151849150684171165858),(894,15143566666931),(895,17212950832818),(912,15966584522793),(914,8776193013542550),(922,65399016),(926,64326293),(932,32670840503),(933,8174891275718697),(940,64084156),(944,221977),(952,7009925527627107332),(953,8460704588861608),(954,7081983121665035268),(955,48884406889),(956,7154040715702963204),(957,2272956331818542517910),(958,11442632167835724),(959,1443336614530522124),(960,208749),(961,3479087575113048270856),(962,30254925464),(963,4241209726855632538),(965,207625),(966,6697271503384631),(967,65383060),(968,3322579573783420494376),(969,15966584508457),(972,217873),(973,221969),(976,215833),(978,219929),(979,10703760611107368),(981,4185192337487710217),(984,219933),(985,8326480935436),(986,181023),(990,1173121464749014554),(991,221983),(993,201509),(994,20149867697252),(998,3736558609911311),(1000,203559),(1002,221993),(1003,12185801661065),(1004,27952979976),(1006,435270907101345798175257),(1012,199467),(1013,20080727443972),(1015,213813),(1016,215861),(1017,4263158111822877),(1018,4263158246033437),(1019,211767),(1020,4261440124638239),(1021,215863),(1023,32130567823),(1024,204601),(1025,211771),(1026,28493292685),(1027,28493287044),(1029,4277589541349825160),(1030,25684438062),(1031,12814616116634185),(1032,24202298039885),(1033,208769),(1039,13288543640606),(1041,201541),(1042,32810025081),(1043,207685),(1044,208709),(1045,31862131337),(1046,32122162825),(1047,215881),(1048,31858448015),(1051,213837),(1053,217933),(1054,219981),(1055,739295473364090248729),(1058,217935),(1059,219983),(1062,1071787896534285455880),(1063,215893),(1065,4367592539003115170),(1067,7444245549811274778),(1068,7083676930625537058),(1069,199535),(1070,208745),(1075,220001),(1076,20217631100425),(1078,208751),(1079,215929),(1082,203625),(1083,201581),(1085,32527701643),(1087,32275025067),(1088,32932193941),(1089,26737658318351),(1090,5232362016805),(1091,9856649445257750),(1092,47270115401),(1093,16792828323896),(1094,10844766802308628),(1095,22348487510092),(1096,4087236378506265),(1097,2995146320525849),(1098,17209454042763),(1099,4511425704489727115),(1101,4087445900507674),(1102,3948149373163021),(1103,29046965912),(1104,1173364702501544623690892),(1107,2301023681623922672802),(1108,32812922551),(1109,99981),(1110,33480855193),(1111,31333109385),(1112,17212275796668),(1113,15490523146381),(1114,33617724092),(1117,13216728019513),(1119,54625950),(1124,9858297498448404),(1126,3283766948358286364),(1127,32405560992),(1129,28368793254),(1132,17212674248857),(1133,923636670440193661446),(1142,1144975072032787807147140),(1143,3030318835227676652040),(1144,63014542),(1145,23380213643801),(1146,11407237869474308),(1147,15490523146377),(1155,11969020128410137),(1156,5782117830693),(1158,13148413566601),(1159,5849485163033),(1198,1811173830294194124847),(1205,16312469911717),(1240,3608801138037805592),(1242,7472853366646793),(1253,6767926818668601),(1309,14595390725148),(1352,17143019446473),(1382,4294123993434185224),(1406,19594863456790),(1418,32798490772),(1435,3465321335197040174),(1439,6203463430070287),(1440,6803526734648457),(1441,16243347257010),(1448,7261183391841807),(1457,16452056867496),(1464,17070110555663),(1483,8738942885097529),(1524,1958964513591634729536),(1550,17075369240229),(1557,211743),(1588,25682597543),(1589,6489131342348972584),(1597,4439155484330061838),(1598,13766481484425),(1612,5480289836332244008),(1613,16792828277269),(1618,33484820633),(1632,29975465615),(1641,5639138527419912),(1644,8142874722520726),(1646,6203463699599374),(1650,15147331818117),(1652,147217),(1657,33484826837),(1660,27702140550),(1664,16661569169067),(1671,1749582213826227220),(1677,10104245042033684),(1679,10351220562611727),(1682,4474334490777649165),(1683,1659615777616837140),(1684,1182384384255812207971460),(1687,185137),(1688,59093152),(1690,207629),(1693,213789),(1712,16861685962389),(1713,16255839775),(1714,2143215012239865051183),(1715,8777776389260450),(1716,31319215759),(1717,9575657382100488),(1749,4401785682935695884),(1770,156459),(1794,3753197116437044233),(1840,12943195449400),(1845,26887657097),(1861,15966583996457),(1899,28389473532438),(1901,61180553),(1902,1108825958292836601350),(1903,4259644135578883748),(1904,16935246204054),(1910,10505161318092839),(1936,16799277074540),(1944,16386965430833),(1945,4088064374750745),(1947,4903897735993507353),(1952,6274233598238249),(1953,3429009950399815209),(1963,38401760799),(1966,32122162831),(1977,2092772301328890390),(1983,11689678545656332),(1984,567718890720012741398022),(1987,47270111824),(2007,9999031630833676),(2016,32126883471),(2022,16792832002164),(2024,16591650660000),(2028,6768549330758798),(2029,1443936746956665878),(2033,4403828995791024677),(2041,5299826304731077671),(2045,8670639898856598),(2069,32132126375),(2071,2199422119911302156368),(2074,39131786),(2075,20079519484420),(2076,32528492181),(2077,8811378329066123),(2078,11687887676934156),(2079,1750498385116020253),(2080,4295746327954907708),(2084,8707407369032345),(2085,13080634409022),(2086,10915272985439766),(2087,5439181568520),(2088,16661983364258),(2089,19662508932637),(2090,9577924860852750),(2091,25279153804),(2092,25543124622),(2093,3377775690813640562191),(2094,25028950542379),(2095,17132664728712),(2096,147225),(2097,1587239527471389704),(2099,16799285475515),(2100,5984022775561750540),(2101,11267322865541149),(2102,896327513970438060570),(2103,17143959761095),(2104,174877),(2105,1533938094002418198),(2106,181077),(2107,13835339641494),(2108,33483509464),(2109,8425243860378778),(2110,14868010840724),(2111,17137095488148),(2112,217929),(2113,203557),(2115,2092665923309941780),(2116,32932193938),(2117,1007260601922826277892),(2119,65389216),(2120,12815166276667917),(2121,55675557),(2122,28506688165),(2123,52529829),(2124,162603),(2125,8319617452302500),(2126,201515),(2127,153383),(2128,25953123993),(2129,174873),(2130,51728549),(2131,32677945062),(2132,65392853),(2133,29980980287),(2134,4168341099096118404),(2136,32935062162),(2137,32935077525),(2138,4087720777363990),(2141,10387094950403112),(2142,20440229005),(2143,151333),(2144,21243959946),(2145,13659247609432140),(2146,153381),(2147,19527755643418),(2149,2039292057778137096),(2152,32808217236),(2153,8177645703238280),(2154,32529540754),(2155,30654171797),(2156,32275027177),(2157,25012299410),(2158,25012299413),(2159,25146769567),(2160,7982875949593),(2161,8777501774025392),(2162,33484825289),(2163,33483494071),(2164,1533796807164049945),(2165,896201130673089572912),(2166,30255693465),(2167,17135753573012),(2168,13287462878874),(2169,32806896315),(2170,10915272582786585),(2171,17132664728724),(2172,65392839),(2173,24202295917081),(2174,33618510524),(2175,11759150178277958),(2176,146201),(2177,849633063622406318088),(2178,9998692604721684),(2179,16797136956100),(2180,16797136956052),(2181,2198555448270330287631),(2182,8777913827689634),(2183,181017),(2184,32806893723),(2185,16792828330044),(2186,850138490570292607508),(2187,32812422876),(2188,19251257945108),(2189,59091664),(2190,33484288183),(2191,11056284949048861),(2192,9857472864203286),(2193,19251266073110),(2194,12943195455544),(2195,32405567689),(2196,30256742041),(2197,6128983214411520585),(2198,32132906127),(2199,15212555105970),(2200,14661852410516),(2202,2310192798877575644322),(2203,1968078747563299769476),(2204,19526673773588),(2205,19528694905369),(2206,3027449752200130366472),(2207,25146769038),(2208,1660425362308608534),(2209,9998210889430041),(2211,9859946765365782),(2212,2180108357854895044646),(2213,4087235848452633),(2214,7894518634200728),(2215,65398935),(2216,19526681901588),(2217,63292105),(2218,22556249461289),(2220,45665790493),(2221,10913279717174822),(2222,3418323278641678),(2223,164633),(2225,59063961),(2226,18767939905544),(2227,168729),(2228,146193),(2229,1443865207028066312),(2230,13837221052569),(2231,19257704591894),(2232,9857679023157780),(2233,4367839247170372770),(2234,3027305320353377849926),(2235,4494256488447059094),(2236,33484826777),(2237,2092772301059929108),(2238,171793),(2239,2714217071784470),(2240,17141399108760),(2241,11300513693053964),(2242,8326473333273),(2243,5984586550283639308),(2244,19526681901594),(2245,11969020535539732),(2247,14596217054351),(2249,33481125529),(2250,1082836231631411208),(2251,1533514919464677896),(2252,10032021148561456),(2253,435058354614234811218452),(2254,17279518606498),(2255,9998211568384537),(2256,19662107328025),(2258,14868009003144),(2259,8460291861991589),(2260,65392757),(2261,2092913037880341012),(2262,16930138055839),(2263,2273154701721233337481),(2264,33484292791),(2265,8670227180917398),(2268,11565310218886),(2269,17144231355081),(2270,31327619716),(2271,3026854291336740506632),(2272,4439684908055106198),(2273,4494186806629205154),(2274,1173364106124233843695624),(2275,17135753573000),(2276,13078217176217),(2277,24202299088921),(2278,19662106279450),(2279,10351428197436934),(2280,23932512403),(2281,32125832838),(2283,20080190573060),(2284,28391902051359),(2285,11757088459230222),(2286,59089056),(2287,32935873156),(2288,8741766837915785),(2289,6836922120737924),(2290,59091616),(2291,3981273227606553),(2292,24262142864398),(2293,19657938711054),(2294,33479309520),(2295,28506688137),(2296,11757088458445326),(2297,19253279076872),(2298,4403621339513583778),(2299,17143552112802),(2300,14321487286926),(2301,5911824443227778568),(2303,5280543270716836868),(2304,20440225412),(2305,13764335571590),(2306,13081841052814),(2307,187241),(2308,16592989691590),(2309,5851509457433),(2310,5984022775290934796),(2311,17142341011592),(2312,8178472619974345),(2313,20440223364),(2314,26883467913),(2315,13764333998724),(2316,17142474166916),(2317,1154336520415557232638476),(2318,8389854532038313),(2319,9857681042977288),(2320,15147331783189),(2321,30256763552),(2322,33484300969),(2323,30654171789),(2324,5987717959399545356),(2325,1750392832129249814),(2326,31733151931),(2330,4186389445971357828),(2331,10453831663128),(2333,38401764895),(2335,2183160609359280660),(2336,7984500744212),(2337,6677218756628),(2338,14864923570824),(2340,47270113357),(2341,15418974876311),(2342,13837221048980),(2343,2183161437765279773),(2344,4494115958587740834),(2345,26749511816),(2347,3418941755776543),(2348,8326480935450),(2349,17143552896681),(2350,17144230531737),(2351,8777498683327641),(2352,16864778488461),(2353,17142330241684),(2354,8777492768830100),(2355,28506688141),(2356,3811453721503374023194),(2357,17133872687239),(2358,9999035523676692),(2359,41492101),(2360,4404043690498163874),(2361,32002907849),(2362,14868010840712),(2363,14863981678613),(2364,16593256024708),(2365,32939020485),(2366,7425738431041672204),(2368,2784866609690143),(2369,24459406876),(2370,22962928652831),(2371,19662099986966),(2372,11016496250383),(2373,1043901149688424311820),(2374,2995972832769036),(2375,13237654558650423),(2376,31862131332),(2379,19664381686806),(2380,2114914514901000),(2381,33472999081),(2382,32931145365),(2383,14536653854227997),(2384,38400712223),(2385,18715475187720),(2386,27660926479),(2387,9575656581255694),(2388,6505522369361611780),(2389,16587347818665),(2390,17209723291290),(2391,30657317513),(2392,12112909062693),(2393,21381569851926),(2394,19253279078937),(2395,9857682921763350),(2397,8777432656093865),(2398,65389264),(2399,61196988),(2400,13288141057712),(2401,3500820990655270020),(2402,5857004023020260356),(2404,6415673073930374),(2406,3418941748950036),(2407,19257704591892),(2409,4935165468226060),(2410,2713671484325405),(2411,25953136304),(2412,4151348840941320354),(2414,8495405637407368),(2415,10527832438758440),(2416,529930807683352669476392),(2417,8738252460667415),(2418,23376050819604),(2420,10915478741216793),(2421,16513912586782),(2423,17075377121445),(2425,23380216818196),(2426,11970669802986004),(2427,4476207525516120252),(2428,16586673047692),(2429,1071571583011993445396),(2430,12943195455636),(2431,2310066204542041142410),(2432,64086716),(2433,19662099986969),(2434,12528158519831),(2435,5639688827451924),(2436,16655259887259),(2437,13081982624922),(2439,6992122648472062980),(2440,16513107280408),(2441,37033097),(2442,16524811281039),(2444,33350342356),(2445,6556820570914328),(2446,10316036593176070),(2447,8809381163263135),(2448,185125),(2449,5282166642213687336),(2450,27686410886),(2451,4259506151437727906),(2452,15147331820165),(2454,31863707274),(2455,9575450413374472),(2456,8353908740159153),(2457,8600134121500818),(2458,8600134121514648),(2459,15418303788696),(2460,4512130080474495138),(2461,16797807227026),(2462,9859946764315668),(2463,15147331832453),(2464,8495682662785167),(2465,44898948),(2466,37558916),(2467,51715725),(2468,8494304916230792),(2470,3252647643033599254030),(2471,32932195507),(2473,28493289092),(2474,6673722522137),(2475,4330500227388967437),(2476,28664082475020),(2478,3175747273422289433),(2480,8742248285567144),(2481,59081369),(2482,9575657113664008),(2483,7983292773917),(2484,181009),(2485,6624298947344396),(2486,11566520275590),(2487,21649759878),(2488,3392910653373043239),(2490,8316453934666884),(2491,17075377129693),(2492,2217651984758623746088),(2493,16507718875661),(2494,38607498),(2495,8458015777018396),(2496,16934844335766),(2497,60132028),(2498,30659676804),(2499,8174203805159465),(2500,1177662016856293062292118),(2501,2092772303341630484),(2502,16592452820682),(2503,65383108),(2504,4331844943831732422),(2505,32530851479),(2506,37558921),(2507,32931145362),(2508,28103232137),(2509,20079519484429),(2510,10316732260993100),(2511,14321487269511),(2512,20079519484425),(2513,12875144177811),(2514,10351839440555526),(2515,20218434833935),(2516,6489096157701104168),(2517,20493314315786),(2518,63037151),(2519,8460291059063945),(2520,114319),(2521,12806291751487),(2522,5299826304730288167),(2524,15350261967935),(2525,10351839440555529),(2526,29980982970),(2527,8671254341561479),(2528,30123327649),(2529,63291068),(2530,8212343651896452),(2531,3826102565609973824),(2532,16455271796358),(2533,31316856454),(2534,31316856457),(2535,24471752329),(2536,30914203273),(2537,13766487779977),(2538,24471752335),(2539,12814822948522060),(2541,33349025838),(2542,32125833383),(2543,16517664375354),(2544,20493045880330),(2545,4331880749499502729),(2546,32807696572),(2547,150281),(2548,31320527015),(2549,32939018893),(2550,5282448598629926952),(2551,11567326368388),(2552,17205151221402),(2553,31733954748),(2554,55860046416),(2555,7895069038256704),(2556,31865277060),(2557,31865277069),(2558,4530145099213014178),(2560,15693991201412),(2561,4367733418503521393),(2562,5849894108701),(2563,33484804777),(2564,1182661663005155988947608),(2570,19528694905364),(2571,4439367835580984985),(2572,17140997254809),(2573,33337213025),(2575,8176613288129160),(2579,32808217284),(2580,3898583485611839620),(2581,2180469704806582484028),(2582,2180469704667532916784),(2585,33065617046),(2586,16521154046017),(2589,19662506835482),(2590,4330504076608418313),(2591,13766487773828),(2592,13767695733380),(2593,32397163708),(2594,8847520472588452),(2596,32927468164),(2597,16656067552917),(2598,474788352568642395183544367),(2600,16517133823600),(2601,14595412494872),(2602,11565310743172),(2603,63275680),(2604,31853726340),(2605,9577925258788364),(2606,6626917656584213),(2607,4511883240118263450),(2608,2273281190090261504662),(2609,1107140187307116556260484),(2610,17143548964505),(2611,4115038294071675529),(2612,16724382278824),(2613,15490523146372),(2614,7825802244214951),(2615,17005571305122),(2616,32529540757),(2617,21243959942),(2618,8742248280051849),(2619,30645766805),(2620,28506688188),(2622,25953391264),(2623,6697837124988050),(2624,21243958409),(2625,15417615613471),(2626,21243959945),(2627,6415673073933960),(2628,2051487103507484191878),(2629,8425038898352776),(2630,1921853942472090087977),(2631,32927468173),(2635,7893819194637855),(2637,30256766665),(2638,28323174423560),(2639,7050437433840772),(2640,9575450418354184),(2641,15489718126728),(2642,6624359466688554),(2643,22962928651278),(2644,1921998830070982023740),(2645,2819222849467404),(2646,11687544348772364),(2648,32405564111),(2649,14176621441039),(2650,31865278661),(2651,3970782154280478853),(2652,4331348501553250865),(2653,4169151857939541654),(2654,8326482247197),(2655,11553609112604),(2656,16797136160921),(2657,14661852410389),(2658,15147331820170),(2659,22455852682),(2660,4438310239204883606),(2661,1588263041667183636),(2662,3500503231390880388),(2663,13202746013215),(2664,11014997553684),(2665,14588969297037),(2666,5911824375046506504),(2667,32927468181),(2668,28505897092),(2669,25550747299),(2670,28461511189),(2671,10351839844781577),(2673,19662508932622),(2674,12515685449244),(2675,188269),(2676,7755433907398788),(2677,188199),(2678,13693736313703942),(2680,28497488530),(2682,16797136145044),(2683,42807445),(2684,17143555255977),(2685,12426757197806100),(2686,19661164658205),(2687,4439684908055109270),(2688,11263474171670064),(2691,13833189533831),(2692,17075373451475),(2693,33350330563),(2694,4438310239204883609),(2695,8458018991940160),(2696,4185544539601449621),(2697,1774244517161117179423),(2698,8777914768786594),(2700,19253279085081),(2701,55405747),(2702,13766454424073),(2703,4438204754808360086),(2704,17144227934409),(2706,4367733418495402661),(2707,33481150168),(2708,33484301001),(2709,7984500744217),(2710,4088064374488601),(2711,28394183752735),(2712,8777846453816024),(2713,16523997569703),(2714,7471605118959135),(2715,32274994855),(2716,65383095),(2717,4493198892473602696),(2718,8777846451187913),(2719,33468270233),(2720,19679414072334),(2721,19662509981198),(2722,33476149947),(2723,3392558803611570697),(2724,8459669358027328),(2725,16449637537418),(2726,20843670148),(2727,1443936747363777038),(2728,3241230900935193),(2729,17066897736249),(2730,33483506377),(2731,30917873289),(2734,10351221367918095),(2735,15693991201417),(2736,30914203275),(2737,11547631627283976),(2739,6625675338342925),(2740,6489025786398395913),(2741,3970782158718068372),(2742,55388804),(2743,31316855428),(2745,3392911074173196420),(2746,8178604278108836),(2748,16522783289896),(2749,17074701291560),(2750,31455794831),(2751,23666706056),(2752,12803069782666),(2753,32271036993),(2754,16522789581424),(2756,33349025984),(2757,54077071),(2758,16518457089065),(2759,33483240145),(2760,4494045451200596104),(2761,27686410889),(2762,47270107673),(2763,8142873914863257),(2764,7614145052089997),(2765,49901219),(2766,7317582353863036967),(2767,22588495497),(2768,30253596313),(2769,16042295403205),(2771,31316856463),(2772,1035019521535539957263),(2773,33484298981),(2775,7755433907398793),(2776,61978811),(2777,30922330279),(2778,12392677319422029),(2779,8777495594233497),(2780,63275710),(2781,8495889228341960),(2782,3898579699181883524),(2783,33479295647),(2784,7894587353676952),(2785,17136699139222),(2786,3377775690885187002919),(2787,20080727443981),(2788,1840990801406741001),(2789,27699004047),(2790,3417358248720916),(2791,17144220045977),(2792,4088545416614408),(2793,12943195433532),(2794,8597929985079859),(2796,3392345773233689127),(2797,4494185912330713250),(2799,8742233087967793),(2800,28368791186),(2801,3842111726177807),(2802,4474127646628019743),(2803,4511425703418881690),(2804,24202297252425),(2805,63289531),(2806,6555859303554600),(2807,32275014287),(2808,8776879538801800),(2809,17132664727699),(2810,8777841881485974),(2811,1588262008593855513),(2812,1750639675316133407),(2813,2820188948675092),(2814,4512232880514886826),(2815,23380216818205),(2816,17144363713698),(2817,65389269),(2818,33479305881),(2819,8811377389573274),(2820,19525063157772),(2821,22825489696797),(2822,59091537),(2824,18768477825036),(2825,33618507963),(2826,37031556),(2827,26883463817),(2830,595841864647958121852769412),(2831,9575587851279372),(2833,33617721537),(2834,27692703370),(2835,17143945318031),(2836,674479280155281863190),(2837,529930735412725432733193),(2838,1108825958294313782799),(2839,6489307539484996105),(2840,31325260429),(2842,65383064),(2844,1443936746965589533),(2845,1443936747368242717),(2846,15490521054360),(2847,1587452352362983956),(2848,5439189171741),(2850,3416946065551880),(2851,849633064447442956820),(2852,4088545416614441),(2853,19254487038489),(2854,17143550546568),(2855,19251266088473),(2856,850138490570293909512),(2857,1737170469836129591343),(2858,1736990112672211292710),(2860,2038447081072115229),(2861,10033394724647446),(2862,1533514919464677910),(2863,2995146326817305),(2864,17143552115874),(2865,25953136288),(2866,39132813),(2868,7894513927352340),(2869,14539263310589462),(2870,3176386031698072072),(2871,16524005974665),(2872,31327619733),(2873,4087236379032089),(2874,4087237056412185),(2875,31184736931),(2876,4185333223974268975),(2877,2208571672935683616815),(2878,739259162744865433608),(2879,9857682924387865),(2880,2819222849468940),(2882,9579991280157213),(2883,8777501774012585),(2884,1736990112672209195556),(2886,11014994934297),(2888,8777502049788073),(2889,17143550546585),(2891,7659361836674353164)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s34575,get4 s34575 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s34575 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x89a9ee7df45ef17b9d197e1c9aeb0341930818191010c01e010822d7dfe33a89a5f6f2a6a0f26b3aa2a8bc5f4300a801208b5f3b08482064eb5f377acab017c7e21a39b5f1b5709f0b2c895a57c1cb225e85f0325b8c7d27bcb1e27b5efb08482064ff4a1f09682ae287864d7b6e3865d95ed73328db286c58df04898deae35ed397595cd7b1ca9a7b0ce0288e5c9f0819c9d7acc0169a95e930a69e7f01e821d318cc626b35ca70839e45727c68a7275b177299b167325ca716d85ba7295e471fb895e9215e3f6668df5785e2362c58a7626b8b2e672810aa4d88822079b92aa6a5fd782dd7267e84227655e0321f86c9777d9b29e85da334988f9494c11632c925158add52768876a1ee856e2dec5ca2de9dde58a801a9cb5dff3a384ce1268eb22d987069cb9df300da6f92dec5caa25a53a2dea8ee75f5daf092821218e5da375487ba15b9d5f1729d5e75f91027715d5f76b85cb1729da27579df217685e2740a9ae75b5da316d85be16c85ba7689d0aa6b9c7d172dd72756a24a17185ca71ea9ae7625df37569d5e1779c75777d62aa249dc5773cb8685352e3147846e84f92e1771ddb275c9d0a1799c7d76cddb274185f271e5db317685de7195d7f8899d7e17d85e27415d7f76285da7465d6725f896e58f5d137449d7e16d9d6576bddae58aa112006a89176bc092a388b7a0e65d6b7f39e4a75a85ea179a00e4409ce975adfce79285b67e75d531cc87cd753ebda57a5d4b57a96061d495f174ee87a4dc525358d80e24945d37095aa0d74cdd32102841677f5d337cd840278f5d270d082529c4a39137dc5a29a78df68bc5d1fac5a31d72bdcae3404b2325b9f0e08490c269d8b21739c2ae72be4960a9507baca823e8f44f630588f6241ea41a8c4511f2f0911e1ff5cab8c187b5718c71e1c494a9554ebca556873a55c4f1b1978f1948ce76648c95521d4875e5585553a899551716dc5a7189f2616d9e09718c5ea16f9df1716df4277d85d27c45c577c69f3216f9f6d70bca2a83da21970ae4a239a5c27a13a1ae8685c231c78212705e18e6ffe0e29725bfb29b905e3d0a43e2175bf702c89166f95bf3358a7ad1ffcbc201987fd6f9c13e0655be32ee841281b5bd3331852611d4dff3838dfd59cd6aa55096ea59ca80a51e56ff6f496aa5be8eca5bf5bdf29f8a450cbcbe21118ca902fc0be0cb5bd36f496ae3b397056f4cec63b496b16f3c6e6a3886496f1c5861d4866a7e25bbf3d489fa76b5bbb004a4251a7c17e1a75bb7081868ab234f6b3da9af168dc2ca68d9ead66fd9be68b5ba70ed86556e7c21208193c96e4c0169005b6f0968ef61965b6b0819b67038a32965bc66665b5b6308394bd6cfc6920838e067395a3b68ea2392f7cbde2f6a20d6c9c202a7d5b171799e156c3c69299e5b0b006810d6c0c75a4a95af32c191116bbc3267075adf02b8c061429f0168ecbda39d55b7625834656d59bf66f9ea1689c092ab75a0f39d994a2a2835967fc52214c9ea9673da5a0fe9f5166fc412774599f26eabc1666ca9a88e596f1619f85655c3260d74a2f28a8a2e193593f1d1970964dcbdead159331ec9441640cd6e32f88da33e49b30df89b626c8cd68b956df0fb96dd63cc5067f958e30098d55637e18a9f058d718aa3a5621c42e9e8582b1069931609c5029d5582326b89baa7856df301aab95a2c50ea6f566f020a7f159ae7d6ac8566321497dd597c326937537f10da7994c5c086ab653030c9a1814bec8828f752e302b85360e952df01d89b226e812aa664a173e590ba6354a132848a154b6e9d634b52d384ba9ae88352c3300805a1048856991a06d4afc5ea7f152934a497f14adcb722dd8d494a8c97625f98291b5c03200f818d04ec3261f087863a392b60c987c24a8813a0d4ab960d7898a15f878a190878628a8b422428b322bda6de1b580f211784c23ae52b70c987c21e283261f0813a0d4ab964a8835e262857e2a38b42244a25a2cc825a90ea8669c08a461e189b6828ab614acca4e92b52af294a2553dacf6a7ab52ab25c897e60952a725cacb14a8c3261f09285246cb32289891a2bd529323f987904ec7c20c9813a3739285445db664a49b6d1b9d1161b9993672885ea73e464b192aba67e6528709f835d04ec13a1cb92854a4c8ca6d8528b00a8036063464baea8649167cd4a43f859d49bcbda38946e7445993617685e272b413b1f0857e113ab960c983520d78a8e04e82ae28b80be9b7818e050926d04ec7c20c9a4deae586e604e8142ab6926d1b9c7c20c983520a492860d78a8e1b9ab95450e7ce03b46e706380c600aa4de2cc822eab69dc22c58c164988b4a2cc890a26086e605a91414a1c7c20c9878549bc35e2cc8b1a2bd8e8e1e1526b0d98fd680646eb33185261ba526338d87891bae77684f84751b9c6ea1b9505b10d9059497d25e7dd8d8a7de525f3598d727dc525330e9a05492c12a245ac49491cbae3008eee9038c5148ec29ab0aa40548dcdbe98a52339d9966d) (ReplayFast.packedGroup 6 0x5d3630f24e8b0e569816223982ee5678f5e26090768c395ad8cbe32e037aa39446c212183911a1ae86720918f3eb2e9a760bb81625e863ab5d19c225ce63a75c782ca863511b1c793a244693b9449d12650163874fa9c224f860e74d495a6839959d8dbc7425eb636b570a80a5d8512757091265ef634729199b2ad951b703891b58cad7be501984a8749659885c2be296871e88546bb29686b9839c24619ca0e58c8c72e980631f20a893e0a3a3b58c6c162b08a0a9219cc4221962ff1489d2d8b4ca52a6562af159abbd892d0ee33d5fb77ed971a1d19695885ecfe880a18d83fcb0e890a146483609f82c85a57edc73e1ce96757e8dc068859eb547dc94647d5f0301d9cd605a5e6f2ed9add768cb669f8484300a824e2105bbf6ef9d71749c4e2a4784e96efc7b275142eb13d82e94d2c9be08987920d69bbe4d282121979c796efc20aa6859f33659f4d5ebc2be8639bbe44d511b0b297ad3f6c586446a5f63f689fa27dacd5625dea23629ea50cccace0cc58930b287165ebc73a8639a7640baa015bac54a40b87b54fed2ea4fe81a25aec2225ae53fb27f92ea08897ae4fe97b25baa1e262556eb1c582ca5bca2a660f855203896e95ebc9fe4ba93fe5bd97ae3b398995ebe2a6154984203898622c48162259a6ca3ca9a764f797b55bad862259a6ca8b4a3115aee1e2626568fa55816261853ef4a998614f7c2ca1c582f94bcc7b640b9a764bc52eb4ba989d4d3c35291152f38c498614bad8a23b289fd47cc55a76849ff088980527cc3d6794422308894fd1d6c03605a42231d689fe088a14256e475b1d691f227f822285098622c482be25b92ea4bca31a61590be4448b3e27e89f27ed9842b4998814bcd2ea61891f2628975a298a31d4bac75a088876aadc475b27f822285095ba618875a5d6989e45b96f51d6d1f227f8222096876a1d6a249403c07a403810d1d6ca9a38dab8696ba3261958596306843a88e42b39a184e1095c2560ac422308889fe1d68342a2b51f327fa6c66265053a0c9d251d6d7b656e89fe08898621d6878eadc475b09690525bd896e0588b121d6abf279b8a4a27e80d293b8639414e6c67c096ea4149ead088c9fe61891f20d092ea5eb82ca9b19892892a0fe0888202034816225ba2723d787323cca5461f552eb5ed89fe47c98620b2a6c625c816262692f24baa24a749a0fe088828608080d2156a2ae89c51f362797b6618a32a56e50533db9a761c6a31127fd4fe41491f206889fd494c012b0a51f327f905228891f24ff51f70588b1222ca53e93e51f3414986262795ba25c81622c68b120af823e45ca5165b6a9368bf96b945cc17e67ca8b545bc75e4a949ff4ff986241489fe45b81622c6834a91198424148b1a0d29fa28ee893a618988222c96f6061ac3e8bea3e145bd7b641489fe0d2a11e2c6a4468ee893a61898424ff80e205882ca628989e5bd8c3a15681de3ca8f2e69d905e3d0a312ab1a2de1c3a8fa49449ff41498627c0968e8a989fe45b91724d393de827a3464fb49ff5ed89fe5a390528c891f247d95aa8d1c98a1cc916a34685767e6a57e3786323414968e8a99842618816225980e25bd9e6f7ab817e3dd8f3207349ff618968e4149f0227f95b95e9c71a6ed568f4148b1a8c8a3464eb95665eb97a6a4d978e79b968d8d1d5ba62798628cadb025bd63234ffa322618609f060a09eb20a50a4da870e424a5563dfaa8127fcb1a2c489fe39fac458c8d5ba8f3989d7c0c2be0b29565414d4fe41493fd08cc68a08c50537c098624148162626896eaca90c64358f423cdac965d6a27e05ba5ae15181d5414d8626268a6656e90525d6a31f92b96f5414eb827c0492f24b899d003c00e2f09052200631b56e975aa7e96f57c0d4fe5ed93fe6269f0261863072b18aea3ad62e7081a2318b2c7721f262c30bba2af8b481dd8a2c0161236267401a23d895c1be750624b6278ec6628427792ea27e1dd827588ec3c69e88012ade622724d8189883e20293661e36018ece62861b3a1a98051f4c26a1dc8e36195ab8687882d20ce87d2844ac4d867cf723d08692891619b060a3b2a4e5e6f25e817e79b99f3674a3d54b4c3e268a4ef718f86423bd4a2799f92d2a24a9e9246c0e21a0a2ca07740c70318a262bd891a67c619301faae5862c07ea2c5b9f022aadd175c3820dd85d56d8db9e6d89329860dace3ac61737b38522707616f7379e361739f89857c4f613f9bd54ddd1761a0867e4dd611b8469665853d7023b3970d84fc18a2cca559846cece5964d13344a71e88680968dda521842def61469be9837ce8e1c160cb1f887e62498189823ca1a837608baf8966e22660878868e75816c72a916600f3d0a5691b0c23e47990961f298561b052af2c292ad7fcc78e1f25fe73768c0e3785fc72c78e863848eb57f0c2be08facb60bc5f9f31aa3397e5cd563755cb77e59cb672e5f97a2e9cb772d85de7e55cb772f85b272d5f9b2baa71a8ce5f9716e9f157e4c50a79c5f7f)) (q (ReplayFast.packedGroup 6 0x23dca5224f88f555ccd1a45a8572a224b272c9a4d14d2c0ea4d28b2261e534b03a98ad2b3cace88851b712184822e9804a38fa77d449c2be0b29571272c35e877430719b96710bdc78a75d40eb03a83060bd91b61c79126272aaaaa7c999a8c98e0230d934a0b2a36e5699c22567512746d9126aaa8df657ca80a0afa3a957cc7921e095763c6955d4d2d6065e4ac925e851b706889cb4498e36666a1ca3809f1a0af91b6293871e272999946dd84a084871e84351271c7a36a7c282be449a80a86395f259e9a7619fa3ce5ba51270af8a4e272a449408cdc237384f1216c85a0d7a1ed208ce3238b8d0903ac2f60c180ea40888220af87928c0912646d93b9408e216208c7928c093522089022449482355d9352b2f955d03ac2f60c1882238da1ca03a82be885a38503ac82238da1ca59680e9208d7462088b3a4d2565b26f8792325a44a0898212380965a38d9a0e71e87aa1cb9c7d596d65a5d1e216a0293a1596d352b3a955d03ad35254d95a603a959d208d5c2557aaaa83943070bd88220c146bb05886b9382cc9682448235d1a2c62088e36666a1ca92e8e027b0965a29382129b38e09596cb0e22a97be596821219f927d5d1c27620855ef197867e57b4ddf912a4ba3258546154acee4908d1a7db8dde375a092add42772a6a0f20948275208e2c65eb974677f9ec27b195f21c7867e2085ec71979ec25eb871e208e1d624e897625b882260c5ec3157855257a5dff8b197ae6ffa2c65eb874664557475eba44a77f9ec27b18b2219797457b1ce021c787b640b8c5eaff5ec3154991577fd7ae64587466ffcb225d159172c896d55ebd7025d885521d182121c7a3dd09dce3609d511b058a079193c55e5ea43070bd8306193a57a262a2a64fa8b0e26f93e2a2993f20848a5288a464f0bd830606882f68a9864ea7c911a1a0a4168cb9791193c20a8a997ae058864e3d6ac11193c20a19357af5e8acbe5d157ab25980e69b2511b44697a11aedbfe0bb464f3d0909e1aea5ca5ce43070bd864e0c1574f152927f1c5a3350c1c3064ee94060b291b71c58a4e27282caa94a385272ce0244d43070c189ca408c71e296820a46d8e02479912242a8c5e0b28ec243097a238290221a08c922a497aa09e80d296e51b738d8a5a082a44a8dd8e0a0b2a59a446d6428749831382d7a27919791272ca5a2c3871e38282cab2f89ca44897461fb8e02a949739382c20a5c78e0a5e84ab73248a922ad43075ef82ca1c5acbe44897623808e360c1464f0bd864e50189332c893e9193c7928a6871e1938b2224c4e0b09186ba19ca0fe9158f3e233a6b124cd74608489be089867224c464f1e4a29a19349331cb9cd9193c2125d8acea1ae8e023cf8c5e61ba5caa9498490c1e376912a3290bdc9320bd864e382830695e4e0b1938ca224c464f0bd89325c2855238242f724c911a328a57a1e482f615591b61e1871e084974e38d825a666a32619386563808e0ea38aa668ec879e72e51b795e82f62c68a8a2c391b66668e02084871e49f97aead88cf28c3527f6668e020968e3626f87361d3879e19386561608596456a5f688e8a52ae7959d46dce8e2c6a57a084871ead8872e33c8eb6380a2f50bdcb0e55382bea0282121c7967a0bd999a3d48e02615913627e8a5294b96c226096e5446c9327b08556382e2c62a28b0e08499161c7911a77f8e3638293ba1cfa20a69d902e1ed867e39b8e764de8e02327a6ce29493e1382cb0e084871e26f82261a09ec61ed902e40c9a763178f428cf82ee86391e6483a24209e927e0b08e0a09091b57b1c26a38d87921cd9cba39daa661955dff1c7971e4e8a3a61cf86828cc511b1c79119645e2c608489be0898b1a2a28b2e3a39ec6645871e1cb9cbe77f9746647c1626c159170b68e3609a877689f80c6291991e1e799157b1c2121d1871ea80902e40c9a763d082ee1ae81624fa5ec38b18a8a4e48212296871e7b1969ab2fa6ce7b096797b1e2c64e4989259ea27e05ba31a5b558933a38b1ab3a8e02b09493324c989179dd95aa369e75624d8aa2c8987524cc932624a3ba3b495c28da871e1d39ec65eb589324ca3fa8ee8ed21c785565ef88aa0b2989238da18e69d902e1ed867e8bca3265968e02327a6ce2949849624d7be62497618fee3ba3b482121c7a3fa89f816e8c6986d8fed7621d1871e155a3dfa80902e69d82ee058986d8f4c97e07663cf1d3874655757974a997958afc0260f3493324ca2be3b4a21657063bb3b497018afe2be24c8ed21c797be5c088aa8cf8682155a3318afc9323b497028ee871e15587461aea2bea8063bb1e4a29a5d863b7a6980861d649333b494050c1d5ca0af871ea02a18e5d98f526669856380913627e8a520c1984e26089318ecd7ae2c39576882a6ce69d8a5240b959e1eda53619f95355d3e76624e8b0e8ed955e8e98f523d698568ec909e943974e27e89828c597461fb97398edcb0e693989255d62f72c3a30e0af9a4e8bd9746294ac825ce8982) (ReplayFast.packedGroup 6 0x180a2ae2a9827657c95cd2a9c276157ac1a3bf48038b1855d180c55e2c68276a58a25218086fb1c39c623a39169180c2761d9455f09d98ae09d80ea1e4a1e23de82765f188023778a823de82762c7855e884a69e5da87921df8f19157c7162008b0609d80ea1e482028828f523d68f5e69d90063f8907643091125da865e1618aa61ce86021be855e4a492122ab9119200cf7a09d97c63778802a618dde496825220082761e48b068828f5e69d8f324309112614a2da599929219f855e058896e49fa512075480309d88021cfa14d200c2760b28802328920b154a14d328c2761e48dde3de9c622c18ca2614a49a4a492ee5994ca309d8f7a7188b0644490c269da31261e480309d8ca21e48dde2a082020859e924a4a14e09d8b068829a76430911261485524828802599a692623525b09d8f7a5f18f7a09d925a5548dde7188b1e1e4835e2a08b061e0976a57385866939d62080aad5496c2763de97c609d8f7a71882761e4835e2c18dde85395cea619a35482cb0619f974d47ecb3238fa9fd464e65299f84e53decf7a464493f22c893d464c0ea09d98a1377c27650382761c786820818dde2c191925f1a20a69d902e853873e15487b5464c27603a93fa3decb1eaf58ca1377c27662b4d131d1874e5564ca309d8792ac4485f1f887e6889466f7f89ece14c9c1d193ce1a3c78b1e88b8e8e3448ead0c1ce02181427703a82760c1866e1938e1a2174a5f1d28f79193cca22a28b2e297a4b6a9fa8328c9aaaa83c8c7a377864e1c38f2b8ce9169193c2be618a312b208f5e3cca57a26296461939835377ca5eaaa8a8a92d98620588b12549959215797aa3ca9a764f781a25594a5f618871e56ea5aa5d649cb38699990adc8ae0ad8ba519bc30619bac0ab1a866f0c1827603a95ba19b82be95e893a5a396ed19bd5ba19b93ee5bd466f1d396f50c1c2764bf830629f8b1e3868f1e9c7a22e27887de025866e38d999a387a37693c9f7d19bcf1e080866e272ab9a496895d272d20a257e71e1f7acc119bcf1e9c78e1a1e4a44a57ba14a19ba92e216878286e9fea78d85d27e2491b76a9d0e1749d61216cb1eaf5466f9c787de47eacc10c1d2fe09d80ea1c7830619b8e3687295ba62698622c187926108a5e2578b3e6c989c919bd5ba626871e4ff9efa88391910c1c7920c1891a56e871e5d6a0a6ae69856080902a216965219b96f5246cb0656eaa6a24693fd0c1c79256c97521c782be1d2a0a63de985640a92ce377830659252cf5d4835a08992cd4bfc0ea4da92fd464c682464536ba9c96e92f7ca7e2c78e1a38d8e722f7aa7e9c787de3c78e921cba0ce86b8c6e82852ff03a82765ba8f1e08092fe3b49766ae695c94bfcf1e1e496721e0a1ba5d88f1a5ef52cfb4693f5392c18a2cc8e49387ca7e387aa6124fc93e8f852cba38aa1941bc6f69848701246c71eaa8427703a8276b01a57a24ea2c62c6906e4bf92ca893a9f2618936a2c4816224693de3d78f329b2855215795d94b2d3ae0898e362a293fe4b29efa1a0a53639d9cba610844e03899d941be2c64bf92ce4bfa2c641b53af15985525bb52ff8b181a20898b1a62785661c79efa1cbab6272f9862133991d246d3ae5e395fe7ce855e24652cf61881622c48b1a893975a4ff97b6610867209195fa4f752cb1c793fe5ed96520b292e66ed506f627975a4ff97b6159873a41b426f26b826d218eb1682c485f2c5a24e2a29c262f78e69201c3468f2415f08180e2b3e8a6e03892ce4b2985e1a0882a09ea2063ce8f3e3d18ab20b182c20a39a76840a3e20bb885e218817a0578bb620152f361381626d952ef058867e72a52e72c498614a0dc1e14f9fe1250c566a5c427703a82762508e1a9c787deb1a92e64a08ed266696794a0cb063c782023868b1e3b49282882873a3d48f5e40190764bba23e39f8d1a3ab52ef9c787ea88f8aae44698754a0e71e1f7928292fa7bd4b9c942b1a871e9c787de3c7820238692fe5ef999a5d88aa6159a4be62a4aa7197873aa80927e40a8aa689949431e4986262697b62c4816225b93de3d49a7686c89423fb90c24ff91122cf984227e89f6324a326826975941bc2ca1c586724bc427703a967209d4803061a2b909dc71e618989a1e496ea200975a86f82760d8480325b81622c492e64bb865e5bd85521d187b672a902e40d903a2ac82c60b09a7641b8f324338f6223882ee07591122f0806e200817696256eba1a989959ece1a2c78a7e4969ed9250c79286c868231fac8a25789420349842b26988159cce1a2c7934b3a3ac253eec92a06240eb03a87924a481624d287923ee80ea09f893a573ad025c34eff5c195c605f82be3bf965b058987157cd2a661e4fbb4d2a2c603a965a57c934a5038a5a8a98fb9596d5f2068934957cd34a03a87922c6a2c657c97c662c940e5c387160828a5a4a4a31a3ee8186a4d988d57cd34a03aa2c61e498b2503929208298925daa27e05b871e8c64fbb03a8b0e1e497c650392923ee9851))) (q (q (ReplayFast.packedGroup 6 0x54947475648746518873a517559352894661d4948d55ed4ce559d4861cf94ad1d1c73e1d19489090c2520905553ac7a3654d7d3be039935d54fd53e05f96a154fd57a0619539549c0e258b547305f818251c54bf0838a5a97a4d27544948634994f14ffd4ee1fb94d93c3ccea3c353f72eb9db94b9c0e229b905e3d092e54fcc07691a53ef79685b67eb53e707c90090ced7da1fb97e90aac2aa0ce53df156854e59553b76ea98294d3d5de1569655077c9ae077530f05fa5494c1eace6c752ff03880de58252f3037962122bce1a089400f22b800d4b9e3f688c516308286b938ece3a166a35941fc55a7ca50531cc8d1a15da8fa40bdd263ac4f7b0589b813a4c772acd8b364144d2b061893d2d2ce3e6e948ab767852674b48630d7a261201da5a7d3884e7d247630968e8e26b8a823a4916247e8ba51c7deee800851e7a8471769685570699c050c1c3aea758d2903ae52213c400b3de830600297025ef88aa03a43337f39aee75c40eb15492fe40b9a760b2871603aa31223f430700280eaac1800a03aabd62c788fe626871e0588f6603a42b72c392e509fc98a09f427715495e1036c72ead8a9b6828400b00282761c780da0af907e4ba93fa2a38b1a2d2986224e898a058ac82a5596d9090c33289440db090871e03a80da2a3800a09d98624baa2a68b18dc6564893a26295aab1d953d090c0ea1c7800a09d93fa036cf6605888fd002c0ea3b280ea23f800a0af871e8c48f52615a8765c2800a0af871e8c48f52615a876b20a9625b9400b03a8eca00280da8a9880657240db090a96203695c9090c00a29d8b162018b4a24e95ae03a88fe155959d08ee45220740db2018009003d0a61c0400b1d88b161e4934e03a8eca1d8800a21882b608180ea29c86861c7884629d8b1626f930e4c188fe5f08b1205882ca89da2828818f523d78a0a08e8242036828e41d8b4aa4d893a62288b2a53a95a238817200342b72188b161d8800a3c28a762cb82da08180ea29c86861c7880a26b930a23f81620bb8f5a3f88f4295aa67a5d98236a5d87763a482b6160830699a486300294091d8c0ea3b28762002871e08180ea1a692f223f476300280ea3b29409057d93e5d9400b03a86861e4ac7a4ed8a762c58b4aa58a24e2cb9166068826a24e89ae4f993de058871e0579b5e1e89b4a15c8dbe2189b72a3f800a8d1415f2c489be1cd8762154815e5b053e74f793e24fc882ab1c93914f7c8fe03a53b703a86861e481a229d9a622c5ac7a89380ea45988fe0588b124ed85726d287a26d783266b981b266a91ef90a91ed4edc0ea04599aa34e93de3d48fee4eb973a4f88e2a1cea1e94ebc0e20399379459ca762c5a65205a9b92459539f251abf5491cd62491523b01d92394e3c08e05a4b032c0abf14ddcc0aae2536b0f7ab914bfe0d603a52ef3a39da14b3c7924dd47d386f87d149fcbae6fc525b38d9a391d9cd761d9520f0feaad147ac94694f51730169be11ffc8da1ff4dff38b8dfd446cb0e483511301791e941fe97a03a503b08894bd40dc08e8de4f7b3b380e909dce4609d4c8fabf8c8d3d8ce1aaed4f1b04f96813bfc3fab154d13296abed2bbc50aad4476714ca0b50e1c0d20e146fb66e967e06c99a5157cb1629d84f21388132a624557b1d954d077e076a6240eb03a827615781de4ba93fa2a39a62155871606897b1155c1de03a8276157855661897564fe8b3a96a95b5077c55e077a9621bea2a63dea3ca15582761e48aee1d983465cb90351d9c27615787660774aef5c697425cd903a0b28b120d1939e5cb8aed077cf7a157a3ca09d8efe0d19c6207785663c69871077c1de157a3ca3bf834609d8f7a4499c62155955288d893a2c58a763d88a5e56841df3de855e88d893a8f2855609d971a5d987160b285665d081628c48f5e3cca0aa077907e0d18d1141fcb164e780e25cd9676a4d81865d2503740d82ca09d85563de9fb6157a23624e8b1629d907e1d8a3121548f5a5af938e3d0ac9d41fd85a60b93e641f96d140dc2761558f7a7ed855e88d893a2c58a764ed979e5a5867215487613dec55e8f28f7a0d190351d9e9621be876540ed742556ac825d2503715582765da95ce61e871e96a4f7b15781a23bfc55e2c5879215582765cba23624e8a765da987a3bfa2ae1c787630588b121d887b53d8cb120588762a804d1315582765d096765d9955a34492a53c6c55609d976696a95c53bfc7465c34ddf0389aa5280ca022c94aef0818aed200e2fab0f476340b903a69d8f6291082ed180c2169d145571578b3a09d80ea2c685564ba93fa5bca2a62a38b4a698983e24e898a56d986261f96e2154aa9d155c7921578602b1e82761c7987a09d855e5c386025038a7609d8682081880262c8556377876205ba319377cb1209d927e1ed97c640da27e3ccad09200c55e2c682768a98b4a614893a1548801328c16245c46fb15782761be4aa71a08279200c0e28b5460320082765c386021d395cd180c276200970e) (ReplayFast.packedGroup 6 0x1f591a2ad396da468ab9623a87a661f99ae6ab9ab26a89a2e236850e5754e4f0d386da03596c2393818a56a8c922118be20dd974e5b68efa06f9b5a1ec841658655ab1b6834e035a12e468ab4e56a4e4f5b0834e1b680d623a8be20dd8e4e1f7974f3d8a125393d6da468ab4e1e98e4d5b0d6da5d396c160fe12621fa2355d3c34e1b680d65d38dd93bed9ae6ab9ab26a887fe32f88da2f08ef95d3d74e21f91a2ad38e4e06f9b3a6d683ea1ec96215d3cbe284b8cae30695ab39381be6ce9b5a0fa9931393d9ae6ab9a2e69f9aa20f987b2236960d0d3c0d65b686da10c8e4e3258c9e84b974e1f287d60d3983e23aab96468434f0d394e656a989366b9aae2369aa160fc9a61e9819f66b81c6067574f5b6974e1e981ca06f88ea2669b815d3d9ae6ab9a7e6a887b223697e9393c6da10c80d65b68e4e5d391a25b087caae588ea51f87a66ac850e68b4e4f1b684322f880d60dd8dda3268c6a84b8e4e1f287d62d9983e2628b1a062a64d60fd6da2658b3223a91a224283261b5a33a7e187a66ac9a2e6a8850e51d47a706f9b8e6e287a66ce51a35c199ae06a99c5393c0d61b68c9a84b983e1ec8c6a2f88c360dd94b652c91a25328e4e8ce8eba2c7903a1fbaba206f9b7d60fdb5a06f9a7d5c1c1b206f9ae933fc1be6ac40d760f8dd603586da5b684a69ca8cfd2d5cb565c1588f6b3a21a39d8a1a30c583f03586da129844a5b6a72a7c097b22258dda51f40bb04381162a680b95cdd842515546b2a28e7533fd7b251f40d71b6808a5b684a660f816a04a97b251f8dd661f9436326946a33f985215a81b20358fce7129bda3e89735622c41e0fa9ea161fd87e68b98830f99a7d61fc3ea617c4167a2585b0729d91491c85249158536919ab268b84f615a8fce3f18fa2613cfd27764cff5b687b269f9fe27f79e8a7b38cbe1438c0aace95de3c08cf633f8bc22519fd28de9fd560fc6da022983e05a802661083d29e5584b06c99f9610d8426aa84167f65843107841a69f583f1b6808a129816a04a97b250d97b25b686da10c8dd651f58376919aae1b799c55edda7e06c9c1d5ece10a14084fe71257af6aa81b271057ab0939ddd1b6c4f25d186d95d6df521039f291b6d75a77e86da696840a7ca57930f99e315d6d74a5d6578f5e39a1a1079e555e3c4061009aa95d6c6da5d69a1a1059e315d6c6da10083fe69f5757153947d5bded1210083d668b46db13c86da5bd974669657530c9a98d5d3c7d66ef94c55d2c4f25d1c0760ac4f4f3d39e95486d21a766573b25b96f95cdc50e9d2571b3c696c15bdc6da13884f204c96f69899ab15bdd6da1b684e213c813205a804e01d808e6869aae49a8cbe3e2cbc63e2451b143851a6f64f233008e561ec8f2269785695bcd03658b9aa267183661468f863f2856a1ec9a7d1d5c7b21d556bf1f8a225206cbc69ce8d451e8c84620646db1b687a277e9f567d6925e08a47a35b686da37580d211994551b6c4f21b687a277e96be7d556ef2329f495afdf5a7d38d6a08a56a307281b270f47a313c86da1e881ca80a47a35b684f21b687a208a9697072a0251e8c1ca79446db1e886d94b6cc0a4b6a7751e9ccbe57747a302a9036138850677e9f5a016926a3e086f29d3a74a701853a7d1930275145071e88d9a1e885061e981b271247a75a28f9e3e18d465a547a380e9e5a5a2805a85f9269141c5067939e5e2f08cbe5a2a24a3e74507138805a49a8f823e186f23f2968a141a00a4c09d9d141c7a214185691b6c7a65b884e25a8903604c86da7ca816a339c0861799cbd1b6d6da06c9c1e1b698d216d9c111e9cce613881325af9dfa7969e5e7748d6e03087a678c818e1eca2ca5ab8516792930274256bf3399036138805a49a8f863f296ee79e9ea67aa8d6e5af56ef138813203087a6063a2ca5ba9f567d68d6608a56eb5b096db3668d8280e56c351f85525314ce73578ce65b096da5b8de7a06c9bd91b6dc3a7019c4a70d83661b68f4d5b6cc1a0f180120ac56c3138ab4e79e9dd27a99eaa3518f863f296bf3d39e96748930304c9301339c0d21148c823268c6a40d8ce659ed67a5a8ddfa5a5c1b26f2567b59e83663e58f022f48d5e03484e25a3969632e8cf606c9f555a5c1320df9dbead881a22b1899605a89360048022021a4a69648ba689f859a96b835297e568f712822a711567b7d281b270e4ce73208c9631a84e204c998203087a6992818e242898a59e8b92339967f2d98eb27e18e2559ec37e76f877638e87ca2e9a83646f567736fabdd594c51e592c6160e951536b39151457cc0e457564702c810d56dc89656d562f02d843e57b560b3098ce22458d5957fc87e84b55b736d95b557ecdc2b3755f3373acdd57bc0769e2510b23291094a8c96e4a855e313d8c0631490baace55df5a2a9d64dd55db0f895bb4418f820d955b7303844a8d355b34c780e251155ab53480e24cf559f185a39d240c9022915593296acfd353c9163534943250980a1589615549c0de)) (q (ReplayFast.packedGroup 6 0x6d3807e1c55473035905201b91d64829f564119f523ac8e1a3578e465089b7213a54230f48bae1299eb682e90fa43a8c5a3138846301a4c279e9f4a10b8852696520b4119f523ac8e1a1389bf23098d4279ea6e248250473038c966fc902d3bce80e261818a88647ff3018c4d01bd0527d580d601b87fe52195123628d967d49f4e3039a3aaf790fe3bc47ff035905201b84e27d595121ff90fd3bcc432b2948370f79a591ffcc0e155cd8a7d441771c59b4d01bc17601b9052035945a0dc84ea3388556356a0563039e7a7d483f67ca455701b81760dc84ea4149b4e7d58ef27d388d253b4373a478eb105dc4e213c81324149dfa01b80d6516816a004807669684120f79f529e49e7901bc17671f8d5e4149f56035948601b9b4e13a8ce20dc8de23bc8d5a2ff9f522eb83d2265884631490e641187fe7d2a73221e9a5a20d85553bcc0d63388eb22fd9c7e4149c3a350898672aa12e2c79f4a4ff82210dcc0d64148db61129f4e0709a5901bd05270e80d602284a601b816a7ad802604a9c06b29852a51c818630983ce7d18772508406f0228d323ac8bf63579f563508d3e8ce8ba689a806e37c9f15079c08a10c816a04aaca505dc0d671f9baa138406f0dca1267d28bc21f6808a129816a7ad811e04a9eb282e9c0672f90fa05d806e0798ef1482cd5e7d584f277ea7d62f19f4a0d98f963c090ba3418cf62328b627d38db67d48c522118995470deba6fd9e7a0fe9a59462c1b6701505370e80d63ac920a68390522c68eba336918a3858a8a64091c28215903414918a95e8b1a3ae80d6336a2a62629901462d20a6839512414920a378a2a646280d62c68eba26285529b181163a38cda6e98d5a30987ca1f59842ae594366c991a1462d0524828de22c68eba262a2a63a18e8e0358cda3ac9ba63568c2646284ea6c99485462cbf63559a4e0e38026389a8d6042aa228f250534829a0e5449b5e40b90526d780d6462920a6dccde2669dbf235099a56d7d052035920a47594863789b5e3508de2669d9a62655b5f70ea1826fc8d3e13884ea265808a94d9b71626e8928a29d25414d486414854e516505371f920a3ac80d64148bf66d7a555414d48671f9c6248280d662684ea4148c26350989eac98461768d34203894d9414c4ea138808a34c920a3788eb270e80d68ce816a3ae812a9e18ac22c7a70a98c905240e8e263568dea261890e76897b6758ac2d5edd7ae39597b5768d48253aa89a535589b71f8eb20359baa6268b863078c229bb9da176ac76e0d55da33388eb23aea05a2b88ad61239a4e0e3802638987ca1f59d620d5810a0c89ff5758c2a20a58a45626c0d61298ce24828de270e8d5a261891684b91a264f988672a8b1e51d989a7079c467109aea39588da53a5cab3aea05a8ce803e1235c7f5339c635428ece5455c3b0dd837e1385c233039b9eab784ea0089bf16f8dd9a76388ca7645a4f7e084a6468520b035920a9d6a57e3038eb22d99dce35290fe3378cda13884ea7e18eba0228b1aa2484326938e25482d20a6f85bf30df8ce2860518b462854e4905be3516854e521520b48280d66f880d636d84e213a844a022a68a5d45be336d9baa11284a60675bab13c9ba604c816a0048076955876a964520b0358db61548c9695f8eb24828b1a88d8eba3a18e25482d20a533520748181696e9c4e2338a135693da4e6c9947d45ecc0e43f455345e8552a5f5b7305aa2be6c95b678b2a3260d55b5f1388ce284d876a5cd5b2702284a605a812a627419f612819d481c076114517b519854e51042830a0917aa9692055a0d682118440710183d60fb9e55101ddd21019ea16bbe14e5ad5ae73078e7509dc276153ab1909dc2765865a5f7a788ca7a65a4f3668dae683a5768095a4b3668dae8095a3b2f88ccd683cd9a369a02d66ecce29eeaac2960848d669ca9283c48373389be68968d5a09980fa2cd8c1e20da125660dffa80188da6de593f6df81aa70e59332cdac39647cc1e356590335689962a2a0f1634ce5669258a33099885627c4fe6fa84f66f6589b06a850a6ce44ff13f9f9161fd9c613f9a45612c1ca06f9b815d4d6a26a981ba67157371158c26aba571b6129bad4fcd3f211946db01fa7dd035c6da0359f567d68d6654456c323688d27d295fe7d346db03586da3768dd657f9f4a7d596c25c68dd66e786d95c6c6da37580d67d59f5a0f48c9a112843284b9a5a79e9f4a14696c36d388da53b451b02284a605a9eb604786e90c1cc0a0c1434f0a183265ec40d75b6834e37580d65d59455035c0d60d396c237584ea5b6971a5b6834e37586da5b0842e146947d5b0c34e37596da5cd834e03584ea5b084621f287d6468974f04f97515bac3b61e356c30d38dd65ba55ab04fa98d0d3c6da1aa834d4ddd7ea60097da7919809090c3460904e4f73d9b062369ced146c51a7aa850a712434f0d386da8528e4d3bec13e02f47a71e999ae6ab9ab26a89a2e32f8bc24dda9ce6404e4f393834e03587ca) (ReplayFast.packedGroup 6 0x47094ed8a0c02e8a0a28b37394dd8a0dc7e0028dd25fc947276da07b81ea29289a83de79688d26cc626b6ab88d266b60b382ca23b3ac9ec6874ce1a58460b300b84ee3aca11a00b950282ca1d236e8dbe88e6267350a18188ee23a890db3a68b81c27a7623b88c813a7b683fa1c7623376583fa67e61d354088aa82cc02e13b8eb2540a0b2846c07ea2460b30358dba36f9aca28983fa78455033ac9aee5218e1a00296a65aa8b225a7402f126802d333d61a002945530cd80a002950100be11a9caa23a88f8eb2846a23a12f8c323338e1a088a24214aa24e5378eb238591e282ca1d288c802e57b624f51f96fa2c896cd890e0d688e60b39f1a10d333e0d614a8b5682c92b633394dd846cc3212fa23a89081523ac8e0278caaf6386822289382ee846abde82a42ef51596560848b0e29382ee83889cd893e23a3ac8c3212f9e32abd8e168908e62846abde3548ee6248ab31892d4565958b2258f624378ca23f58a87c214a95e988ecc3215f623301d816a3ac8e1604d9cd631ba1828ce8ced88ad45a002962130cc49a12f857630ca22a36e8eb238694de584622b30c8dba5379ec530cc57630c4eff5aa800a51e4c3388aa2323738d5e3ac8e1a9f58efe01d94fa05a8c3204d8e8a33b623388a8dd23248eb23869f0278c9613516800a58496162c8960d88ade926bb62270328ca5888c9a62238ade24b60b382ca209885d15a884ce762a48115470d4de78c95f276d91c2853620b881a209883dd9a3599d9d882e02e359a03182ce0a6a3aa0b1881cd72362a039875c076a1f61d38538d967969ea686bc3da7f761735ce96cd853e91a7f5611b15ba0e783995e9843cc0e3548d4a4ad8cde8fc8ee5842c9a631bab21839e0d6534607b81e9aa5835c7c258a60cf7a79eea149a02982dd94a90b845d4aac97a4aa5e3378cacaa7a25e3382d83deaa39e3182dda1a0f69a7d82ce0b23599e5a7a983de6ab60b37aa9e5e0f79ab182ae0aa8098d8a80860ab3658da280b60a7829a02a359a025829cd7e365a0396f9c0c26f95edb691851e6a754df5379eda7f683da795607b79483de7a7562758980e24d960036a999ae06b99c57fee03a7a9853a8015ef7395ac596eacbc26ea5c3743c90fa3f4a1066409c3677a9eee104836570ddc3645c9e5e11e9bc970de03211e9c41640d9026ac5247030a6493bfd8a24918efe806a01e08a9aa13bfd8a20d98bd23e58f023bb9baa80b88523bf5bab51da0ba7bd51c3470a01a4709ba914ac52a70d5ff785c9e897fad05a36e923d7f4e02e2349b857edc1ae6e15e972eb8bba7965e136718522691452b14a9bda1479be914ac53614a9e71728dcc678485ba7285cc716d85e67315c3770d9e961489ee17e7e1ca7db81157e4ddea77485226f25edb7b694dd7cee57e7e75f1b7bb852e8004eef6ab9ab23bb9aa9491de5a7979e566869246793523f48f9e56686842278c523f7c6840a1039aa930cceb2385885e035923e30c53d745d92ce1a293d57c6dfda1049a7d7c2e0327bb85327105efb2b58ae23eba79e9e880b6043825a224a97530ccc328605edb0fd83e278c5ec78469621482d20a6ce5ec36e39b3a1499b417a4c0d622ad4d204e88a951cd1c280994726e25bab2339b896dcdb726ea5dff6c799be7425cab7769caa0f89e5e14e9e49776e03214ea00172adcaa14e9e5e66f9b8d72ade4a66f9b796f7cc0267f5bab482923a6d799bf3018bba313a6429cd58a362899bd6dcd23a0f89b5f80c853e7105b2724d8995628d8a20f883fa6864eff80ea02e7969ef26ab9ea62ee8efd693dd4e75a59ff2ee84129f69171640da4611e99c563eda466ac853267158a37959aaa0f79ea15bbc9ae6f748ab22a9d21534d6ee5349eaa1479ef55bbdee280285267a554fb63e8986ac954df7a89dd21039e89534c53a14b9e7151dccbe33d8eee2f19e55279c9e62654c338868c3220c883a2655473233a01948ede5e14f9bc9482db8e14f9ae9470e95223488ca6df50536b48c1a9e89c4606d9aad289de9e68b81b66f640d70359eaa79c85326f640d703599fe1499c49035def614f9be901bd052035806e2c68eba3ac920a2fd9c3a2899f563a191c27d4923aa4d8d5148ecd8a53994d284b9f4a1fb885223694fa6969b4e8f28a7648eab5d470e7fa00f91ae47096c26d3520b035806e2c68eba3a39ba5470c02205a4a2701b8b1a3ae8e8e3ac90527d59c3a035a2a64829f52378898a0629ba62fda12e8ce9f4a2ff8c2679e8a26470946d289df566d384ea2369f82289546f02284a605a9eb604a8cc23e69c05482c0d6414806e2c68eba3a19f5670e8db695fa7fa7d387de5bb91ad289d4de51b8186701471729d8a25079c40a0f69a5a9e89e7901bc7164149f5601b9f52362951101bc716035806e30390fe1389c221c580d630390fe13884ea414806e3278eb2386a4c27d281e651d51c37ca83f61089e7a6289a591c5c06e41480d64758eb24119f52378920a51c945a40ba91ea2491c2)))) (q (q (q (ReplayFast.packedGroup 6 0xd8827203b81b64078cc26fa4cef8bf9bad339d47e00296ad279da1a6a999c66918bc61488cc2441973a86148cb7a49709146c50a85d96dd0bbda4a67c9f55013d89eb29402f00b804e3aca11a5d242c77d59e7a7d49f2a7019eb60b0cbae7bd404f00b8cee013851a23289e6155965648a922201b8eb23868ce6380964e38c82126529372089912272c99de73c9cf60bba4820b182c202a920e014a551279cb52155da0e1559f55232c51a013802e27988c9406dd4670199567d149e7378902e279889e00899a5279ceb23868de213c813205aa7d60089bf23508c2227948cb0138cee00b9ec62329a2e79e81b27489bda9a0ab961f248cb406802e33b804e2329ec659780aa06c87d61f296da4fd904e71156db41391a14fdcd5e129904e5eb97b662793f5597c8ca7b19aae6aa8bae35787d61f29a7e3959ade671904f9a0ab95406c02e33b851a7b1804e2328d5e40681b2413521785d90d1413cde235787ca6e9876e8969c426f29c1e301904739599fd406daae13884f204c806e00287d61f2965e05a48cb7d49f2a3959665146c04e33b802e375a20a2328cee2d4404f33b802e0139ea679e8d9a146901a2d4451b00b804e68b9e7a1468db60729e9d146c04e7aa802e7a99e7a3669a2e33b806e002851a32f81b206f9bda6cea68e7a684a62f0a5c279c451b7a9822a774404f33b802e146804e406c8ca3038ce770e8eb23838e1640b8ce23939bf1232c6ce01b85073ac8e0238696562c1a6f10bbceb23868e020bb964d013c02e33b851a0139c221388ce21418db670e87d61f29ba61db835645f9f6d141c06e0029216411404f013851a33b802e141802e3768c923578eb2a47a14a26588ea1e94507339806e3ac8e1aa6b82220849cbd013c02e33b901a37684f240d84e29a1804e14188ca6ab501b6969dfa138904e13c4ce78748eb1146ccee00b851a2d486ce303a6c11b3d6da6179f55146c51a33986ce36d901a06746cf1b3851a3578cee00b8dda4069ec61f287d65c18326ae5a4de23aa37a1e9501b6e78ce51b3c51a3398d5e33b802e01b800a69f86ce36d819e357806e002808a12984f769184f615a8fc63f4a68a60d46cf6ac850e302988213a86ce18386161849a9e69c86e240658831299851146c02e6968ce633b851a36d9f4e6208db67d39a5a022a68a462451b7d6851a6d39f565b096410c1ccbe14e8305413c05a7d58132357816a023926a08a9f4a3e49f5a4138db64449f4d339c02e33b8ce681e9aae13c84e204c81ca05aa02636d850581ec02e33b8ce67b1a07a1f2565f0139a1a2f1a06e3e18fca15a850a59799c581ec02e33b9ec613884f29a1804e02388ca1418db63389dbe1dba4de5a8450713c808e14148cb3579a1a6a88bc681b8f963c08d0633d88ca32f9aa636d9ab1339c4e213c9f2a77e8ce69a15ae73978e626b955d75759df96b9e35e02e59cf67383ee0fa9aa9617cd667d6579379e985e68b4cef5e48cee6b99a2e00b9e7a7a2841a1aa9ea16b9c02e33b985e79e4cef5e4802e33b983168ee9ae3ac59836969f4e620c1c26d3583360c83ea620583369683f27ca579300b979279e9dd20ff9e895e4c02e575979277e55d70f683d67ca48375bd883677e4e4fa01922d33bc07e227e8923ac459f0fc9fdd14ac7c2782402f16798323ac8bf6aaf889e8a49832267859e3aca14a1248bf60dd8b6600b8e4eabd962a383ab2284287c20e68e5ea9280223a288b60038cee0989236752852a66095d5393e07a227a29260c899e1678eb28528492a6b8bf600b9a3a3838e1a8428222a928e8a22d8cee48d9ae614a94865b582123935ae71f09d22aec9d7168edae668e87c284394d248d8529843d48605896d568ee20e68ea23181ec59e3ac98322fdaabe3ac98328a4802e81eaaf6386a24a088607b6b99d6b61d81625445ae76ce9b5a0fc99ad167e07a227a292269802e75a8896224a20a537859e6b9aaf575ae07a60c889e8a489a63ac802e8359e32abd8e0e385ab1e75aa20a39d8e321675d6b13b837e31b8e5ea0184860989d4a75a607b60c889e8a48eb22698e028438896537a079843ce0278ca07babd963e5158e1a05882ee08851c37a98d967a74f7b67e8ee76c781c2764489f8a4983200b8eb28ab91c22fd84923de8d52852947261da0aa68ea10e3b98e62248aabe2274f7b82994d25b3947e85c8f79470c02e3aca292470859e3078c0e82a94de8af963e3868e7651c8a9293d51c300ba2ae8a4a0a68af98323ac8e1a088a0a68a4802e8928eb23858e1a383a0ca82984ee0df8e022d994de85391c281e986629392a29b38c6e00397998afeaf65379e3232c888a8aed47261d62af83598318a6dd0a74883da75c629315d983188ce232625628b521800a5ad62837648d9676660b382a947282c94e560cd83215f60b300297e981ee0a681e94e560ce0b2124983288e607b51ca07a9c1a55d60cd83236e94dd60cc02e8a0a292002a28a3748c92470a14e60c89765f96293) (ReplayFast.packedGroup 6 0x3958362243994a386a09293d89a682c406b1a8800200b9d220d884be7a29dd2117829a1799cb1000c02e15b800240086a200b806a82aa20a59d8492126a0aa0f4852203ea02e6e29e5a3019e969cd8f9642e9fde395902e31540fb1268d8a03e452388292425bf9bf22ff852280b9b8a7119e5a7a580ae98ea735148cd8a7109b8679580ae98eab8d01ac00240086a200b83d230c806a124852280b9b8a79699be3b38d46544452300090021488492339806a1a8802e0f48c52341871e04e836204080fe3b9ab12268a0b53b9eb0a72a4d0700b86a200084921174c531248ce60f49b867959d962f1ab8e04e8f967768f0259da0227f48d05148c06a40080021a8802e339849203e83d2148871e0d88c52544890e002a6d6351c1625fa4c5365289a338c90fd243d51200298151c7ddfe3959d71148db72395928103ed9866629c426e19b5e7ed9d96069a0220d8835e6aa810209482a2268890e2918c1e43f406b12680031a8806a1c7802e15b900201a802e00084ee1108ce622a922a03e813a48d82c21479b420709ee90b0dffe0709b7903ed2363b9406b00b856e00b800213b84421a880fa23284ee1108d8a01a9c420699b8503ec02e00084ee11088ca400802e00084ee11086a20f4806a3399aca7fd8c062eb8e5631390e643b80fa82e9be903ec1a61489b41000c02e15b800240086a203e871e3c49ef1075c51e04ea00503ec02e1a8900200082c204a816e05485463628ce630c8c5224ea68e0758f324329f0e22a8916268819603e8a9229e92e9314cd8a33984be0f4a72a314965e04e970677a9eea351a6424834fa731390e643b8d05314d22a33942c30b0871f82a923688242c33398f8e1c7400340086a200b8002711856e12f83d27bca02e3019a3e3e990ba1489e96339a0aa26988463158e465bf400300b856e12f800101adaaa36282c1000d0021a8802e0f4800201a8d8a3018bae3399f92351805a3e48f963c58f0242e901e314902e5ce406b7bb9c425ab9e55000c15215183d24488d8a3018bae4708ce67e49ff63958c4e43890e61bc8f8681b800201aa39e1978666531980a4f48102a87a2c1470da46af199c5448daaa6b29e5601d9fda17985ea16d96fe73ca0367ea81f2386822d400c57200b4fd70699aad3e3c13a7654cef33b9a9d289d6da80049e714f9db9232dc461e7daae0699b890b0daaa69199c60b09a7d1a8c6a200b844e279879e15c88ca1268a26482a241289c8ca279802e1a8879e15c849a7a98a265a348cb00b86a2279879e1119dd21139a2e7a983d213b9e7233088ca48d91c2206a68e69748cb00b86a27a985722328a273599ea9279c56e00b479f00b86a21139a2e1119dd20169ea60f48fd615c8f923c59a2e6f680a6289922274846a300b844627984ee15c917a00b86a21139aae7f789e66e2856e3e39d9a04e9ffa80194861e781625a74f8f0699c45279c02e11386a26ab80aa1119e5a0169fde0f4857215b849a7bc89e67118f8e400a02640d923649aa03a3e08c0a149a9d9400dd9a04ea0061e7851e25f96a93e3c6a200b84461139aae796805a15c856e1269ef22799c463c4cce61478d97801813a76649e779683d244185227908f825bf8e1a49a8c9e93046a300b844e111857215b89e63598d9613b93f602a8f12448920a797920a7f8856e0f48d463e39002767813a0d8a00a09cab121e7861639186a1482cc0e3535123111857213b917a8294f135b6923a0d88f126f281a66cc4f1309c802e0f4805a3518f923c59121365c9e63598d9600b856e15c844e11183d21268f1248280aa59492367979fe23519d9e3e0813a1bc94d2592a009594c0aa36584460f49eea7f59e523518f821bca28204e96527ff520b6a992366ac4f13365802e0f4920a02a973a40d98366179e4e6f29dea01791063c49221617c0aa0168d463e48f1648858370f49d2e6eb96ae742573b7ba9c3e79496af4418f82351520b68699c66919aa644190363e083666a849e700b856e15c844e11189e6482968f0f48446113856e5a396ae95dab113e2c3d27679b1e7428cbe3e2ab8d5abc56e1138ee60d8835e0c7ab123278d023ac86ca8ae568f68699ae2f1ab8e3e58f025a39aa633d8cbe59d9ab15a3d9aeae38f963c08bc689a8d05482c4ee339802e0f496ae45e920948edb1e0699bad482d23a48281a65a356db5b69b820699c3d5b6c1c206d9ae95abcce6671853e4fdd17a6ac49e700b856e15c849a23289e64fd923605b849a15c856e339844615183d25ab813a0d796da5c19dea7b88bc6351879e1858f96602936a3c08b5a25b9ee95c1c51e3309e4a206a68ea1556dba52851e0cc56af0f4965f7429d2e330881a9a39be14fdcce6113922b7b68cef04e99f9279c02e15c856e1268ce611384460f49f922799e1202a805a3518f923c58cee488c36209c912303b902f21189a5279cbc615b8ce611384460f489e60168d463e48f963c58f024079c3e1489ee9407c0aa15b8ce60f48cee)) (q (ReplayFast.packedGroup 6 0x7181aa7a79bda06f9a2e7489bf66558f4e7aa41cf2eb83b105dc0060559b3a00084f20679ea679e8d9a01b800a00b8c9632781765fa41570019ea60009e7a366806e002802e0f483060558456129a72a073419f001800279e819e0ce84ea6ce83ae0bbcf1a0bb43b33f38fca43a90ee3168c4e21181762d643af001802e000833a1189e7a6ce84f211281be68b433b06780067a9800279e8d9a01b800a00b83d20c1833a0dac4a601781cd0cec9a20c1c33a05541cf79e9e726f6804e96f86dd067c0020019e7a00b819e07384ea13c9b3aac4844a3788dd66fd82ef06a9bd9073eb12054819e03480067a9800279e8d9a01b800a00b83d20b19ea23788bae24e89a21299e8a79c8e56330980e748836204097de6bc90d63cd81ce13f8bc90b1c00200b819e1129749067c00668b800279e815606f9b3905dc8da84b9e99055c02e0019a2e0008452022a68a00180025b840539c28eb9001c00200184ea05582c6000802e01487ca1f5800613c84ea70e83d205d807e1128f1a6d98e6a0678bf640682ee5d981aa707861270486e29a742ef1f59b663c687ca01b8de23758ce23bc82ee0d5878e92e86e2886924214281627079c12184924d0bbc3421db98e20424053000800613a8052055cd5e1b3917a1554053000800613a82c60148f1a05d40530558052000800600b83d20bb419f0f49f567ca9f52701819e3958bae02b89e67d642ef01b82ee40681aa0589c427078e5661c42ef7ca9f526d38e56596419f13a83d27d59f2a7d49c063018e562eb80ae31390e21bca39e18386127c5aa961b8803686d41770148d05055c00200184ea0148dd6378802e0559bf611841570148002378800613c806e00b83d2118a732055901a05881aa7109c467078c063958bae3e941570f49f567ca9f526d39f4a3018e562eb88da3e94053000800613c82c600b844a1f587ca01484f2047ab9623a80a206795fe98a87a5028dd6a6d34053000800613a817604f82c613c802e1f587ca0c9818e028ab9623a928a326844a01ba12e014819e36d87a5014cc9a13ca12e112836a0f49f566969b4e7d296c201487da0708bc27d38db67d68c0a32f815633e90f21bc8ee22db83b2379858e18385a67c5417700b800200184f2112811f4688175017c12a5a04007017800201b800a00b83d23148556001800200b805e3148455017c00200b84620c182c6000806e002802e0f4852202287d61f284a60bb903605a89a6047812a211804e0a1835609c83ae0178d9a6ab81b2711405f0179a590ebc4f602a805e15a8fce3f18fa23f483ae2d881b211d9be9017c0aa7ad9f4a701805e441a61d0bbc0020bb85220228306129816a04a804e5d4a1727d34307000802e0c1806e002833a11583d235780050cec002314802d0c1cd5e000806e002802e0f4830611684a60228ee50c1c02e326ac620b1800270e83d22d9a786114808a129816a34c87d61f2812a04d9f3a0139f860a19eb20d5a4a60c18db66c943075d48f110b1c00201b802e0b1830613cab120ce844a1558eb230c800a264d7ea3868b22600433b0b18306ac4800213a9c3a00b833a1b385563388c0e3228af10cec2c60c1ab12000802e118806e00297ea13c84ea70e8c72327a12e51c989226488ea01b800a4a58eb23869bf2860980232e833a7d295de807453f0588f650c1c00270e802e0c1853e35186ce155844a31c8c8a1388ce2a018b9e6fc4d4700b800201b853e00283d23148456001c4a69ca8005314c44a5d14af3a018b9e860453f0c182c6000802e14f855695d82ed14fc3060b1800201b800a00b83d25fa845202284a605a84f604a8d46327a43226996a2a164307ac482c700082c600b83062bc84f20f48c529128bf637584ea3789bf63388d5e01b800a70ea732407901a14fa21a058928d14fe1ca92e853d407c06e0029f566d39f4a236928e8869d4692e8361314cdd613a8de26fd8d5e314501b6e19b8a6baa6d62eb9add314c4f201b800a9cc8c5264f901a06a81627109c1e39597ed406db866baa6d679b4c537d59f2a7d49b4e6349f492bcc0020c18c5114fc36213a8dd63388de201b800a70e89962bca2650c1c0020b1802e32684f2112901e36d8d5e0f4a12e26588ea1e99f566969f5a02a8cbe4b6830614f9019407c4f2400c19e6604f137d59a5a7019eb67d39f4a4419042444471f7d59dfa6969f4e7d2884e44242c7357800201b800a00b83d21c789a21298f12001a682ac9400701382c615a8fce3f18fa23f490024419c46710a7c230180060eb50037bb96de6fa4f130228d5e01b800a3b9e68a351c08a13d804e35192165eb4d477d5946e3019f51341c002314c46200b49a3000845600b471f1c7808a9a2802e00084a63258c8231a804e022815201b800a70e8d328ce8eba2c796b23d996a513dc4f6696471f000974a14846a34629f4d148c02e000845103ed71a751400300b856e000406b3408a42652400301a86a200098964009ea200b8eb27a29d22) (ReplayFast.packedGroup 6 0xa1f419f59e962e6969a1a5bc9ab1003c19e129813200080ee3758dda58b815224e8c1a01b800a0dea57e0bb8c96326894e3ac8b669e186ae05a8ac22b18afa2c78996021833256aa90e24483360d893028d28a1e2928df200397860b282fa69d90c22cf98110cdc26a0cd82a61908a9d0ccc936929836203e42ef03b8dd60b1c02e000419f03b8dd61388177022800210cac2a9e540ef00080ee067aa6e05d856e000817610ea20a03b849212682c63e29d990b1c19e000817610e8eb20d8ab12386836a08adf42935419f15c817700080ee05daa6e06740cf306a796033a225067c176067998e66480020eb8c1a9e5a7d203380ca13e4177067800203b8176126905a7ae88c905dc576067a03a357800203b8492796998e664849a05da02e3748c020bb9aae08a80b69e88b9a30b8c2a0b1826a0cca34600588921238116758a1bd0b1c35e766419f00080ee067aa6e06782c60ebe20a03b857e0eb849a1249d6a6e19b321039b590b1c00203ba7d29e5802603280ce4df9ad2306819e15f84f60b144fb95f8ca513dc00203ba7d29e580ca6b4849a5b684b238da2222b4892d12ccc1a9b042c76ac98ca67198ce35984b23299a9e2dd876a123419f00080ee12485760679fea3099ec60f180326fc419f06780d203b849a15d817600084920de923e7b1a3ee584419f03b849a15d8176000837a08a819e56a8baa6f98b722e08b862e2aafa86f83628c98eb21d88e25067c0ee1268176357800212482c69e8819d0b1c57603b849a05d822a37480021248b8230b8c2a0ee82c60cc801601e848e89f835e77143330438106224825a13e8eba9e18ac2a5d42c703b849a05d8d5e124819f66b9a1a6ac82c60678f950b1c0ee1268176124923eae3422b00080ee124a7aa9e783be6339ab263299c6032a8da0b185426a79fb20d88a9a48f9ec505dc0026b4937e3738a2503bc00203b84ee10a84f60cc800203b84ee08a8176882a02e1489aae10a857e13f83ad148d98e664842a9e7a7a20c1c07e02d86daacb810d08ac00203b84ee10a84f615d833200080ee13b822a80b998e664842a37483066aba23a13fc4227f7430702d86da01f8306043422b10a82290ccc0020cc80ee13b842a13dcc260f1801222741130448e750ccc00203b84ee10a817688284f60cc857e0eb80d200080ee13b842a15f8522108a20a13f9fe27b3852e14a9fcd13fc4fe6d64523882a03203b9b8600084ee10a857e13f852a7c644ff9bd947d0ccc00203b84ee10a817613d857613f816e034a23a54085221089fe27b3852e78283320d7452380c8f8e7c644ff88e95027c2842219b44f700080ee13b842a13f84f615f98862dcaabd13dc4fe05da20a03b9aaa66b9a4604884f66918eee43c8fd20cea7c113ddab264098fa3f0947e3c084f513fc00203b84ee10a84fe01f98862dc839913fc57613f833a54044ff63e950113dc16249f417700080ee13b842a055e796004aadd03bc15600084be79681760f4843a10d857215ba02e7f79aae45c8e560168f923e58f1642e84f613f924a711902e02980ee09c836276644ff80ba0aa809885631644f780ba03a8829bdd05dc0020ec815613d84be796817680ba20a15f81ce0eb417712f817600044f700084f64168dbe7ae9aae80981b671144f715d8d5e12f9e5a6639992000a03a08aa02e3748c020bb9aae3eba1d60c1e7a29e7825a22499b108acdce414a025073c40e7f74157000815630981ce15b8229055c4be00081ce15b81563eba1d69e8a79e2a5825a30b8c2a13e8eba2af8305055c1ce0558576882923e0ebc56e5158506abd41cf0558002073905a13d857e14883d210a80c2492a0aa30c84fe0eb965d148c4f600081ce41681561488eb2ac48e1a59a45230008c26148458f49483cd148cd4a354ab12337a1f224a44ff6919a1a6aa9aa669f8cc22f18e5625b897633ea40e31644f715c81ce00083b3309822b49483c5073c156000a20a073857e10a843608a970a0ce83b27659d9e7429d7230090450ecc0c20ebc362ac4836b8c9915a0f3433b691833a6ac422b05581ce000857e3ac843610aa20a30c970a63e822a24e8e02ac48e1a86c9f0e4308c5e2719c366ea422b08a9c4a06da02908ac22a25b9c3e14c9ee9073c5720558dd200081ce0308baa53e92469eaa8e630b8c2a12f8b3209a923e7b196ee584433b14b8ced073c156374854600084be0738fae875a7a29e780767be825a224a7863ae83072b099b1073e20a0009252073422b32f830614c9c4208a9bc90c1ddea7bb822b1048819073c1ce0f18bfe0b1822a80c9e5e0bbd9fe1048e467b1422b0bb9c426f2841208a42ef14c9dea7bb99fe395a9490b1d23e57a41cf6409ab23f0819f3c0947505de79600480269ba4157000843a00bd2529e540073c0a0b9000c02e000806e00280067a99e7a05582c6118817613a82ee6ce41771159e7a36683d20da41570678e460019ea60009e7a366802e0f4815613a84f26ce81767a881ce))) (q (q (ReplayFast.packedGroup 6 0x56805200084da035a14a130ab22400447f01395e9035c0d600080520cd815a34380021368bee0dd847e40095feac7a10a1ab8e6ea2c80226b346af38b8e4e886411301f81110d3c15a00080522fb83760d38d1a39a8e0e343988e2e285ad148d9ce1489e790d3c15a03580520cd834e1128c9e155c556000434f01486aa0d3463f7d288ce7d3455713689a6400434f035847e88a43170028ed254242776e38d7e6e0415b000805203583161558336ac484da1e4863e0f4827614a9876056a73275a834d056c6a2071815a7baa0227f5a0ce80a93b660946a36e19b829b5896e629463f00080520358316136a191163df5a35c9f51155c3161aa805114acd82369a031148d9ce148431714a83d20cd80d6014854240085561638d820c5458f33f9b8d0c5eb121e4899e23a831606f9851155c0d60cd827709da7b5150c4da000452b0cd80d611faaf22d495e61568275148d88a68b447f60c97910d3db8e7b09b7e6e19b5a2ed8f210c5db8e6ce9b4266b8cc657740d7014808b1308001014c08a13780520f480020cd834e11484561f283160a1a90a76d95fa035847e85c4407101847f35f8dae7d644077d38d8280a434f014808a137847e101431701394d209d83160d3a90a1144507325845511fc12a48143b370aa4a2623408b0ec8089035c0d62219e9e7949eea80a9c3e8049fd63028cc69d380ae04987da01c8bd23e7a13a42c8eea16d847e37981e27e986a686a43b315b805102fcda235fa031014c3b21378052000833657a804e534827604a80be14885064f7855a48b92263438d1e759a21a833899e55489a5148d5ea1568b51141d952143999513ecbe6ad543b3014a0e60ec40530ec84fa13780ee05d833600087d61f280520dc834e360a90a01395fa85c81e513ed4de0ec833613e9e3239187928a687c2534805257ca14e35f98aa3b5914642d877a23a89569d7a14d13ec3367a4a7b513de62250343b388a808a137833603b83b202c8407013a2890ecc17603b95ee07983722508dae25b98750dcd5d679e4337346800109dde7a7ad85267d641e77d389f27a741771019e7a9b89f5103bc8365bd9e79022c08a22aa289028dace8fa408b035a28901be3ba5ad40537aa9e5e0f69fe100bc896045400f4c19d45000c0ee00b84f213a800e01b8002a9b86ce01480a203b806e003800200b84eaa9b86ce022850613c889e004807e9e5812d022c0ee01b800e000802e13aaa6e1b3805213c808a028c42e04787d65d387c9022c00e03b800200b84eaa9b86ce2d58b5215380a100bc0020798c2600b800e03b806ea9b84e2022843215580521f5a75a4ad9dce3528cde336967e6d98175079c1e603b86ce003800209d84a61f587ca04d82c62d58eb2386a24e08842c75ec9fa10a8cc1a30a915aa0393f109dc0ee138813200b8276989846509dc0ee003802e13881e600087ca1f58136217827604c83d20de843e1ab816a2b1808e24b97521c742773ac81322e08b869898c8d079c0ee1b3800e01b8053002980a014ab1100bc0020ec837200b419f2d58b521539fa104dc0c20c9a8e504bd8427d49f2a1089a5900bc02e0b180ee1b3800e01b80021f580fa1419b669e780c903ecb562d4854e5d69df9032d78e77e9a5a1049f51014c9923ac402f00380ee1b3806e002929658684e204c80020de802e48f9d1618780b601da3720a5804a0a889baa44a326ac4402f03b86ce003806e002961a0008c1a09d9dfa0799f29003c00200380ee01480fa1f2802e10b80ca1f5904e047402f014808a05a813600f803603e839204b800e03b80021f5819e8b283561f2863e1da80ca6d9802e413842e3098d5e01b837a3aca7868ce8e027e1822240282ae29283365ed912644d43377d59f527ca8e56508419f014808a000802e05dcc26b0a83cd03ec00200b8c2600380ee03e99ba13a40fb00083b200b40cb014800200b8c2600380ee10c99ba03b84ea05d8053000802e00380ee13c9ba630987ca1da858d00bc00203b8dd6376802e0bb800e2f8843230687d69e5a7d2032a2ca0d5805232b999aa6b8d01014da3a74d402f03b84e2003800200b87d61f2974e3758c8232683d213c8dda40d8c1a357819d00bc0ee375800200b84f1003c0ee03e8de2000800e014960a0cd84f610b84a604744f70cd80fa03b974a119405300080ee03e8de200384ea4928336138808a10b8c2601b800a0de8eb234c8bf605aa33a01492523ae83ce2c79eb213da18294dab7513dc4e26bba63260e92ba72d8d5a5eb97b661f898659843af88699490cdc0020039eba03b8c260cda7a2047433700083b200340fb0038db60cd8c9632080ee00084321389ba6338843e309837a815894e1ab8ba62b1a73e0f38e3a03b80020d795aa03e433700380ee0009eba0cd915e04743370038db60008c260de8336815a7969cf80322b186ad0cdc0ee6e784e10ccc08a05a42fb5d486a2696400f03b8dd6003800203b84f210c889e004a7950bbc432225807e) (ReplayFast.packedGroup 6 0x47c04e00c80b6000811e9e88b9a9e58b8a0c6411f0008d1a013803202d843e0da842e04782a24fca5360f3411f00c804e00080ca21784fa10b837a137815a33589a6886a80d032c0b610f836a39a842e0de8cca30997366b3a536008810900cc002346803201380020be84b204784ce00080320be804e12c80caabd411f04786aeabd42fb00082fa13380020be804e0eb800212d80320b1a7b50bec0321b3ab11079ca960d540330008d1a013800200c81e615f91e28a2838a04784b60b141e7000837213381e60be437328981e71a8804e0de85560004033000871e1338002013837200c81e50dcc71e00084da0dc856e119437300084fa12d804e0de8c1a10e8c9e1f287d6269834e1d5863e33283711d5c2867b582c51c7ca26000804e1b380320de85573478d0eac8ab1e1f7a08500ccbd69e5803234385551b3c56e04746af130923d0c6c37a13e831a886a215032c11e13680c91a8c04e10f843a32789a60be463f217804e0008bd6306837a343837116bd23eabd458f01b981914ac52a79745570de8c1a32a8a920ca452b6f2853277a405339d8a92014452304baaf511fc00201383af30983ad0f5cf1eac443af3328d490e6c00a718438b0de8cca30992b67738ba50c6dace39a40ef3688e562434053014806f0029511014db624dd404f01b804e03b833600080523329ed63528c1e0c684621158e76652807e2a4a42d0c6c002014806e03b804e0cd8cca3528c1ea03831a26981590c6c0520009ed601b831a03b43732e9a21a383a2f20d540a34c29312028432b6b39f1d0c6c4da115406f03b856e01b411304e8f7901bc33600080520c684c23328d4a3078d52247abde7b5849e01380ee39a8e761178e9a3a88a9244a8a12a40832a0dc806e4aa81110dccce630c92a2044431b03b856e01483360008cca3528c1e2e391e24ad9ed601380ee13384c20008f6239d994a2a4845e269966e0d89d927639b1e76592aa9ab417716b80a1017c5ae928404f00080ee0cdab1205d804e0149ed6017abde0c6828361d9d6a1a8404f05d833600082829ed84aa013428314a817611580ed05dc336ac4856e03b41137a79eea1479ffd03bc3360008052332838a03b81767b5828202c811238c8d490a0c00201483360e2828203b837205d9ed62fb83763328522a2ca14a008a71e8868222652abde000831a0e6965658f9372729963105dc37203b82820e28e460cd80520009ed605d83ae1379f82354abdeaa289220c683d62a4a0890f5d63e5939632a5a87ee16343af9caa62a000831a59592260e68ffe58c901625da0226a98852804439b3328a92548abe230883d50dcc282014800288a83720e69ed6000437388a9ed605d431b0c68dae3689f510c6df4e369a02103bc28200080ee136a18a04740ef14a80ee0a0838a0cd80020148cca05d81e60dc893a347899eac789a62cc8906220a71e0c6a0ae13783ae0f58c1e3558e666528e8e3808ea2088855657a855a658a81275143d71ab8e663838e4e6b3431b14a828205d831a00043730a08002056831b12d847d079c00204782faac8a1529fd40ef0a0800288a863e0a0805200080ee136811e56d815903bc0020cda22a0a080ee57e81e60f58dae0dc428301483360008cca0a08d4a3078d52247883aaf7852a0e2857e130994a83586ce628962a39a8e763a68ea2284831a99b9a4d1b3c116a2a8a9202088990a0c00214a828213094de127a23d0a0c52a000828288a452b0009ed6014438b00080520e28336abd852a18fc1760e6cbee0e6452babd838a0a0c4c2537415b0a0852a056439b05d852201f8399163db7e7a69e4e66fa0150d3c7e21f98fb90a0c58e6ba415b70181ae7d34053000805212a82820568456056828205d815a0a080d60cdaaf600080520df8cd648b834d163db4e06e9b810d3c4fa0d343af00f83aeacf43b324281490d3d88e39a415b000805212a815a76d80020cd80520a0834e3c684b61e495fa10183b261d863e14ac1c606a9c3d0ecdb4e6e39b3a0ec8aee6ba434f056834e0009db6014849e57e84060f581e67949f4e80a9e9e80483661438f861d59fd50f5d87625b8c310d3c34e05680520008cd60df8bd6370a0ca8868c960008cd60df9f9d0ecdb4e6ce83d66cc434f0008d1aac4415b0a084520ec83360a080ee0d3800201484b614a8159155d656a95937114ac00212d8bd6335837e04789a6267ab1e31b88722cc89b21ab8a463be87c9111cb9e16b43b30a080ee114a2290d3c3360a080ee114aaf50a0c0021278051056c15a0a09f4e6129aa50a0c1c20719a59056db4e61299ad035c52a1634053014800203584c201f834e0568bee0dd8d1a0eca8b234387ca39aa1f23808e9a3a88e0e623a13e2e287e606296be0caa8069c892f694d81020a097650ecc0521aa80d70cd834e05680020148bee0dd80d611184da39aa1f2118a8023838012005802202683b29078cd226989260658a25111c0d60568c9e01484460cd8555035c336)) (ReplayFast.packedGroup 5 0x3c00e6d181b66b8400f06981c26fb4003000804e003805210d8032346857d00cc00e15d804e00c800e014843603ea7a230ba79e41680021279ad29ed84ce02280a21dc805e02f8281017c05e7ff40a3066a98e0508925022c04e00c800e014843603e8002abd80c29e780a29e884c26b4899e269889202291f9028c26a096a4de041408b66199421039979014c0023468052003857e014ab12013808a0ed800e00c80026b4837a39a84fa3838ea23438175022c04e003805200c80026b480c20bf83ce30aab1239dab122a4a28a12784ceac781120ce82c201780be057aa91017e02a14b9ee9014c00e15d805200c800e0139ad201785ae013800e00c805e2ea8c2a7aea7aa01480021279ad28c98e7648f8a9257a84ce269833a58995b274e816209d405f15b800d014c08a003c002346804e003803200080520178baa2e28b9a030a7960c6ab11017e18a0174053013800e00c80c29e58052003812e88a40530cd804e00c800e03080022eaa7aa9e58c2a1488e6a8b28e763a68ea244a818d003c04e00c80020038052346842e017ab11014c002346800eac480a20138032030a8e6014a2caa4340a3003ab1200c804e00080521379062030a5ae96440531508336003ab12000804e00c84322fb80c20de87d61f2ab969b783262cca4de06386d6050900201488169c289ae7f19f861fe8ba63a396e9014d00226981e6228400f0008d1a0138032003842e030843e0da8e6a0de800203280d64c480529d8807604aa90a4b793f28f1811e2a499b1014c04e003843e00080ca035803210b805e4c48e6a38684fa030836a0de84de335a21a014405f1f28f1a1f58136137400f00c800ea43a53638d804e0ed8466000815a13e80c20de819e7b5a28a01784de566a64a26984068328f628cea7f60289bbe61688065f640a313ea6de0288ea28bc8361028cb3203180a23348925067c032003a90e94d804e0ed8466000815a13e837a7b5805e1378136269a38e6ef8406aa497da37793d1003c04e00c80c210c836a000815a1368362003415b03087ca1f5974e04d832613784320da8355017ccd6418805e1119151047d312383a0a103ee7a230a80b69e5836a88440330008d1a013803203e8436416885e02da7962e68002130849e0c6aaf69ed852a7c2840e19b40fb013803202d8002047815a9e8a7963098d1a035819e12a80f9056c002346811eac480321f587ca11f811e000a7b60b184b6056892e2698cea0409da9))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,58816572),(1,27983888042027),(2,33309),(3,7330050801161225),(11,16039733702793),(16,55658133),(26,17142328404104),(27,62971969),(46,2301059004598753235588),(51,2217814681018649366695),(54,8530453104000187),(58,3609823966124906628),(59,8742242749817401),(62,33464340105),(78,25682068111),(85,31316856485),(100,4061839243801),(115,4258020146002547237),(117,571502427199091942061004327),(119,8811378330675853),(136,55673428),(138,17139648246407),(140,37591724564),(142,1569904773301517074340364),(144,30240748174),(149,14864921989255),(155,1163753714160272794529929),(159,16591647244446),(170,1021823922921594770240150),(172,8316454739974788),(173,55622173),(186,2021452477851520525),(187,16039733447305),(189,6767927902108728),(193,2134605538298953550473),(197,58778177),(202,4493834208067814562),(203,8460291861996197),(204,43326090),(211,54625934),(225,4186670233060135433),(230,65126465),(236,28104808079),(245,16522795122836),(317,17074682380824),(318,65395429),(319,4258020146002547209),(321,8777493710720164),(326,2021311396764995087),(335,8326485407773),(340,25813869084),(343,8319002332979364),(355,63012976),(359,4258020139957767689),(370,25279680672),(373,32798492308),(379,8596278273656853),(384,14662395310739),(402,32798500004),(403,8777498683340450),(423,4261369790873113),(430,2995972840897044),(432,1783503710465117927961),(437,51199119),(438,11567329783945),(441,32798492820),(442,3908425618297865),(446,12116140038280),(453,7931630645760165),(465,13219151773212),(470,38607492),(473,12885122160547343),(487,4258022349199144975),(488,30653352009),(500,17137101783199),(511,6489413298764664871),(512,11792203292875788),(520,8777914769573026),(528,1163827537165161588667027),(534,63285947),(536,4042732756121760404),(537,3027304756852055626248),(555,33484517525),(573,2996110820121608),(576,2272956331818947024534),(582,8598067424084030),(587,8460634656445582),(588,10458401880600),(591,22962928652814),(599,33483500194),(626,33476144793),(635,32805062804),(639,55617600),(640,7444245410626155543),(645,5282166642213679656),(651,28369841842),(663,2291114748952090),(681,19250184202248),(685,17143550546628),(691,64059547),(704,3418941756825119),(712,13041441309),(713,7444245411029359130),(722,15899748553366),(734,6803734513930400),(759,17139787198105),(792,4494221992884798626),(808,2038447079054653977),(819,16518488317992),(825,32262643758),(836,2994939759440921),(841,32266313244),(842,22962928652847),(851,8460704181212815),(869,4258024892759309372),(893,17136162006681),(895,33619830450),(898,4494292637438005913),(903,17144230562517),(914,17139789295254),(932,17137101782681),(956,2300969356056838099618),(957,2051487105161052909223),(959,30115151918),(963,4241209726851438234),(970,4349578144656226466),(984,8776605330143394),(986,3417908545601053),(1013,4258022070550535693),(1014,548644595755258078064148),(1027,14595416730249),(1032,8495473412360332),(1037,31327619725),(1038,28476211228),(1041,3947878924175881),(1046,32124522121),(1051,4512127327398620330),(1054,3418179659903502),(1055,6626771762966575),(1093,4258729885460361228),(1094,23376048437785),(1095,3842391041673741),(1097,8738527338576411),(1104,5280754790071274500),(1112,2995972840897049),(1113,15490523148429),(1115,3981132840058397),(1116,39219120649),(1124,4259153482138866821),(1133,300133677547977454550548817028),(1146,28391767293469),(1147,15490523148425),(1148,7775924280861),(1149,7432326888989),(1150,8142461599575702),(1158,2180163177245250476092),(1164,13219151821887),(1165,16454074589839),(1170,16452050296461),(1172,72327),(1174,33480356023),(1175,8390129538359856),(1176,17144351915678),(1179,17075377132244),(1185,27967701662),(1188,65110092),(1192,32264733265),(1193,3981133779582493),(1194,30117257809),(1195,23380213668425),(1196,3418735597346335),(1197,63037157),(1199,8601228505281061),(1200,2021525327351925257),(1202,2273315773711436558997),(1203,17065018688057),(1204,2995182450250107400),(1208,1136951516312129039),(1209,14818128023269908),(1211,31724762787),(1212,13216704901641),(1214,28509047433),(1215,7050091122668041),(1219,54017551),(1221,55388813),(1234,64075963),(1235,8459665037877800),(1239,3609646666627428361),(1242,3595685158734345),(1247,31319215753),(1251,51714698),(1255,5439181568532),(1259,22588461577),(1269,8738941006017065),(1273,28501158541),(1275,4258024964297357369),(1278,17070924277789),(1279,26865863196),(1306,33484820705),(1327,23380213668377),(1353,7895065817002505),(1359,14182023462927),(1369,24981569052),(1372,8494920837452452),(1374,25818594844),(1380,19252879048217),(1383,5299931857844981254),(1388,7048439701452809),(1389,16455282543241),(1390,2430681990580751),(1398,3699106494827023),(1400,529884618552541964947495),(1403,8212343652946566),(1406,16317847544457),(1418,50684576),(1419,16039733435017),(1425,13766481482372),(1435,31865277065),(1436,65383099),(1437,32132915855),(1442,20218437193225),(1445,4258729331405120009),(1454,33344825428),(1489,8316454739974793),(1491,13148415148687),(1493,16507719668252),(1509,1059527678370655212682781),(1513,3241022191842329),(1514,2051487102545273628297),(1544,55397013),(1545,20493315102218),(1546,5480289836334342702),(1551,16041889860261),(1555,13706939178176551),(1574,2263985793164998955173),(1589,16449637535366),(1591,3838263435479565),(1596,10351223251427879),(1605,13041425437),(1607,33214551246),(1612,1163698193149439382459524),(1613,31328412357),(1627,6626902088117785),(1638,33484271257),(1639,55407795),(1673,31316855445),(1677,1659439785963174420),(1721,1178133185563808069390980),(1723,33344815150),(1724,47270105629),(1728,3981133376929309),(1730,13766482530950),(1731,19257700396052),(1733,6697284814273593),(1743,16787448310297),(1752,14594338750485),(1754,2572589854896652),(1755,595841864648240012910748825),(1764,39922315),(1773,3241090911319065),(1774,39922311),(1777,6697279019576879),(1779,16800082392228),(1780,20493313527306),(1785,27693764239),(1789,16452051345033),(1790,7586881547922321928),(1791,12519986195485),(1797,1533938094539289620),(1801,16798213057224),(1803,1178151740606210692957338),(1806,31724757155),(1813,8599304377770032),(1814,16791489300528),(1823,33344815132),(1831,5780413017504281),(1832,6626916070094905),(1835,8776327622895752),(1837,12943198595120),(1841,6626913899541029),(1849,7896168564861064),(1860,14317584990288),(1863,28508236431),(1865,8636414237430952),(1868,8174890991505929),(1869,27017947271),(1874,12806294371880),(1875,12804412702248),(1876,50691232),(1879,25281777824),(1887,32798492832),(1896,26883405833),(1899,2995971363192349),(1900,22053726269),(1905,25276006548),(1911,4006810747158736009),(1916,75405),(1920,16867599420053),(1925,4511848260949840518),(1935,17143947683481),(1937,6677217972756),(1949,2051486117932719693862),(1951,20440229001),(1964,55650955),(1969,17072545419304),(1972,17074683953694),(1973,62773993),(1981,2021313871740685839),(1984,26887658121),(1985,12794864104477),(1997,14593535063701),(2000,55650951),(2011,8777501501899929),(2015,2227092307909439729813),(2017,17209721459866),(2021,4349789520527447690),(2022,4530109155565733026),(2032,2994524086612492),(2033,63810236),(2041,16593129939120),(2044,6803528087068830),(2051,28942725298713),(2070,31733154491),(2083,33484296391),(2087,8527699220709006),(2098,62496963),(2101,50691761),(2103,12944407090330),(2111,2995352075776534),(2118,32927468169),(2135,5850371461504555),(2139,6697284814273592),(2144,4493904851952564386),(2150,2820186939866632),(2151,19738749317654),(2155,4258020139957767717),(2156,16521178956372),(2165,13766487775881),(2168,17070934770260),(2177,8390123616260668),(2186,50417704),(2197,12116117428745),(2210,98350),(2224,1443266245516335112),(2226,13288140005535),(2228,2995972832769044),(2233,19251258995222),(2241,64067260),(2247,28391767314958),(2248,64086715),(2257,4439367835573112470),(2285,28494080653),(2292,9577927540743176)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8882266ff8246199a16a9158e0217d8eb212784aa12d9afe0719c95165c0c21fc8a662c18b3a165873234685760008eb21c68e021bf824695a86663d08ec285a90c644c82228e58b1e3868e2224eac463789fe630da51e49e92768ce46ff1cc8b3a000871a5c745971fc80c22998b06165a2761bfa56a3d090c68e5ab2a25f97991bfcb061f645972998b063d69a763d090c295aa39625f9765111c93ab4340c30308772adc40c31fc82061dc8b3a20182da1ca8e8e89f86fe1c0816e16587f6030a7b6abd854e08c80de3d187623cca3d261d40c31fd826a1dc8e36a9ca2ca19582266b48baa124849a03080fa39d8b722e284462a4881202748072ce88061cc800216bc71a16b97c1201c7f2081826a1dc8b3a38daa7219582261cc80021c687f603e96061fec68a03799d91fdc56e8b247f31fc8e8e1feac462c787f51fec7f213daa8a1fdc93208847f34ee8b3a1c6873200047e73508d3e86047e3299800a87d8c7e431a00e5c447db89d971d03ae12e03a47b7345a1351e9c76eadc477b9eea7d23754763acaa6d225ba6c9164c55a16447572c29099146c3ee146473b0f493d51c7ca528ba4627068862519ee8ce4be40cb19e80c904deaa604d47172c58715176c5da73146db60fa12d1b3c00aa7246c710da1d51aec42e1b646af01491691a8ce8637f469b0df91b519cc572118466f1c48fd918fc0523ca46270149571186ca3270b460b38ca2ed181c8da44745af3b197c5164c5624d542679ea83be099a409162c76e1f24557148a4926bc97c9150c00a3b495110aac2520aaa39114fd432002958d14ad5820029425148ca4e9e344b37a39dd61029a3111fe8be21044470dfa5860b544075f498610f2d0ce423a6990ebc97625b97c90e2c55a23e43730ad800a4f097226189772296a56a880a2750cece0616442c78c79069014c732014415b4288ab2b4b40c705695b2039932d014c0c600282c656382be5fc80528478b1a1c38352058ac82b0297fa601a93694697e10b1c0c600297f2014a57a24e870e8b193da0daa2a23d48f5a3d7828e4178f4241d82c65f880e21ae91de60142c700281622c4a57a24e8b1a2a2a2a6a4d981a5fe88b2b0588e21fa8d9a359a2c287f80d24bc8826a9d42a394d960d079e27e82740bf29480bd031c70e0b194ce5448566031a2c650c82a2527872e07994ad0a8c052031ac0a53fa2c650c94ce95e94ee2a2a3266668e360968c363808e0e1cb82a20dc94d90a8c25a38da3262a28b2e260a53621c8c6e22394f251691a6060867e2ea98f5031d4ce0b195121598052847a57a53b870e4d083520e2949e03194f226094da0a894ae59c8339031d4ce4d0870e01494ee0b1951284783520e2949e19c856695e893a1cb94ae1d187b640a90323fb90060a38f42031438b4d0856695e893a1a0837a0e2827a3d18f423cc903207687b605ba27e559438b4d09da2037a536516437b0808f1ea6e4373ae880d24b282ad0dac2023c79b610b1c05295e94ee26294ce53c82c64d0a2c60da94310b1c05295e898a53ca2a653694ce53b80e229b868290594fe38682c50dac946060aaaa536a50a4248f7e3cda9c6953949ea7c94590a0cc36380aba1056c27203795b104bc9be0029b61017ca720818692b1f40531cc80526078172014c0522a3870e01797f253381628b18dc6563893ab2082be5fea31209f8f5e6068f32a2d96b5017c00a014828223f94da8b194321cb94ae3b2951209fa50253c4053014981e01493da4a480521cb870e533816214f805e88d893a0dc91ee459837a0b2a3123d6905e3d0815a04b97e230e80e2ab182066c3412f04b9b6a5f6415b0b2a3123d790763cc81622c48d5ea58815a2ab8e827bf88de5f897fa1fc9bb6038a65e0da81862f2415b8c48f5a3d08f520588b120e280e262d8b26056a5310e2cb125f382062809b0d0ded76e1a49b690dce23624e853e0588b122c68846a4d97865fe82061a4a2760b2a4363d68f5e6ed8e023f890761829212834436b038a94105eca6e03889668df405301481730029515014c05201bc00a4d04053002872e1c3869a29c88fe0daa23624e828209d80e23b2806e47491ca52ba96253c82c638083721fa87f2207820209e8f3a3cf8f460a38fde840893e1fd860a181805205e817281b858a8ff43730389bfa421893e06194850b1e84e86887ea08082c6a6a42838a982810dac00a3b2806e8a994da0cee41653f433738d831b09686510bec2ce52842c78b382790b0ca0e39642a319c82461ceac510a0ceca01b427700294d9067c3ca674819d079c2ce297419f2569ad505dd3420899b3d057ca6a89e415b1a497f5050c6665c841374e5972d04bc692605411f0af9561044c66a50440d767da2566c640cb38a8625031c2461ce8586826861a1b189f6281a3e6a8ca94e87f81721ba408b0d1808902fcb0ab2840a366c8ba9022ca8e922405f4fe9039014d4f28aa94d9013d3ae58d403300c9af60709c5d00cc1b60699b99) (ReplayFast.packedGroup 6 0x1c9cc72a93425799da1a207a9dc105dc176545421703c825507fc21607f458b1c98589267c99e950a4765184a030d083724db49f739a8f268468e4127cd89a84d467719d949d279ce322a4aa41278c5625d9469f5219432545869e52b46774d0948650c890619d875e9508f723d08ff68adaa3126fd35250293924a993e926ce90657049a35a4817e55a499f5229eae517499358a87d5256c3a21d79e8d253d87a5da98b245b970d250cae28ce8c2264c4937343a0a2886aa7924cded257047b72dd83921ed47531c68e0673e43cb1838a6638a91d68ce8c6a7f98dd624e94861d48d22350a1ea53c8ffa06183c9248ca6629c9505050c9ae29f8b1e386a71e3c79fc644f8eb63aca666a7b80968288ad694881ea050491f0b297a65034913084871a3fa99de1049cf1243c3d204597c234e8c3e68147170f481169bf9342037820e67a455f8a98d1a1c5855d067d34252b80de0f4951223e943230f819e53ca9368e2490b6b1943100ec03a007816a82b490752183a2527475352794861d494ad23fd49651e9e8652948fb1589755232c96e25f94e50b9c2e649b40eb02580e922ac54e15896f9228c20609e8f3e69da27261d8ec661b44f713d9405166cd1e1278e2616686f5227c20699e8f3e69da27259048934e0939e4e1488f1c9a1e69988eb1221e626846a5f120ec83220e899921ce2e2830a3d5219ca86a1441db08f80de153817e0768f2e3d0a2de545485f164854e4e248434dc93464d5935a45b936520dca5a273402700f80260058036201481b545950a3b195111b5c6d64784817166a8d1201e9b6694472b440a1121f782ad16ec23e8b9455774085ba741444715584460888806205872a645817e34685768c8aa1698c82123808b664bb8e8e920a5e624e90963789fe6615a57e2e98aa22e848170888b3a1cc80021c69f05155c2222c885563b19875155c2222c8987a111c22215588161ca881a0848d1a8c885764bb8e02209844692048273469d261219f6e008a8920ac481b2ce80c21558356a2b481708882122ce80c21558732000871a34685763ac8e02920893a25d895645fa1c637692661f997891fdca9a8738e36666825a92d82ae03e865284487df00a9b09155c7de0888b2208487f61ca8a4e03087e220185567ac9f42010818e4789bfe092880a380a4827b9897e1d796cd202e2f2b008eb1155c8061fd87de1f882222c882122938b062ce855638089ce920909625f9bfe615a5425b348070888b2220147df0888b221fd80c22ce8356b319bfe20187de4fa480703095a5155ca9a1ca8e8e879a2f28a78e6a3ac8ace11c8e2e0aba7e257e855682847f708880c21fd8806380999a78f878e1cc8eb24b58649201c212293a6ce920897e5f047f70308b3a0d58732a3e9d5d1fcd10266647e32a6876a38da5ae096a326496ab7215b8656306a79632a9f4274d47df092921e199875e7f0a45683f88ce5b547dbaf4a0ea4ab47bba6ba11a0a946ff1c69a1d1a8c5ea71940c303086a221686fe0dc8b3aac446ff1a8967203046a30dc800a6018b225fc40c303083720029785155cb8a2e58d4a8324407039886504deb9e382a449030c00a03083724a640c303081360dc82ca2c1800a10185221c6929225ba31269d90c22cf8a6260745232c78e1a9c7a22e1f79f6d101c0c204d8a8226b8b3a0dc86a60948b362c1800aac48b1e3c78e1a9c78202085999a1f7a1b61a8a82a69d90c26bc97e2202814293841370dc81368788b224a441370dc80c20028a9a04d8406601871a32482ca2c18a4e9b382128638e023d69a768dd909e4308a3a8c59f0e1fa893a22644070dc82ca2c1800a148871a101800a8639a764308555101c406836986104dc2ca0dc800a86c871a8639a7604d9819165c956061854e1c242b30ac84f10dcc37215b80c20d086fd0dcc0c285083420dc85961bfc7321f545971ee9d5d0dcc0c20d09d510a8c71a00042333589f69050ce328e0413725fa7e9030cb3a00280c20d887da05086fe081823204d9c7a0898b1e5cca6aaaf5978508cc6fe0818a660508b3a00280c20d8a1be5e182ca9669291050c7da03082321bf82a259c8a66002a32238081422c8ab2a5c9a00e431414300298625c881428a542a31f8896eb1a837108cc7da2ce80c20d8826a86f8e3634687f208c8a7e3928e1e2c78e1a1658f1d08cc00a0da8e36089990a0a8977a1fda1f692090c63808f42912823257d47f725d89565dbabea5dd42a32998b0600282ca31f871a6eda59a25d82a25f247f3002836a2c193a6a0a8f5a69d909e4309af24efa3763808e1a97993c91f6cb3a030ab121bf8a6600280c21f6973295a8f42431ab2a5fc47db1bf8b3a03083622c1800a86f87da5e082ca31f871aaa49bb694da2291f6c00a25f876331f97851bfc00a03093d9165c9e288b9f7d030c7f203085960b6876e1ca8e8e1c0ab721ca8a662c186feaa2876295a8f42431a396aca897e61d47635d98ec65da46ff2ce80020818b06)) (q (ReplayFast.packedGroup 6 0x63c206971a6063dc8f4218e85ba5b4974261c982e05f8666156a9360669c01044c0ca1cc87ca09e87d60d281121e3827a06386ae3a18e8a346817603281121cc87ca9b1823d063c27a9b187321f5834a1f28736032817638081122c6819e1b5828a4d48a7208186920c3920255b95461c6a6ce7369f2a0889b926ee854e7f18e22063952e2d59c1e0ed850a7a2430f55d954e1c6907d0a2c7321f2873601787d60d2a6c626f419f9b187329a7819e4d4825755d8a1e557419f9b1805e29b93a1044c7321f287d60d28b1a9b1abd61cd81124d482061a495ca40f95a615681622d49cba6d28a766e4a989044c05e26f40cb54580ca1cc87ca09ea6c605d819e34686ae3a28e86044823f19ca136157a5dd044c27a06780ca1cc87ca1cd87d60d2a5068a9a6c608f931a5049416044941e982a56687a423f8a9a6c608f948a4c894928d0a60a867423f6b194ad067c0ca1cc87ca1cd827a1f5834a2c6a6c605d94ae095819e4d094320b3945a08f8a721a4a34234486d63dc82223d09fc6388a2460a280d2abf8b560ed846231d94d9032c7321f2873609e87d60d2a6c605d8e0296b95169419342982869252780ca3dc94329509485032ca724378f423fd8e5a8b7828a0328c360e7945909ec732000833a15d847216b827a62b83721119ed21b5894eb318aee0d5427b1cc80020ce857611c85ae3a3856eabda7b61518176380868e188830e850876e0b684f61c080de081849e09e88a23ae8f3e2aa8b1e3178836088430f9ed873200086d624c82be05f887213d830e2bb822229a986d0c3c93226c830d188c3722c19ed22988ec605f9876058896e1c244730ce857620643cb2c7a5b10cec7320ce83ca2eb83ca0ce873200084721c697c511cc7321f583560f287ca1e3833a11c803a3468736000817618887321f583560968d1a00ea7861f28736000871a268927255a8ba23db8c5e8ac8909188c25a1118a6226b8b1e3888a823ae871a55d97a22bc8a250f2c33a11c87321f28736162a5aeaf58b1e08884460f295be61a9dae5d743cb570a2b242598560af8a6a8e6973d0ced5161cc87ca188876e05da2ca9a787d60c983421cd833a2d6949652989221a4a5d21618ffa7c49c0e3d281b28f9433b1cc8472346833a2c78eba05d8e221f286221dba2ca9a782861f5834200e8aa22ab94ae0f2945a1de8a490cec732188a2ca1f2876e1f5834211c8d1a05d822298ca1362fd8e263a1ac462be8aa22ab82460ce462311c87321f287d605d835650c86221e386e60968732346803a9e194aa52095064718752242c22226b8b1e7f18e222a089091d4ca4e2c094e91b9c73218887d60d587ca1e3825a50c8472346803a9e181761d489ae2c79fc63888a821b991be242cb5647e9fe6a5d89951b9ca621b9475318894320888a5654286e752194ae2c094ed188d43211c87321f287360008176380a5aeaf58afa2c78222188949a52094ea4ac9505188ca5694186e6525947a19a824a9508f6e3dc8c5e3fd862227346e7521949e92b94ed11cc732000881a16b858a24c881a1cc87ca1cd800296b894e0c3e7b60af817e0c38f6e3dc9a763fd847261d9766a28a27219a824a18844733b18471095d4ae545890a52741771cc8b3a2c68eb63a1a1e63ac81761309bcd05dc7322ce8b1a3ad8e86879a6c63ac8d1e34687d61f2803a0d2878e1b5a8de2d5817688d883a09541772ce87322c6a1e69b18eb208882261b984da05d82122e6871a1d49b0605898792e6d7c60849b3e3818d364ea45af16b871a5ef4b3b2ce87320008eb23468b9a206871a2e785ae5ef4b9f1da888d2e6c7323ac84c219287323ac8d1a879888e1db8b992cec7320008eb23468b9e20685ae2ce4baf0308b392e7c7323ac8d1a879858a96b8b9b2068b1e1118472570418b83c898a062863d18bc38218b999e1828b552ddc7327fc434f3468eb2376834e7f98de28608c963389d25202c37223245d75d89dae61b44735d898aa61b916e5c040432028042175432b2a68e8e1cc87caa6d888eafe8e16121849e886832a816968639d847228bc24e9cb40cf1f2826215b80ce6678a2d2dbd5165c397c62db98b1247c7321f2a6c6545970e5f18b6e62c867215796660ad891d2dbdb0261e4b63545970e62c8ca261e469f1a7945919ccb2e34686ae8a9803a1ed8eb22b88e863898a763c2a9623bd863e47b8c6a19c4b5b4ce82a24ec4b578cea6712d4c222089a6b92cec2a25ef48ab22a934d2ccca82852a67ea24a9812bcd8562e8aa5e05f96e649091fa8ce4aef1da8732a6d8e8e09689ae2c78a8296b856e3aea8de12786561c08ada8d14acf99fa65213c4abf4c880c24e64aaf5d883725274aa350183724d04a9f50083724cf4a6f6b193b9253c94e5454a6b2958e06084a715297c7ca127906d0f0d15a0f04a4b5279e8252b4a3b4a892aa61189666194a2742fa4910e1c3860e54a1f1c6996d21cc20629c869221c4a133c3848d283c5a29a7886d192c64a86e86e5) (ReplayFast.packedGroup 6 0x8387fa7528175042c372041d3420639459033ceb2130864900ac032003856e0108b3601787323a3876e0b6a63e09987cea6d888eafeaa36032a72e121849200a801a011825e8608106279860a2698a3a39883860e5945a030952628040331cc80420d08991003c04201787321f587ca162a2ca0d283420c982860508222089800e380a69e1f282861f583420d280322029cb615698a900cdcb61568a9ea9598a9003c14208991e20008e6a3aca30695f9ed6343892e00ea21a39b8a9228e80ce86d802a00d801a123816a0428396003803214c9c09044c7c217240cf03385de1719f8d033dcce16c9ce1027dcc217685de16c9c99010c0429b18732017814208882268478b1a8f68a8a2cb86d6064809e0448e368d8925a39d8e0238380ce1f0862e08f872672d802e06781da29686c29b3951d076c5924dc419f08487fa21741130278192010a6c61cc805e05082220898a8a2c68b762838112380878e0848176067a1c2095419f98d935105ddcea73285b2737409f01086d69b1873201781420898b1a8f68a8a8478e8e879a05a3838e16343809e0108b1a816805e8798e163838e023a381921b5a6c61cc814208882268478a8a29787c200e8b5608d81762c3821272d819e21086c254b855a546419f278a356217419301086d69b1873201781420898a8a8478b1a2cb81920678e368d8925a39d8e0e033862e1f09cb6076872608fc03a2d541db23e94561569435067c192010a6c62dd856e19d9459064c0421b5a6c61cc805e05082262c6a3da2a2a11e3a3a1e68168e0e3858d0e064809f38da5ae1da8e7615b84ce13080ca009993600b809e0b791d9064c0422c6a05a343805e8798e163838e023a386d69b1873205082220898a8a8478a5e1f0803a2d5823688689e639d8c3605d819223e9cb505dca8a2cba726a8d8609010c732010835626440431cc805e0108176067aa721118c660a8969255a97965ee419f1cc8002017878e1f2856e0f0819e1118e1a2c78111067c78e1c696925c5956a580866225641770178a9a1cc800205daa72666825a8c98222380950a232a48208085f217782ae1aaacde78e41771cc804250c805e1e38df626787ca615856e42f83c251688fe05d8e1a2c78b32192417705d8221010c05e2a686d61ccaa8a08887e20ca8736067844601081da1f0803a08d83c222a85d654a954255583a2198994e79d42373838e8e08f419f01786d6aa287e20ca82223a386a62a68732000879201087223839012409819e07687c208d945a08fc7268289ace2d984861c184ea138a72e0e3875908dce020008e460f488fa0f089f63978eda232a48208085de72d995a7cc995e9c9a8c1076c732a3e8b79067d1ba465918e46a92b2460419351295b2ae8944505dc8ca7c341133ac8eb61308e866f340db69b85c268540cb12787c21c0405f1cc827a044805e03285760368b6e573405f1cc827a01781130d28991017c27a9b180ca15d80da1cc817615b81121b581921518b1a2cb82061a4819e26ba3ca29da2367f18e221f0893a01781daacd8b5638f80ce098826e8d18236753951e1c69fcd08dc0de6a387fa32d89de28f41db1cca69e095405f1a4820629c805e21ca2e2753817e3d180de3cca6ca5b5419f1a4820608882268aca30a73690aa1c68ec2967951d064c27a9b1940e032856e15d827a9b1937a1cc817603681122c6868e064834a8f2a44608882260b98116244890d064c0ca15b857609ea6c61cc817603681124d489be91b93b9044c112545418f08387f9044e6c65168b1a044834a8f2a446088822697b8715044c69e4d040db032856e15d827a2c6a6c62cb81761cc8a2281686d6133818e0368192044876a166a9b629da236a37826e24e8b625689532058868a9694113032827a2c6a05a1278e8e15b81761cc8111064c0da06380ca09e8b1a816849e3438d1e15d8a221b58e8e15ba6c605d8732064a9b600986f6afe8702a378df2a31859a0aea0a2004a236785883a770823618da4de081869299e8f3e69da2725b5889e03799c26a0853668a419383580c9036c18e032827a2c6a05a130849e3438d1e15d8a221b58e8e15ba6c605d8732503937a4d4868e044876a205a9b600986f6036859aa37a8c629da23693799ca20e9dc218d819278d9a820f784b1064c19232c940a4e49362b3c4193a4d880e354a9660809c326f5853a224418f09e8a22032856e15da6c65169342063942e543948253a8972076418f032857615b945a09ea6c64d080de1a28b1a816849e3438d1e28886d63a386a605d87321e4943229c81121da80261bd859a1c0a8c629da2360ae99ca24ea0c669f9a42076872284c846d044ebfa1f08b79032c73209e87d60d287ca1cd80ca044818e067819224795cd064d126573a6063db9a76081a2725e781925d0419f044827a9b1940d063c11203287321f2873609e87d60d28b1a9b1817696babd65038206063954a571955a568855a199816272e8b526d29b92275a989))) (q (q (ReplayFast.packedGroup 6 0x163444701481d90e7ce863a683c9025ca760148f1e386a71e7f183d63ac80960e7a5210f5c0529c18e22a1343cb347839d0f0c03e844827908fc23e7789dee16f9de50eec6f2613418f06383c90e8c18e2d5405f063805d0e7c18e24d439706389410aac18e0aa4387063864d0dfc18e18f437306388210d5c18e860434f0638c610d2c18e7e643430639f6d0cec18e886432b06386190c9c18e342430f0638c110bcc18e3d842e7063a3390b8c18e45342df0639acd0b5c18e0b542c3063a0a10aec18e2e9404b06380490a8c5ca75fa53a771428ba67958d0a1c35e00fc03e0a185e617b428776285fe741427b09e89aa155427b71d9c7a16d9c6500fc03e724426f45d92ce58742670999442198948d099c67e1979439097c25e6dd85d26d4425f16d9b55095d9e68bc822508fc23e7b785b67b2423f17a85d27af42377879e6a16f9e3908cc05287e421b38d877d07fc00e4a6800a473409f0279ca1077c18e0dfa585076c18e3ac84fa2c68a8a304418f003818d067c84a6af41930838aa5063d1d6002929d062c7ae00041775de976e1fb9771053d69a55d874e5e1414b091a56d03ac54603a80f904cc3f61ff41135f9800a538410b1a39615032c9fa0b0405f0df90a5011c0ca01189ae2a0825aa5d800e0178b2e1cba786ac440cb003804626b8a82096a97647e8b361e1819a85598fe1af953d017c04638f8a82386aa79011ca820968b8604280460448132011800e2c7810a2cc80ca38f8b8e2e2805e0968a8226b8e8e180814a1b8857e346a78613b8a4681da159052ce8e38f8b8a201883e291a78615f4133011810a2a0825a2e1872e044e8e21ca89e9011c0ca2a089ae09691fa38f8b8e2e2805e0449b6e1968b362b48ada0ee819a07f804a01184c6125814d011c10a032800e0968e3e044857e34689ae2a091fa0119b6d044c00e38f8b8a2e18b72017825a2a089ae19499b22b6a77a07f872e1a6a0dd042c0ca38f8b8609683b62d2865204287c2a25a261042c0ca09681122e18e3e0ed86520428572218a8e22f7ab11044c0ca2e1825a2d28e3e0ed865204285721dda8e20f5410b03285720968a8226b91fa2a0899a37140cb0328e3e0968a822c789ae04299b230983b63068b32187811239c8131050d5d2002943504cc0520039ec5044c0523868ea6375aaf5042c0ca014825a38f8b8619586521b4a8e289887be9e080ca38f825a1958b8619486d2a388111032c0ca2c7a7e601789ae2a0825a38f8a4620f80ca2e38b8a2e0810a13c84e204c804a1809dbd042c9ae2a0825a38f99b22e18b1e2cc86520428142a388e8e0774143096811326b8a82a5d805e2c7a9d1042ca8209689ae66c8e3e1948b4a0328b862e084ea1b89a01041c1067d89f7235a9f75041c1063638d767de410708c9f6503ee05e3618d9e81940eb35e8daa81840cf3608d9a81940cb0038a8226b825a0178b1e34680ca2cc84da0ed80ea38680faa5d8c16a74aa228f2ab11032c05e0968a822c789ae03284b6041a982033a93d041c0ca346805e0968a822c789ae3868e9a03ea076a5da06aa7440fb00380f9032cd1a003805e2c784de03a8e1a3a680ca03ecb2eac440eb0968a822c789ae27aa98203a80cf9f2a975032ca8226b825a47e814a38f8b8e2e2a9762918af6a74883e051a26d017c25a2c78031011cad62c78eb9010cb8247e88bd00fc6a271e403b1749d0500cca82086a96d00ac2e2120a0dd008cc5e69d82f22319119003c732003857634680221e9802a00f8b9645588d500ac02a00385761cc80220178c968b28d1a37583d2a2b803aa2183260d38eb238683420898222adf80021e9a69e0a18e163578e461e487e600c8b5a3b7914a43a89962118ef23168ce2b3d820e16c9cd100cc7320038576346805e00a8c96375a8ae008803a1f9a8860c9834e24e8eb238683420898222adf80028b287a69a782863858e027c3a4824308c5e27187ea26589e63bca41e338aaae72d85de171a15e7af402b017800e15d8d1a1cc8eb274980221e989f23388dd6324848a8b2877aa2b803aa2183260d3893a38683420898222adf80029a78286380888672d809ea478aba00a8b5a549820e06a99b500ac372a9593262af9e824c74023008805e1cc800e3468eb2385a8ae15d803a00c802a0d54033017800e15da5ae38d87323468eb238687f692ea9ae7aca06a97c402301787320038d1a3ac8e1615d803a008802b2c68a8a062a3d9008c05e1cc800e3468eb2386822215d803aa218736a2b83562a6878e00a822a08d924200891be49591fe76b92c5008c022011803e0888446293919a461a4ae46b402b00e8825003c00e15b805e010ab7e1cc802aa9c8e363a4877209a8222089865603e80320008106030871a0848b5a1fe960100cc05e38d80421dc826a19587d215bab7e1cc8e8e0b6a27e0328eba1c08baa7ae8ac66f989e630ba72100ac00e15b8042017873200080320508222089802a0338e169a7809eaaf81120428b5a) (ReplayFast.packedGroup 6 0x16945ef33086050cac2224f2800a4cd425f0ca825e6cb45df04c9e0d176c42218c45d72a082a9174dfde0fd9ea513fe02e13f9aad16ec6c6a1f807e13b45b34c395ae061954d16bca9a83c45ab3a3abce985459b2ad8c922618a9286980828fba9b1164c19a6ec43272e08b920c9458b3508d3e0b7457b3468572b4845771ea8001010cade010456f14894cd157c5721ed440725e8405155c3f6567454b07f82e500ac72e00a43830e08df20ae43b70fb95e10c1c3b60c142c7197866d02fc9461fb80be06f81b20b1a0d10c9c326150c2e63ae40bf23d81aa02f40c7150800a03145475f7800a53545434bf935d09fc00e09f452300294861e4874e14f45072628dc6286a412141892a2ba86ad141c1a2abe44f70309441131d73203e955d12dd4ca030980d10fd8be62e8af510ed96665a8af50ffc68619a826f5ca80c2523423f1ce826d04cc57a04c832a1319c5a0c4832e0038052b329bc206c843904cc32e15e8256789815210f823e13983fe788813278a8d6211b8c0215e82567898d6278b8e520488bbe0c4857282e90f243e8fd243a9bd22ec8c4a772842268488469e941330cb9e2e0ff9e22394857a095815210f84e608f9e262ef84b63578dbe08d813282e44b712d846d04cd0fa43aac5e04c9a124169dc912dc32e0ff9e2215e82563629e250ffc57a095832e78980520c483fe35784b63599e2a003a62a6f081a610e44b70cb857a095843e05484e60c4823607081ae6849d026f0844e02ca6d90ffc32e15e8256789843e08f8122330815213983fe12d9e2a36e846d0ffde2e2ef83123f08f0233ea1220ff44b711e9bd26f09ad2772443f0cb857a00380520c4849671681be10edd021509a110ffc8d2786ace208d432f0cb832a15e82564af800e16d85ea0c4843a7c9849608f83fe10f9c19001c0063e5443f16d85ea014843e0d89d6d10fdd6e04e829a7ee9a7a10281c26379fbe14b92367f243ff17a85b6003805206983fd10ec00e01481be0ffdd6e1509a790cbc5ea16d857a09592be1319c5a12b823e0ff832e3308bc63668cf50cbcbc643c90fa3f4a1061b7a742706a72a69e432b09785450c6d94665d85b665f42eb07a854a1ee82169a7800e12d42cf6c5a16d085c1ea1cb8e0e386854a085425b16a9e627cf9e0616d9f21085e32638da1dea389f429e5831907ac54a07a82160b3825a8c9a72e94eabe50b3c2161578e02014870e00382a60b3852a4f3ace638697fd0b3c2a60038b060da82a6003821607a854a095870e1cb8e1a0899c8a7238d8a339958668d97810a9c00e53342170038216152872e386814e1e18226720836a08ac0fa14f421715c81ea08585066528e3608a4263648992e16d9925085c216152824e87b81ee15c81ea0958bf607f8eaa92e832a37542171528a9a085857207a81fe0a9846603f82610a9c54a2a6821607f838e098c04a07f85227aca4c9096c1ea1528256003825a12e8bf6098a4c60a98b7e11b42a707f872e3868eaa7cd832a652426322b846e386855e6d89c8a3699c71096c54a0968e1a155425b152827a07a8052003825a0b38261096e0ee040824e858a83d07ac00e3278c9607a82ce0148c720cb854a09682632699d11096c1ea10e8e5e003872e37c85a21e1826107acc96398854a095800e07a825a0a9ac6a1579b6211b9c8e3669c710a9c25607f82266e49bba6b081f22769192012425b3978e620a9a53a11c825a93a843e13d42a7398a1ee83e8a2d07ac54a00382ea07a82a61aa850907ac54a0ba8c9e1b2856e9c781e915bc2ea397854a003872ea8684b507ac38e1aa822e07aa0bd0bacc9e0ba82261b2a71d0bac00e3258c9e152825609e84a213484323c7a12a1579b627239c726be9c8671a9c6e36682e9157c05200280fa5098ed250a45570898279152c00e014835d08aca9a07f852283c8229151db2a16f9b35150c29a0d8453b0ff9a6514dd7e658e854a5b242573468255142c0520d78279053c14e0a2873e03e954d0b3c052aa480fa0b38529135da1667685fe6a6438774c83861049df500edd8a00e9d59095c4d607f80520038d1e3a98d0eac4833a8bc825613ec03e0148361052e396887814912dd2321e0a0950e1c41e74c42f77e39e3a1749fed0b3c97e25d9595046d4c203ec2f603e83860b387421a9830200287920148786150839aadb934229986820de81190e1c0fa12d82f6136800a3b381726668e021508386a3294fe53687da12244f7a8f86510bdc2f6137c00a52744b712d84db00294ad12dc4b603e838707f805215083860e640fb01480f912dc4b60c0800a1e480520d6933a53d82261a0820e71e44b70bd800a527800a53f8afe2938ed24d0846e1a09e66564820e3808f3e317a31600280520e693fe38da3750bdc65e1d2860e0c08792014835e0bd422b08a83cd12cd77e00294a5041e0de1c087769cb40fb002950903ac10603a8d9203e449f31aa915122c00a53b42c338b8e320b982c23af44731fca1b911bc00e)) (q (ReplayFast.packedGroup 6 0x2a68e6e1b2a71e7aca06aae78a9a39b86ca9c78e9e03281fe0b78eaa92e80521cb82ea11c8b36269825a024982208b82d211f425b2a68e6e3a984e6338825a11b419f0679aba8108852812419f0679ab6215a045067c84e06742bb3848e220ae430b7d5a02e35ea039046c05204685290bee70e10383f50a1da8e9589a1503ec0fa0029431051d62203e9535047c05271f410b4ca80c24f3408702182ca04740870be9419012c72e00380521c3839a71f97860b2804a2c798064a4a4b20149c7e0e68b22603404b09b872e0038052012801a0958eae3a1a8e20d78039012c01a3aa8e9e01293160218b3681da069021c052003801a01293160218e9e3aa872e440835e098a07605a404b006804a1cb8e9e0958ae62b68eaa0428146ac0826f0038237014839a07dc03271f410b095804a00681ee858872e080800e014870e0e69c7eac492925e185723738b126bb9ec668d8162445868e12d9589012c04a006872e440800e014839a71fab12373810a00c8785042c72e003810a09b826a1919ad20cf410b0539286825404b006872e440825600384e60128b3628d8a32a648b369dc87820c6404b3a78eaa2f6804a7e1aa122bd404b1cb8ce9006c01a095800e07f8052ac4a3220e69c7e5e182ca0128c8231a8c9a0b98eae4a48b1e60182121c3a4b208d404b0068052003ab128c8839a5e181f671f83121609ec6042830a4f6823e01282067279cba601840227b9db6135410b00680520039c7eac4a3220e697860c4858204242377058545012c05212d80c201241f7014800e71f839aac48312160857209e810b0a189ea12d80c2601804b0428fe5006c2562f6801a3aaab6208d8df28448e2607d804a09ec00e014839a71fab124f68572081823eb344237014800e0e69c7e14280330309811006c00e00c8bda0958eaaad88df2389a1aa07d804a014801a0d6839a71f93da0819c7a07ec692607401b00c81fa0958eaaad88df2667a1aa00680362cd8a1205a84e5012ceaa3728a8276d82ad00ccbda095800e014839a71f8eaa3a7ab625e182ca0128032389980637a8236a86827908dc0521c3a4b212d404b003823500cc9ae095800ead881fe3728a820e28b368e88252051803230582ae01280f28f0438b014886209ed2321e082cd08dc0520d8827904cca3a04c85b608d436b014878248c835e24642870148285051e076051432f08784f9051c14613940d70d680d509bc00a01484b609b80c212c9bc65aa43170198bc2236a1150c3c60e19a85861e092327e24303014800a03e942e3b3852900ec03a0c0832e746430b014835a00f42f701489a628e82f508ec94608e430317a85be17740eb03a846d051c14644b424b014815a50e944250f944e2bf82c5082c46e057c31600894cd056d6160029451032ca9a1c94023032815a008800a030958d008cd5e0028046008815e2c1a1b229f8e1a9c78b1e3c7929a080820a4f68a660928b3e25a8309092d0c269da4da1c3a7060c3420b3578046008815e86c8f1e0808b1e386830200289ca5cc824a4d292321bf9785057c0ca056c00a6044023032800a604830a008800a011896a2939f0e4f690c2317815a666973281fa289056ce02084a5e9008c30a296820a0af80223db8f7269d8c5e3d0a28647985e28b8402308282be2ca800a011a6061cd815a69d8c5e008a28697291e639f86b21c38e025e1929a5f88eb63ac8a92897886e0f2415b2968b0e032800a430ab6a60440cb032815a084800a601415b057804695e80ca056830b00297f10a3c1fe111415b24e800a5f8800a60181622c4a2d297287ee056428b0028369076cb1a2a280521c9828e076415f2c68052011828a3218c6e07f815e0a3ce0e0e8428b01189e62c68a8a01481fe39d8e6a38b8e160e8415f2a2805208c839e3ac40cbb0180470118b4e002981d011ceca5338e46357ab123b2804630e97e24a48b1aa4d97fa22c8e563688d7236291f62c4816256388e28b1906a41c93da0a38f4223c8a0a8a340473b28d5e391ab122c680465339292a4d97fa5ad84ca0e240473b28d5e391ab125339292011980603282323a397860b28a69032ce464a48eca5f880466018e024ab90a2840871e2829076425985625887561fb94ce2c48d5eac48b1a05880e223988de4f68cf22aca252ad8958e5e1828a0c240473918eca5f8929225894ce357ab12014929a2c683d60639c2638080ca4f6a252011958e5cc916e5ad40cb03882061a48f060328a7221180e28919c263d18ec2380a10244c815e2818e5918cc05a450a74108ecb12058939e47a820241a823918bc96e52d404f01393ae03793e1152cdee152804638946231e58001187ce3651a461b7a99ef2711ac5a80b45cf2b18ac913dc4f658543af0eba7ed0fdc3f61089a09027c09e73045c717385c664485f264e45c717185c264340cf4978da603345cf65c99421739919182c0b201246073388dd5180c42a15f42230889779169cae62b889b626e87021c18776) (ReplayFast.packedGroup 6 0x7a9ab4e80b403b001800100cc0060d5401b3ac80070148132095815a09b800e0518052003803e0468032001803a1aa8dd637884d21cb8086006403f014803e01a800e1cb9c7e00c800600e86aa3758de2134804a021c9164a4835e6bb87860588149012c03e01a801900fc032001803a1aa8de224e800e014815a0c09c7e4f6872e1d8403b003814600c803a3758de200184d2003805209b801a2458085006c26e014800e1cb839a0d7801900ec00600e8432055403b00f803a00184d20038032014839a1cb8e12012823603ca8e221893da07e80d503cc00e1cb8786191404b001800e014872e0e6978613480329a7804a16180f212d83fe7c49a6e06f9b5103cc00e01280520e6872e5e1830e607404b014839a5cc403b00e803f00380520e69c7e601872e5e182ca1c3a4b2607403b0018be207f8b1ea7a8eae6898c6a0b9403312e8005006c786053953e164400700c80060568049001c00e0148006119857208240070018e6a003805200e83620d782960a680fe03c8312ac4825600681fe15c8dd6139845637898d649282d500ec006003805200f803a01e81f20cb822e04080f2082800600e904a39a825607f8572375845663585d607a41f70be81f5080c3860a14007056800e014ab12012800600c8572119403305680520039c7e1cb839a0128031001c15a014800e71f872e0e6804a00180337b1803200380520d787860539d0e75d840e769400705680520039c7e0e6ab12001804a095801a07f870e15c81021398dd63788236115815230981ea3d99806add82b907ac00e014872e0e6978671f958a60385463da9aed001c15a0128256003801a014870e001ab121cb85720e69c7e1398de211997864f6815224e80d294c8c7e1a4980d001c15a012800e014800639e9ec60d8827a7454007056800e08f804a07a800507de70e07d92d268541f71048f55001c256003801a01483627609d8667d9d2a7419d7a3628bb6001917107ac15a003823e095801a014ab3e04588460d8a6267619b1a74a85ee75e415b0038145042c8468ef40fb01d812a18240870d786f9006c01a01a80520e68086014801a01a800e07d4087003805203e981201480fa1cb801a01a800e5e1820a04280861288256125846a1c3815a14f8ff292c84c660188620128202378893a91f415b03e801a01a811f003981d042c01a01a800e047401b056800e051801a12b805271f839a04282064a48362983415b00381466e4872e1288256125804a056401b0069b92089872eac08b1e26b8052003835a1288496b1a804a7459ec61199e7e07c8262284401b0038146014800e0d6872e128801a0f080361cb8256125815b00380527e58209052db226c485126b640cf033846d051c21a07a8052051814a030806a1c3815a6d88226b34414b014820a08394fe07a94c201a8146042814a52c8976254aa55052c0525308afe296a536523862e052420f01481ea01a9b62051810a08984f61a2acd107ac06a01b868200294fe083822601a8052b3441471cb81ea051822a0028052604806a08a800a02193da2c1870e6ed422b08a94cd07ac05207a8209086c06ab1a41eb07aa449056c00a4f3820a1a28666056972a94da4b65f58a7e5ff800a45897e5085c052187a57e076415f18184e903ac7260b740930148b1a150406b02480ea01a821503ac0ea057809101ac00e0bd806a02480ea0948a9a057a8ca1cb8729057c72e9a740eb1cb821a2a6825a83c8092380806a014800e0978e1a7399f4208083c60cd815e03a824a099877e2419e8d086ca9a096a0f201aa7a201a872e0038092097821a84680520cd815e1df82cd097c2ea024421b0948b36024806a2a681fe0a6807aab682aa6b9821a39d41ef12294b503ac05203a415f1d180eb0028031024c00e07f80528bc8e6a38b815e11b82e20d08092095849636e85cd024ce6a01a8a9a666a2f28a78e2e0249a2681c800e71680ea88a856211b40eb8bc8e2e6668a9a01a8e6a8a7809281c9a26716800e1cb836a38c81fe0148c7a2529eb281a825e15480c20588535024c2ae1aa80e901aca9a024806a666a2f239aa29e38b82ae11280eb0c4872e168406b00382f61cc8092325a4ca014835e15c82563758092325806a03fa4ba2908a3228a8a9a92da4ca93580ca07f8eaa0b7872e83d877e9b782d5024c09203a80529128e6a8a7846e113a0be1f1815d04cc00e082409304c8e1a07b9f4208b809201e82d292e82590bdc05208242d30328e3639783ce117413304c8c96096c46e003805205741333aa8e1a2a68e9e03281fe0b7a32639d8a4228a8a322bd88b6003872e07a877e747833d03ac0ca09681320b48e5e119809282480e90b4ce6a32781fe0968e2e0328c8a0b991b27aca44a04c8e3681c846e014a06a2698a3a7158fb206f82563669b9504cc25a38b8e3681c80ca014810203f80ea9128e6a11282f6269813103aca3228a81fe0148e5e3868eaa0b78ea608b81ee83d8dd626980e9096eb9e)))) (q (q (q (ReplayFast.packedGroup 6 0x735938e806a1ae56e40670018896220a02e576a019016c00679683d24419fde3e09e42179836673da01a22086c9015c0b2245a649014c00600fa03a4169aae003805236f86020199c460699b8a76680061269ef200fa03a4169aae36f8602a99a02e5b183d2000800600fa03a0199c460299e5a2ee80560d482720168631015c0067f78e5600fa03a0199c460d18056016c846214a01a4ada44d015c0060299e5a45c8f9642e8f923c58f820168bba7f780563159cf62da836e078a179019c006309924a35384ed014c006003803e80e905a6ab8c2680981b67118baa6b482fe15ca02e7f7803a18780ed00fc006014a02600f807266399920199b8a01a81c60709f566ab9d9a12481f2110807e02c813a7bca8aa0439fde8018cc60488a960a5852e11d80a23ed9ea63e8a76901ac0060199b8a014a02606b9c45019c006014a02601c84be7d5806a06e9c45014c0060199aae0149f5606f9b8a06c9c4601ac12a0cc8071019c00601c80527d5803e34880667bc84ea140806a04a80b67a98c0a035844a80b830a7f7938e8068bb60ee8fc6438982a1a18c4d035c00602d9ea601a80b20149f560199ef233184ea01c807e348964657b8846220a02e0c2a01a2ed83b502dc00601c8376014806613a806a03e807e663999210b86baa1f8a965ea406b00180520199ef201c807e7d5803e711812601a9ea610ba87e0bb8846220a02e8068bb69d490e23f4982501ac0067119ef2331803e3028f99019c00601a80667a9406b00180721299b8a01f80527d5998e664842e02d86baa1f8a9606a9c465ea81dd019c00601c84a66e280527d5806606a9c45019c006014807201986f23f19f561439fde01f803e34880b201aa0061e6856a0c2844a9e2406b0019219019c0067d58c0a7f7803e63ca74e801921a711405301c849200180727bc8066110842a6ab80527a94067001804a0008b4601a80666ab406b001807201284be6e28122331803e01a9ea630285263e69bd27118fb604e8fa280180d60ea406b001807201f8002003803e348a8820bb898e80ba20633340670018072012800e12f9b8a663999201481a67a99c46028820e0c78199014c00600f807212f86ea0489b8900fc00601c8052019849212f9b8a00f9c4606ba02600183d2003857e373800280b898e16e85d1019c00601c805200f9c4612f879d014c0067d583d20149aae7f7841a0f9a02e9e69ea5014c00601a9f5500fc0060f480526ab806600f9f55019c0060149aae0199ad203f406700184fe014c0060f4807202c807e043805212f9f5603ca02e225800601c83d201484be7d580f2019a02d03cc00603c406701c807ea2a80b20438a9621dab31014c0060f48072663999204f80066e2807204680520f4800e1249ef2048a02601f80b20439ea61499bd23ef9a6a174a02e222a01a01988ce059800a5a740530019b8a0f4807ea2a80b20438a9666399927d584ea077824e7779ea60fba02e2228052806411b00183d201c998e664811a04fcbaa0c1a7a9046c00601c83d202c807e0438896040c5d280b40730019e5a01c810204683d207a9aae02c81ce13c84ee003813e0838195073c0060f495ee073a02d07ac00610484020f781f9046c00607a820a7a9807213c811a001821b9ca9aad082c00607a9f5601c84e2012974e80185160409be60038002360898a339411b00181ea13c9f560409e5a5a2a17e04641eb01c81ea07cc0063028c0207c41eb001810201c9e5a082a02e6b49ea67f781ea3e78f860d99e42179a01a7809cf507ac0067f7807207a9e59082c0060829aae7968d227f780068819045083c00615f898a000420b001815a01c41fb7d581f380b9ad27a9410300180720409aae056dfde055c00602c9e5a4fb85e607f9cf601e81f207780fa13b41470019fde79683668eba01a80b9e42179888a0514103001807279681027d581566b49ea67f78c0a0568bd22f3a01a80f93ee179a16673d41eb2d78d95056c0064da86163654157001a026348a02e8208bba4b04103001969501cc00671180727d5810206c9aad046c00645c836680b90368064103001811a5d18073001811a7119e5a0409aae01d849a7bc847a3eda1063e88156809815a7a9962ea20a02e2209fde2eea01a103807281b415b001a1ae9d341570019c46046849a7bc847a3f090da14c8cc60409aae23b876680b81563578d2e4df8c0a7a9415735f846d040c0060469c4679680061269ef211e8fb6841917280b81020d9814b806903606da025040c006040411b0019c466e2811a3f5800613c814a373844e053c00e15f414b0019e5a80b81ce0019b8a3f5800680b8c027969b8a01884f205284360039fde2ee857e8eb8d5e285414b0019e5a80b9b8a0189ea69d38f9e3e1a3ad051c6ca73d411b0019c466e281ae80941031029fdd03fc59e7a940f31069fdd035c6167f7408736b846d01ac4167f74053001800e80988ce0019fde0f987b2583404b0019d9900fc0060fa841e) (ReplayFast.packedGroup 6 0xe81321c48d5e06b84be13084926c69d8675e913a74a404b00e8132055807e15c804901fdcfe17d85f21709d5671ca53a74f407753c80570028259013c98a09fab4201f81f20138056346a962023ab3e98980fe01d8dba9394077346a96201f81f22a1882e2628075023c07e07c8a8620b8d1a2628c9a01dc89a01da42101fc846141804e0158d1a028807e029404f141898a88d805634680a6262804e933808e20b886504bc1fa07c404fa5181f20158d1a02880a6262a57a05c8b1a371919e02a811e2868a8e3a3892a249a3b604e8dba189819e01381e20a48c464fe812e67a40570dd8d1a262801a1ab8bf60d2400f003805507bc00e07b40230038021011c00e01142af00384b10aac00e15b42a30038efd0a7c00e14f412f003812d0a6c00e13242970039c7d0a4c00e55e428b00392910a1c00e498427b003835d09dc00e0d64273003836109bc00e0d442670039731098c00e5fc425f00394b9096c00e5fe425700393c5094c00e5ff424f00393d9092c00e5304247003932908fc00e1df4237003969d08bc00e5a941f70039465073c00e56041ab003957d05dc00e54e411b003878903ec00e60440c70039785027ce9611681e101fc5727c040772fc8019001c00e0018d1a0068e1a089809e01d836200e807e03199d68469db1031c00e07880c63249c8a1089c7901fc00e6d8828aa6e806d01dc00e0278d1a0068e1a00182268a981a203e8116031807e6d8807666899e267b8176236871a52d407f8a980fa089800a03d93420de94fe4ff807d03dc00a1c494ad027cd1a15c81fe006857a1628c963788e1607381da8728995001c11a34680060068e16383a11a029809ea3280f5027cd1a006a11a02741672c681a2059848d046c00e0018a9a346801a3858e0e07fa0f204680920029ce600ea9ae1c480a601794ad046cd1a0068e1607f811a16b837d046c00e0018a9a346822e029811a0279ce6003800608b8d1a029811a02781e207c80e62a6801a3869f420eba0f23ec83c606a81f5027cd1a0068e1a1f7900e2a68d1a0068e16383a0f2027805e844411b346801a3858e0e324a8ca08d80f703d811a279809e017a69d046e53a9b6811908dc1e28c98e1a08d9f420ef81f508dc00e72b422f00380062a68d1a006a9ae8469ce5001c1fe3468c960d0857200140b32c78e1a02c420f003839a71f820e1c6978508ac132346810505ccac62ba80a9047c172047421b061880234a420f2168131082e2a607c403f003803d07ec0e607841f309d800e5f841eb014a111078c00e88a41df091910d075c00e5aa80c251941cf0dc80060ce411300394b60308111072c2e602c41c71f685fa791415f0a7aa220a499b1001c00605741c3001862106fc00670e41bb00185c506dc00616941b3001a9b106bc00615d41ab0019021063c006166418b00185a9059c0060c9415b00182c1055c006062414b0018df9051c0062b34143001818d04fc0060e8412b001855d009c00600941270019d25046c006172410f00184e9041c0062d9410300182f103fc00613c409f001809d03ec006a3c40f3001a70503bc00695f40d700189c102dc00663940b30018eb502bc00663a40ab0018eb9029c00613b40a300184e101fc00673b407700199dd01cc0061c0406b0019fd9019c00669f405b001862a0274057558871a50640530018e8e0b68105012c0060a8403f011858d000c0060008006014804a7d5803e80e80566ab81b206f9c466e289161bb405700180520129f5600fa03a015807601689162609c467c082b256d842e7f7a02e7a987b23698519016c006014805a0129f56266889680b8063369846d016c0060158076014804a7d5803e80e8d5e36d898e80ba72a7c082b2711842e7a99fde1ec8519015c006014804a7d5803e80e9b8a13a81aa6fd9c45014c0060129f5680981c66e281ba71181ca086404b003800601280526ab404b001803e80e8056711804a6e281c259da025014c0060159c460149ea60169d9a04ea006056800612484427bc851e050405b001803e80e80520f4857e36e8101015c0060129b8a0149ea600fa03a06b80ae069a0266ab8dbe015844215f4057001803e80e8dbe6e29e5a13b8062016857e113a02e7f781463e086f2155a39e801860e1849fae1b8877d012c00601280566ab80060149ea67f783f202a849a7bc84be796806680b806a711813a801851e18583a63e78f860d99e4217993ee8069cf627793e501ac00656e8149019c0060fe91723e086f244190d20759c45015c006012805200fa03a0158d5e36e800612fa02e7f78e56001a02e7f79ea61269ef27968bba186813a01aa005015c00601280527a980061269ef212f805680980067969fde01c80668014073001813a15f9c46113a02e2ee8da27bd406b0019fde019c0660559c45019c0067969fde0f686164b89e4217993ee1a9910273d405b001803e80e83d20f8857e36ea02d015c00612f9e5a00fa03a1269ef20159c460168066)) (q (ReplayFast.packedGroup 6 0x2cb8b4209b8d52017ab62020803e8138d8a814403f0c8823e291864211740170228bea0138006027814e07f81da00f40132b88ac202a89ae0138006027808a0038116133a7f20048016065805e3548065022c03a013811604980a1021c006013800e027811204580fa00f8b2e0178d52022819a16c808e71499060468286a0b4067636990606998ed013c006007c01e03c87a1007c01e01380f204a809600f404f2c68d1a03c87a204a80160078a7605980a5008c0361a5806d000c02201384c20009a91013c06601380b66a6404f008804e6a380861308d1a2f98d0e11b8d726a580da0e08c26117814d021c0226a48086000c4be12499aa6908122330800200e9a85021c0926909a1601980062c6ab6202686b617c808669b409363198c204180062c680aaad88e8628490f6036404f0138005021d102676404f2f6804e11b802201181fe076814d018c1fe04f404f0088dce0829a8a95e89660a240230199a5601880226a580c66a2810a06f9a9235b846e04c80061eb804e00680ee0248c6a3068086098825a1b6a9ae02f881e27f410b0319a8a01880226a59a563708139031c0620089a966958066361846e00187ae01382622518259018da8e69580c63468061031c0a20dd9a8e6959a92364846e0318f26001801a2fd8dd6309837d031c1e200180a20e483766959a8e6a48d9211b8dd6127837d021c452b3681e1008c08636d846e0089a55021da566a280863038db206f800603b837d02dc5f668540af027846d000c0020c5408f00082a9020c0020a4406b000a9b9015c00253f404b000948500dc0020a94023000856615681f5002c71201a4003002826202380222c480060208a76013820a34681a21ab8dc60268e7e24e82ca1c681628c480023d48f5a00d80ae02d90ae2c988c203182064b94037001808229d820a2c5a65205a80360424023001808229d802211b804e6988346012402b00da72e00a404b001804a002805608e8175042c0060208b1629da666087810a20740a799fa65202940830238006012800a08281a202682ca0208162946822d050c04e11b413b360846d04dcd1a11b41330278005043c10e11b412f15c846d036c0da01940bf2c280bd006cd1a006412b2118811049c87e07c411722081f1044c86a07c410f32481f1040cc6e07c40ff32181f103ec87a07c40f720c81f1031c2560029331030c48a098406f01b824d02ec4de099409b13680c501fc61e0a0a361012c006008807e00180c200f804a07880828a98186058854e02e404b030804a026846e068a2a634686ae15c812a189801a06f8e860b9838e31a854a3899166a358dd60439b9235540cf07f8215030c0820128186058809a11ba9f2078854e87380bb251812e07c81d28be893d026d1f2020c00a098404b01280062a3a1da0a7808223a808e001819a046800a026875e9508f764228262061894634a9c4e027c98e07c409b0028265023c02211b4083008800601fc46e0138075012c022002800611b804e096800a098804a001802211b820a0588219012c00a093403b00e86da001403b84b8bfa8498376050809a9c28a7a020807e00ea14a1188c260128051020ce1a0568e7101fe1262fe8376040a14a15c803d017c07e11b405337580cd00ec08206c8b1e0148bf2274867a00e40530069056220803a59b404b346803d00ee236001400f26081f1001c03a014800e001871a03082ad001c04a014805e00e824a00181f207181ed001c052017804a0928a4e2bf813202e800e0758d1a0068e02001815207f818e0978956165aa560788136091400f014805e04c8d1a0068e0202e8006054804a00e800e0a9871a08482ae979a0e27d7405f04c80ba07f895e012803a53f871a088405304c8d1a006822a02e800607f895e0128e8e77c900a0178072014808e09e809e06aa1de53f9862094822e0af817e41e8329027c13202e800677c8d1a00681fe0178052257900a494804a03d824a08480f9017cd1a0068e0e38580061218482129849a017834e989809e3098dd503ec2a209ea8e603e81cd03dc13202e81fe257800677c900a494804a03d81ee0448236084827aa3995a603ec17e6e840f70128b220a940bb0e680fa0a2896e00e829608396ba0478a560ada49d028c46607882021769d3214e9a2101fcd260028299016c8a607c404b04c8d1a006807e01281fe0e6800625784be12680a203d808e016827202e833503dc04a04c807e0e6800607f895e346849a12f80a200681c20b380bb09e9df207a40a37aca069023c01a08f811a77c805101fc1c206b81567cb807e08f8132346801a01f815607081ae7cb804a0e680063858e0e046827277c85ae017805101fc1320e68e3605581c206b9f2e0128d1a0068e16383807e1dd827692e85ae017812501fc0f600e407b52fa146064404b012839a38d81ae0558132750992e64aa1ca15c81f207880e667d811602e807a877404b04c81ae055804a15c9d41012c1ae0559d42012a14a) (ReplayFast.packedGroup 4 0x37804210f802e10e40030018002078804a01b81fe0308b1a025a57a0338056004806a08980ba0208b0a1c482c616180d5000c04a008806e001a57a0f4800200b8009006c0a60064087101801901fe19600640531598019013cc4200640470118019012c11e3b28019007c0ee383810204f401b00d80060508b2e01f811e04d808600680a22c6808a2b88e8a07f80c201d804a24f908642480b64178f7e015a2aa8f28a760f582ba078801e013812eaa1881e014815e051829e6e4991e0e5404b001814201d8186012407f001814201d807e01b809a05b8182090829d026c0ae00180c2050807607f893e02680b74208c5e4ab8e0200640af001807e01b80c2050807625180ae043ab428c9819a16c85220469c4d01fc006028800607f807e026c096015407f0388006050807620a80c205e906601f8ec207780b9000c696037800100ac02a02640a7357814d028c20a11b401b006846d027c1b602640930628099023c1e6026408b02681a211b40871ab846d020c6a60524027009809901ceb6202640673a38099017c2da026404f31a846d00fc072026403b22e8099005c7760264013021804e0018126044811603e803a02280120059a62027814e11b800e))) (q (ReplayFast.packedGroup 3 0x6800e005800a01da32603486ce866401b01380e629487eeb24807e02185fe4198faa109400b002801700780fe04081c9002c00a016400301b800230d800601181fe2a28b1a95e80960048056005800a01680d201580c28d48079005e416030400b82380f63858e0e018400301b80020018b2e0148b1a019804a2a2a57a84781fe09b807208c80b20178be63438e0e089833a002802a00580220c8801a2bd4023a8d809e12a81b9006cade240a659005c05e019803e00e808e0ec8091002c1fe2c6806608c8e0e01c8be604fa11e09b805e95e8a8a033801609a81e20068026) (ReplayFast.packedGroup 2 0x3607f80062c6800a000800e02a8e8a01180ca00c400f07f800600280023438a8e01180ea0a3400b012800607880022a380522c6ac0a95ea11e07f893a004834619f80c2015829e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check2 : (runProg 6 (evenMask 217) (after1,get4 after1 0) part2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z249:=zu 5 0 [4,7,13] (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z258:=zu 5 0 [7,1,13] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z306:=zu 6 0 [7,2,22] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z592:=zu 11 1 [10,9,15] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z604:=zu 11 1 [9,15,43] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z692:=zl 13 0 [12,15,9,5,29] (by decide)
  have Z693:=zl 13 0 [12,15,9,5,45] (by decide)
  have Z694:=zl 13 0 [12,15,9,29,45] (by decide)
  have Z695:=zl 13 0 [12,15,5,29,45] (by decide)
  have Z697:=zl 13 0 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z756:=zu 14 1 [15,10,30] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z809:=zu 15 1 [14,11,31] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z822:=zu 15 1 [11,31,47] (by decide)
  have Z824:=zl 15 1 [14,13,11,7,31] (by decide)
  have Z825:=zl 15 1 [14,13,11,7,47] (by decide)
  have Z826:=zl 15 1 [14,13,11,31,47] (by decide)
  have Z827:=zl 15 1 [14,13,7,31,47] (by decide)
  have Z829:=zl 15 1 [13,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1015:=zl 19 0 [17,23,27,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1470:=zu 28 0 [29,30,60] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1549:=zu 29 1 [28,31,61] (by decide)
  have Z1554:=zu 29 1 [28,21,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1598:=zl 30 0 [28,26,22,14,62] (by decide)
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1632:=zu 31 0 [30,27,63] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1654:=zu 31 1 [30,29,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1665:=zu 31 1 [29,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1743:=zu 33 0 [35,37,49] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1753:=zl 33 0 [32,35,37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2023:=zu 38 1 [39,36,34] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2856:=zu 55 0 [53,39,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3287:=zl 63 0 [62,61,59,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3335:=m.conC 9 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3451:=zb 13 0 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3515:=zb 19 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3522:=zb 20 3 (by decide)
  have Z3524:=zb 20 4 (by decide)
  have Z3525:=zb 20 5 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3546:=zb 23 1 (by decide)
  have Z3547:=zb 23 2 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3578:=zb 26 4 (by decide)
  have Z3581:=zb 27 0 (by decide)
  intro h8 h16 h26 h63 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u22 := (R u86 (m.sepC 21 (by decide)) 86)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u62 := (R u126 (m.sepC 61 (by decide)) 126)
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s34575 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 27 3 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z1001,(zp true [11,47,55] [] 0 0 (by decide)),Z1001,Z1001⟩,⟨Z1755,(zp true [31,41,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [6,23,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z187,(zb 53 5 (by decide)),Z187,Z187⟩,⟨Z1152,(R (zp true [13,47,55] [] 0 0 (by decide)) u78 78),Z1152,Z1152⟩,⟨Z2023,(zp false [6,39] [46] 0 1 (by decide)),Z2023,Z2023⟩,⟨(R (R Z2759 u22 22) u62 62),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R (R Z2759 u22 22) u62 62),(R (R Z2759 u22 22) u62 62)⟩⟩,⟨⟨Z459,(zp true [14,55] [16] 1 0 (by decide)),Z459,Z459⟩,⟨(R u26 Z1328 26),(zp true [19,28,47] [] 0 0 (by decide)),(R u26 Z1328 26),(R u26 Z1328 26)⟩,⟨bk43.1.2.2.1.1,(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z2946,(zp false [17,23,53] [] 0 0 (by decide)),Z2946,Z2946⟩⟩,⟨⟨Z724,(R (R (zp true [47,62] [32] 0 1 (by decide)) u63 63) u127 127),Z724,Z724⟩,⟨Z1516,(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1516,Z1516⟩,⟨bk45.2.2.1.1.1,(zp false [5,9,24] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3328,(zp false [20,30,57] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 33 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z1027,(R (zp true [13,19,31] [] 0 0 (by decide)) u78 78),Z1027,Z1027⟩,⟨Z1833,(R (R (zp true [35,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1833,Z1833⟩,⟨Z2647,(zp false [6,29,51] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨bk65.2.2.2.1.1,(m.conC 6 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1168,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1168,Z1168⟩,⟨Z2051,(zp false [17,29] [40] 1 0 (by decide)),Z2051,Z2051⟩,⟨Z2819,(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u92 92),Z2819,Z2819⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(R (R (R (zp true [22,62] [32] 0 1 (by decide)) u63 63) u87 87) u127 127),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1404,(R (R (R (zp true [19,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1404,Z1404⟩,⟨bk107.2.1.1.2.1.2,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R Z3047 u127 127),(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z809,(R (R (R (zp true [11,13,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),Z809,Z809⟩,⟨Z1575,(R (zp true [26,37,59] [] 0 0 (by decide)) u102 102),Z1575,Z1575⟩,⟨Z2476,(zp false [5,20,29] [] 0 0 (by decide)),Z2476,Z2476⟩,⟨Z3434,(R (zp false [23,27,57] [] 0 0 (by decide)) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u86 Z1076 86),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u87 87),(R u86 Z1076 86),(R u86 Z1076 86)⟩,⟨Z1876,(R (R (zp true [38,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1876,Z1876⟩,⟨Z2667,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z309 8),(R (zp true [13,14] [16] 1 0 (by decide)) u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1254,(zp true [14,31,47] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨Z2080,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2080,Z2080⟩,⟨(R u64 Z2849 64),(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R Z588 u16 16),(R (R (zp true [28,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u26 Z1425 26),(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [11,22,37] [] 0 0 (by decide)) u87 87) u102 102),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1621 u127 127),(zp true [28,31,55] [] 0 0 (by decide)),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,29,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3488,(zp false [23,54,57] [] 0 0 (by decide)),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 47 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u86 Z1134 86),(R (zp true [13,31,47] [] 0 0 (by decide)) u78 78),(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1949,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),Z1949,Z1949⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R u8 Z366 8),(R (zp true [13,55] [32] 0 1 (by decide)) u78 78),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u26 Z1312 26),(R (R (zp true [14,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2175,(R (zp false [3,6,27] [] 0 0 (by decide)) u92 92),Z2175,Z2175⟩,⟨Z2878,(zp false [17,18,20] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨bk45.1.1.1.2.1,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk45.1.1.1.2.1,bk45.1.1.1.2.1⟩,⟨Z1477,(R (R (R (zp true [22,35,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1477,Z1477⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,30,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R (R u126 Z3210 126) u128 128),(zp false [20,24,51] [] 0 0 (by decide)),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z984 u87 87),(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1659,(R (R (zp true [28,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1659,Z1659⟩,⟨bk49.1.2.2.1.2.2,(zp false [6,17,24] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3525,(zp false [24,51,57] [] 0 0 (by decide)),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 29 5 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1005,(R (zp true [13,14,26] [] 0 0 (by decide)) u78 78),Z1005,Z1005⟩,⟨(R Z1778 u102 102),(R (R (zp true [31,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨bk113.2.1.2.2.1,(zp false [6,24,29] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z191,(m.conC 3 (by decide)),Z191,Z191⟩,⟨Z1156,(R (R (R (zp true [13,55,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),Z1156,Z1156⟩,⟨Z2029,(zp false [9,24] [40] 1 0 (by decide)),Z2029,Z2029⟩,⟨(R u126 Z2771 126),(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u26 Z478 26),(zp true [19,26] [32] 0 1 (by decide)),(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1362,(zp true [19,31,41] [] 0 0 (by decide)),Z1362,Z1362⟩,⟨bk107.1.2.2.2.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R u126 Z2978 126),(zp false [17,24,29] [] 0 0 (by decide)),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R Z749 u16 16),(R (R (zp true [55,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u26 Z1520 26),(zp true [26,28,31] [] 0 0 (by decide)),(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨bk45.2.1.2.1.1,(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3351,(R (zp false [23,24,27] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 33 5 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R Z1036 u92 92),(R (zp true [13,19,47] [] 0 0 (by decide)) u78 78),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1853,(R (R (zp true [35,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1853,Z1853⟩,⟨Z2651,(zp false [6,30,54] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z247,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),Z247,Z247⟩,⟨(R u8 Z1209 8),(zp true [14,26,31] [] 0 0 (by decide)),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u8 Z2056 8),(zp false [18,29] [40] 1 0 (by decide)),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R (R Z2837 u87 87) u127 127),(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [26,41] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R Z1410 u92 92),(R (R (zp true [19,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,20,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3067,(zp false [17,29,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (zp true [11,14,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1583,(zp true [26,41,47] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨(R Z2485 u128 128),(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3451,(zp false [23,29,51] [] 0 0 (by decide)),Z3451,Z3451⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 38 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R u86 Z1122 86),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1881,(zp true [41,47,55] [] 0 0 (by decide)),Z1881,Z1881⟩,⟨Z2671,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),Z2671,Z2671⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [13,22] [32] 0 1 (by decide)) u78 78) u87 87),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1280,(zp true [14,35,41] [] 0 0 (by decide)),Z1280,Z1280⟩,⟨(R Z2096 u102 102),(zp false [29,53] [46] 0 1 (by decide)),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2853,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z2853,Z2853⟩⟩,⟨⟨Z592,(zp true [31,41] [32] 0 1 (by decide)),Z592,Z592⟩,⟨(R u26 Z1429 26),(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),(R u26 Z1429 26),(R u26 Z1429 26)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u86 Z922 86),(R (R (R (zp true [11,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1625,(R (R (zp true [28,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1625,Z1625⟩,⟨bk113.1.2.1.1.1,(zp false [5,33,39] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3495,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,(m.conC 10 (by decide)),Z141,Z141⟩,⟨(R u86 Z1138 86),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1959,(zp false [3,39] [40] 1 0 (by decide)),Z1959,Z1959⟩,⟨bk113.2.2.1.1.2.1,(zp false [9,24,51] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨(R u8 Z376 8),(R (R (R (zp true [13,62] [32] 0 0 (by decide)) u63 63) u78 78) u127 127),(R u8 Z376 8),(R u8 Z376 8)⟩,⟨(R u26 Z1316 26),(R (zp true [19,22,31] [] 0 0 (by decide)) u87 87),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2195,(zp false [3,6,54] [] 0 0 (by decide)),Z2195,Z2195⟩,⟨(R Z2887 u128 128),(zp false [17,18,29] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [37,62] [32] 0 1 (by decide)) u63 63) u102 102) u127 127),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1493,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u102 102),Z1493,Z1493⟩,⟨bk109.2.1.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨(R u64 Z3284 64),(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z989,(zp true [11,31,55] [] 0 0 (by decide)),Z989,Z989⟩,⟨(R (R Z1676 u92 92) u128 128),(zp true [31,35,41] [] 0 0 (by decide)),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨bk49.1.2.1.1.2.2,(zp false [6,17,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3555,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 30 5 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1009,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z1009,Z1009⟩,⟨(R Z1782 u102 102),(R (zp true [35,37,38] [] 0 0 (by decide)) u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,27,30] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 59 2 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1160,(zp true [14,19,35] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z2041,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),Z2041,Z2041⟩,⟨Z2787,(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z507 u78 78),(zp true [19,55] [16] 0 0 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1383,(R (R (zp true [19,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1383,Z1383⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,17,51] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨(R u126 Z2989 126),(zp false [17,24,51] [] 0 0 (by decide)),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z756,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z756,Z756⟩,⟨(R (R Z1543 u22 22) u62 62),(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),(R (R Z1543 u22 22) u62 62),(R (R Z1543 u22 22) u62 62)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3378,(zp false [23,24,54] [] 0 0 (by decide)),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 35 3 (by decide)),(zp false [39,53,54] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R Z1040 u92 92),(R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1862,(R (R (R (zp true [37,41,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1862,Z1862⟩,⟨Z2659,(zp false [6,51,53] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨(R u8 Z262 8),(zp true [11,31] [32] 0 1 (by decide)),(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1220 8),(zp true [14,28,31] [] 0 0 (by decide)),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2061,(zp false [23,29] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨Z2841,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z2841,Z2841⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u26 Z1415 26),(R (R (zp true [19,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R u26 Z1415 26),(R u26 Z1415 26)⟩,⟨bk43.2.1.2.2.2.2,(zp false [3,23,39] [] 0 0 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3092,(zp false [17,29,57] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(zp true [11,19,35] [] 0 0 (by decide)),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R Z1594 u63 63),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3456,(zp false [23,39,51] [] 0 0 (by decide)),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z88,(zb 41 3 (by decide)),Z88,Z88⟩,⟨(R u86 Z1126 86),(R (zp true [13,28,31] [] 0 0 (by decide)) u78 78),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1886,(R (R (zp true [41,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1886,Z1886⟩,⟨Z2675,(zp false [9,17,29] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨(R Z352 u87 87),(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1302 u90 90),(R (zp true [14,37,59] [] 0 0 (by decide)) u102 102),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R Z2100 u72 72),(zp false [3,5,9] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u64 Z2857 64),(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨Z609,(R (zp true [35,37] [32] 0 1 (by decide)) u102 102),Z609,Z609⟩,⟨Z1438,(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),Z1438,Z1438⟩,⟨bk45.1.2.2.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨(R u126 Z3201 126),(zp false [18,29,51] [] 0 0 (by decide)),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z941,(R (R (zp true [11,26,62] [] 0 0 (by decide)) u63 63) u127 127),Z941,Z941⟩,⟨(R u64 Z1634 64),(R (R (R (zp true [28,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.1.1.1,(R (zp false [6,9,15] [] 0 0 (by decide)) u16 16),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3501,(zp false [24,29,33] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),(zb 51 0 (by decide)),(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u86 Z1143 86),(R (R (zp true [13,37,47] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1967,(R (zp false [5,15] [46] 0 1 (by decide)) u16 16),Z1967,Z1967⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z406,(zp true [14,26] [32] 0 1 (by decide)),Z406,Z406⟩,⟨(R u26 Z1320 26),(R (zp true [19,22,55] [] 0 0 (by decide)) u87 87),(R u26 Z1320 26),(R u26 Z1320 26)⟩,⟨Z2202,(zp false [3,9,33] [] 0 0 (by decide)),Z2202,Z2202⟩,⟨(R Z2892 u128 128),(zp false [17,20,24] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [41,55] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1503,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z1503,Z1503⟩,⟨bk109.1.2.2.1.1,(zp false [5,6,20] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3317,(zp false [20,29,30] [] 0 0 (by decide)),Z3317,Z3317⟩⟩,⟨⟨Z993,(R (R (zp true [11,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z993,Z993⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [31,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3566,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 31 2 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1019,(R (R (R (zp true [13,14,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),Z1019,Z1019⟩,⟨bk107.1.1.2.2.1.2,(R (R (R (zp true [35,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2626,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 59 5 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1164,(zp true [14,19,59] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2047,(R (zp false [15,30] [46] 0 1 (by decide)) u16 16),Z2047,Z2047⟩,⟨(R Z2811 u63 63),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R Z2811 u63 63),(R Z2811 u63 63)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R (zp true [19,62] [32] 0 1 (by decide)) u63 63) u127 127),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1399,(zp true [19,35,55] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,18,30] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z772,(R (zp true [11,13,38] [] 0 0 (by decide)) u78 78),Z772,Z772⟩,⟨(R u126 (R u86 Z1560 86) 126),(R (R (zp true [26,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R u126 (R u86 Z1560 86) 126),(R u126 (R u86 Z1560 86) 126)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [5,17,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3395,(R (zp false [23,27,39] [] 0 0 (by decide)) u92 92),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z1064 u22 22),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1869,(R (zp true [37,55,59] [] 0 0 (by decide)) u102 102),Z1869,Z1869⟩,⟨Z2663,(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),Z2663,Z2663⟩⟩,⟨⟨(R u8 Z304 8),(zp true [11,41] [32] 0 1 (by decide)),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u86 Z1240 86),(zp true [14,28,59] [] 0 0 (by decide)),(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨(R u8 Z2065 8),(zp false [24,29] [40] 1 0 (by decide)),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u64 Z2845 64),(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z565,(zp true [28,47] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1419,(R (zp true [22,26,47] [] 0 0 (by decide)) u87 87),Z1419,Z1419⟩,⟨bk43.2.2.1.1.1,(zp false [3,24,29] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3102 u92 92),(zp false [18,20,29] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,19,55] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1604,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1604,Z1604⟩,⟨bk113.1.1.1.2.1,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3463,(zp false [23,51,53] [] 0 0 (by decide)),Z3463,Z3463⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 44 1 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u86 Z1130 86),(R (zp true [13,31,35] [] 0 0 (by decide)) u78 78),(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [55,59,62] [] 0 0 (by decide)) u63 63) u127 127),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2679,(zp false [9,18,29] [] 0 0 (by decide)),Z2679,Z2679⟩⟩,⟨⟨(R u8 Z359 8),(R (zp true [13,41] [16] 1 0 (by decide)) u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u26 Z1308 26),(zp true [14,41,47] [] 0 0 (by decide)),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [3,5,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2867,(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),Z2867,Z2867⟩⟩,⟨⟨(R Z616 u92 92),(zp true [35,55] [32] 0 1 (by decide)),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1470,(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),Z1470,Z1470⟩,⟨bk45.1.2.1.2.1,(zp false [3,29,54] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨(R (R u126 Z3206 126) u128 128),(R (zp false [20,23,27] [] 0 0 (by decide)) u92 92),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨Z960,(zp true [11,28,47] [] 0 0 (by decide)),Z960,Z960⟩,⟨(R u64 Z1643 64),(zp true [28,41,59] [] 0 0 (by decide)),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.2.2.1.1,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3519,(zp false [24,29,57] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z175,(zb 53 0 (by decide)),Z175,Z175⟩,⟨(R u86 Z1147 86),(R (R (R (zp true [13,38,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z2017,(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),Z2017,Z2017⟩,⟨Z2734,(zp false [9,29,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,41] [16] 1 0 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u26 Z1324 26),(R (R (zp true [19,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,23,24] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R Z693 u16 16),(R (R (zp true [41,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1510,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z1510,Z1510⟩,⟨bk109.2.1.2.1.1,(zp false [5,6,51] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3321,(zp false [20,29,53] [] 0 0 (by decide)),Z3321,Z3321⟩⟩,⟨⟨Z997,(R (R (zp true [11,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z997,Z997⟩,⟨Z1743,(R (R (R (zp true [31,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1743,Z1743⟩,⟨bk113.2.1.1.1.1,(zp false [6,20,51] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3574,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 28 0 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z1002,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1002,Z1002⟩,⟨Z1756,(R (R (zp true [31,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1756,Z1756⟩,⟨bk49.2.1.1.2.2.2,(zp false [6,23,29] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z188 u72 72),(zb 54 0 (by decide)),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1153,(R (zp true [13,47,59] [] 0 0 (by decide)) u78 78),Z1153,Z1153⟩,⟨Z2025,(zp false [6,54] [40] 1 0 (by decide)),Z2025,Z2025⟩,⟨(R (R Z2760 u22 22) u62 62),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z2760 u22 22) u62 62),(R (R Z2760 u22 22) u62 62)⟩⟩,⟨⟨(R u26 Z471 26),(zp true [14,55] [32] 0 1 (by decide)),(R u26 Z471 26),(R u26 Z471 26)⟩,⟨(R u26 Z1330 26),(R (R (zp true [19,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R u26 Z1330 26),(R u26 Z1330 26)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [3,15,51] [] 0 0 (by decide)) u16 16),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨(R u26 Z2962 26),(zp false [17,23,54] [] 0 0 (by decide)),(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R Z746 u16 16),(R (R (zp true [55,62] [16] 0 0 (by decide)) u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1517,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z1517,Z1517⟩,⟨bk45.2.1.2.2.2.2,(zp false [5,9,29] [] 0 0 (by decide)),bk45.2.1.2.2.2.2,bk45.2.1.2.2.2.2⟩,⟨Z3335,(zp false [20,51,53] [] 0 0 (by decide)),Z3335,Z3335⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 33 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z1028,(R (zp true [13,19,35] [] 0 0 (by decide)) u78 78),Z1028,Z1028⟩,⟨Z1837,(zp true [35,47,55] [] 0 0 (by decide)),Z1837,Z1837⟩,⟨Z2648,(zp false [6,29,53] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 63 0 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1201,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),Z1201,Z1201⟩,⟨(R u8 Z2053 8),(zp false [17,30] [46] 0 1 (by decide)),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R Z2834 u127 127),(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,31] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨(R Z1407 u92 92),(zp true [19,38,41] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2241 107),(zp false [3,20,29] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3052,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨Z810,(zp true [11,14,19] [] 0 0 (by decide)),Z810,Z810⟩,⟨Z1577,(R (R (R (zp true [26,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1577,Z1577⟩,⟨Z2479,(zp false [5,20,39] [] 0 0 (by decide)),Z2479,Z2479⟩,⟨Z3436,(zp false [23,29,30] [] 0 0 (by decide)),Z3436,Z3436⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 38 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R u86 Z1077 86),(R (R (R (R (zp true [13,22,62] [] 0 0 (by decide)) u63 63) u78 78) u87 87) u127 127),(R u86 Z1077 86),(R u86 Z1077 86)⟩,⟨Z1877,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1877,Z1877⟩,⟨Z2668,(R (zp false [9,15,33] [] 0 0 (by decide)) u16 16),Z2668,Z2668⟩⟩,⟨⟨(R u8 Z310 8),(R (zp true [13,14] [32] 0 1 (by decide)) u78 78),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u26 Z1255 26),(zp true [14,31,55] [] 0 0 (by decide)),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2081,(zp false [29,51] [40] 1 0 (by decide)),Z2081,Z2081⟩,⟨Z2850,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u92 92),Z2850,Z2850⟩⟩,⟨⟨Z589,(R (R (zp true [28,62] [32] 0 1 (by decide)) u63 63) u127 127),Z589,Z589⟩,⟨(R u26 Z1426 26),(R (R (zp true [22,28,37] [] 0 0 (by decide)) u87 87) u102 102),(R u26 Z1426 26),(R u26 Z1426 26)⟩,⟨bk107.2.1.2.2.2.1,(R (zp false [3,27,33] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u126 bk109.2.2.2.1.2.1 126),(zp false [18,24,30] [] 0 0 (by decide)),(R u126 bk109.2.2.2.1.2.1 126),(R u126 bk109.2.2.2.1.2.1 126)⟩⟩,⟨⟨Z883,(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),Z883,Z883⟩,⟨(R (R Z1622 u87 87) u127 127),(R (R (zp true [28,31,62] [] 0 0 (by decide)) u63 63) u127 127),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨bk113.1.1.2.2.1,(zp false [5,29,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3489,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u86 Z1135 86),(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),(R u86 Z1135 86),(R u86 Z1135 86)⟩,⟨Z1950,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1950,Z1950⟩,⟨bk49.2.2.1.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z369 8),(R (zp true [13,59] [32] 0 1 (by decide)) u78 78),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u26 Z1313 26),(zp true [14,55,59] [] 0 0 (by decide)),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2176,(zp false [3,6,29] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨Z2879,(zp false [17,18,23] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨bk45.1.1.1.1.2.2,(R (zp true [37,47] [32] 0 1 (by decide)) u102 102),bk45.1.1.1.1.2.2,bk45.1.1.1.1.2.2⟩,⟨Z1487,(R (R (zp true [22,37,38] [] 0 0 (by decide)) u87 87) u102 102),Z1487,Z1487⟩,⟨bk109.1.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u64 Z3281 64),(zp false [20,24,53] [] 0 0 (by decide)),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R Z985 u87 87),(zp true [11,31,38] [] 0 0 (by decide)),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1665,(R (R (zp true [28,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1665,Z1665⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [6,17,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3545,(zp false [24,53,57] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 30 1 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨Z1006,(R (zp true [13,14,28] [] 0 0 (by decide)) u78 78),Z1006,Z1006⟩,⟨(R Z1779 u102 102),(zp true [31,55,59] [] 0 0 (by decide)),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨bk113.2.1.2.1.2.1,(zp false [6,24,53] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨(R Z192 u72 72),(zb 54 5 (by decide)),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1157,(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),Z1157,Z1157⟩,⟨Z2032,(R (zp false [9,27] [40] 1 0 (by decide)) u92 92),Z2032,Z2032⟩,⟨(R u86 Z2773 86),(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨Z489,(zp true [19,31] [32] 0 1 (by decide)),Z489,Z489⟩,⟨Z1365,(zp true [19,31,47] [] 0 0 (by decide)),Z1365,Z1365⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R u126 Z2983 126),(zp false [17,24,30] [] 0 0 (by decide)),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨Z750,(R (R (zp true [59,62] [32] 0 1 (by decide)) u63 63) u127 127),Z750,Z750⟩,⟨Z1522,(zp true [26,28,47] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk109.2.2.1.1.1,(R (zp false [5,15,24] [] 0 0 (by decide)) u16 16),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3357,(zp false [23,24,29] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 35 0 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R Z1037 u92 92),(R (zp true [13,19,55] [] 0 0 (by decide)) u78 78),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1856,(R (zp true [37,38,55] [] 0 0 (by decide)) u102 102),Z1856,Z1856⟩,⟨Z2652,(zp false [6,33,39] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R u8 Z249 8),(zp true [11,14] [32] 0 1 (by decide)),(R u8 Z249 8),(R u8 Z249 8)⟩,⟨Z1210,(zp true [14,26,47] [] 0 0 (by decide)),Z1210,Z1210⟩,⟨(R u8 Z2058 8),(zp false [20,39] [46] 0 1 (by decide)),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R (R Z2838 u87 87) u127 127),(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [26,47] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R Z1411 u92 92),(zp true [19,47,55] [] 0 0 (by decide)),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.2.2.1.1,(R (zp false [3,23,27] [] 0 0 (by decide)) u92 92),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u64 Z3070 64),(zp false [17,29,51] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (zp true [11,19,22] [] 0 0 (by decide)) u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1584,(zp true [26,41,59] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨(R Z2486 u128 128),(zp false [5,24,57] [] 0 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3452,(zp false [23,29,53] [] 0 0 (by decide)),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R u86 Z1123 86),(R (zp true [13,26,47] [] 0 0 (by decide)) u78 78),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1882,(zp true [41,47,59] [] 0 0 (by decide)),Z1882,Z1882⟩,⟨Z2672,(zp false [9,17,23] [] 0 0 (by decide)),Z2672,Z2672⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (zp true [13,26] [16] 1 0 (by decide)) u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1292,(zp true [14,35,55] [] 0 0 (by decide)),Z1292,Z1292⟩,⟨(R (R Z2097 u72 72) u102 102),(zp false [29,54] [40] 1 0 (by decide)),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨(R u64 Z2854 64),(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z596,(zp true [31,55] [32] 0 1 (by decide)),Z596,Z596⟩,⟨Z1430,(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),Z1430,Z1430⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,27,54] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk109.2.2.1.2.1,(zp false [18,29,30] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u86 Z928 86),(zp true [11,26,31] [] 0 0 (by decide)),(R u86 Z928 86),(R u86 Z928 86)⟩,⟨(R u64 Z1629 64),(R (zp true [28,37,47] [] 0 0 (by decide)) u102 102),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.1.2.2.2.2,(zp false [5,39,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3496,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),(zb 47 5 (by decide)),(R u8 Z148 8),(R u8 Z148 8)⟩,⟨(R u86 Z1139 86),(R (zp true [13,35,59] [] 0 0 (by decide)) u78 78),(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1961,(zp false [3,39] [46] 0 1 (by decide)),Z1961,Z1961⟩,⟨bk113.2.2.1.1.1,(zp false [9,24,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R (R (zp true [13,62] [32] 0 1 (by decide)) u63 63) u78 78) u127 127),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u26 Z1317 26),(R (R (zp true [19,22,37] [] 0 0 (by decide)) u87 87) u102 102),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2197,(R (zp false [3,9,15] [] 0 0 (by decide)) u16 16),Z2197,Z2197⟩,⟨(R Z2888 u128 128),(zp false [17,18,30] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [38,47] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1495,(R (R (R (R (zp true [22,37,62] [] 0 0 (by decide)) u63 63) u87 87) u102 102) u127 127),Z1495,Z1495⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R u64 (R (R Z3286 u62 62) u63 63) 64),(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),(R u64 (R (R Z3286 u62 62) u63 63) 64),(R u64 (R (R Z3286 u62 62) u63 63) 64)⟩⟩,⟨⟨Z990,(zp true [11,31,59] [] 0 0 (by decide)),Z990,Z990⟩,⟨(R (R Z1677 u92 92) u128 128),(zp true [31,35,47] [] 0 0 (by decide)),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨bk113.1.2.2.1.1,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3557,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(m.conC 5 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1015,(R (zp true [13,14,47] [] 0 0 (by decide)) u78 78),Z1015,Z1015⟩,⟨Z1784,(R (zp true [35,37,47] [] 0 0 (by decide)) u102 102),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 8 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1161,(zp true [14,19,41] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2043,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),Z2043,Z2043⟩,⟨Z2797,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z2797,Z2797⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(zp true [19,55] [16] 1 0 (by decide)),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1385,(R (zp true [19,35,37] [] 0 0 (by decide)) u102 102),Z1385,Z1385⟩,⟨bk107.1.2.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨(R Z2996 u90 90),(zp false [17,24,53] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨Z758,(R (zp true [11,13,28] [] 0 0 (by decide)) u78 78),Z758,Z758⟩,⟨(R u86 Z1547 86),(zp true [26,31,41] [] 0 0 (by decide)),(R u86 Z1547 86),(R u86 Z1547 86)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [5,15,39] [] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3392,(zp false [23,24,57] [] 0 0 (by decide)),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 35 5 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R Z1041 u92 92),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1863,(R (zp true [37,47,55] [] 0 0 (by decide)) u102 102),Z1863,Z1863⟩,⟨Z2660,(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),Z2660,Z2660⟩⟩,⟨⟨(R Z272 u22 22),(zp true [11,35] [32] 0 1 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u8 Z1221 8),(zp true [14,28,41] [] 0 0 (by decide)),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u8 Z2062 8),(zp false [23,51] [40] 1 0 (by decide)),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u64 Z2842 64),(R (zp false [15,24,39] [] 0 0 (by decide)) u16 16),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,35] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u26 Z1416 26),(R (R (zp true [19,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u26 Z1416 26),(R u26 Z1416 26)⟩,⟨bk43.2.1.2.2.1.2,(zp false [3,23,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨(R Z3099 u128 128),(zp false [17,39,51] [] 0 0 (by decide)),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R Z1598 u63 63),(R (R (zp true [26,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1598 u63 63),(R Z1598 u63 63)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3458,(zp false [23,39,53] [] 0 0 (by decide)),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 4 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R u86 Z1127 86),(R (zp true [13,28,47] [] 0 0 (by decide)) u78 78),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1887,(zp true [47,55,59] [] 0 0 (by decide)),Z1887,Z1887⟩,⟨Z2676,(zp false [9,17,30] [] 0 0 (by decide)),Z2676,Z2676⟩⟩,⟨⟨(R u8 Z354 8),(R (zp true [13,35] [32] 0 1 (by decide)) u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R Z1304 u90 90),(R (R (R (zp true [14,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R (R Z2101 u72 72) u102 102),(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R u64 Z2858 64),(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z612 u92 92),(zp true [35,38] [32] 0 1 (by decide)),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1466,(R (zp true [22,31,41] [] 0 0 (by decide)) u87 87),Z1466,Z1466⟩,⟨bk45.2.1.1.1.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨(R u126 Z3202 126),(zp false [18,29,53] [] 0 0 (by decide)),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z957,(zp true [11,28,31] [] 0 0 (by decide)),Z957,Z957⟩,⟨Z1636,(zp true [28,38,41] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨(R u113 Z2521 113),(zp false [6,9,30] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3506,(zp false [24,29,39] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(zb 51 1 (by decide)),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u86 Z1144 86),(R (R (zp true [13,37,55] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1969,(zp false [5,29] [40] 0 0 (by decide)),Z1969,Z1969⟩,⟨bk113.2.1.2.2.2.2,(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u26 Z1321 26),(R (zp true [19,22,59] [] 0 0 (by decide)) u87 87),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨Z2203,(zp false [3,9,39] [] 0 0 (by decide)),Z2203,Z2203⟩,⟨Z2893,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2893,Z2893⟩⟩,⟨⟨(R Z665 u78 78),(R (R (zp true [41,62] [16] 0 0 (by decide)) u63 63) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1506,(R (R (R (zp true [22,38,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1506,Z1506⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3318,(zp false [20,29,33] [] 0 0 (by decide)),Z3318,Z3318⟩⟩,⟨⟨Z994,(R (zp true [11,37,59] [] 0 0 (by decide)) u102 102),Z994,Z994⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [31,37,47] [] 0 0 (by decide)) u102 102),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.2.2.1,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3569,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 31 3 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z1021,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u87 87),Z1021,Z1021⟩,⟨bk107.1.1.2.2.1.1,(zp true [35,38,41] [] 0 0 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2628,(zp false [6,29,30] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1165,(R (R (zp true [14,19,62] [] 0 0 (by decide)) u63 63) u127 127),Z1165,Z1165⟩,⟨Z2048,(zp false [17,23] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R Z2812 u63 63),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R Z2812 u63 63),(R Z2812 u63 63)⟩⟩,⟨⟨Z512,(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),Z512,Z512⟩,⟨Z1400,(R (R (zp true [19,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1400,Z1400⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.2.1.2.1,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z773,(R (zp true [11,13,41] [] 0 0 (by decide)) u78 78),Z773,Z773⟩,⟨Z1572,(zp true [26,35,59] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,17,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3399,(R (zp false [23,27,51] [] 0 0 (by decide)) u92 92),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 37 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z1065 u22 22),(R (R (zp true [13,22,41] [] 0 0 (by decide)) u78 78) u87 87),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1873,(R (R (R (zp true [37,55,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1873,Z1873⟩,⟨Z2664,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u8 Z306 8),(zp true [11,47] [32] 0 1 (by decide)),(R u8 Z306 8),(R u8 Z306 8)⟩,⟨(R u86 Z1242 86),(R (R (zp true [14,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨(R u8 Z2067 8),(zp false [24,30] [46] 0 1 (by decide)),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2846,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u92 92),Z2846,Z2846⟩⟩,⟨⟨Z579,(zp true [28,59] [16] 1 0 (by decide)),Z579,Z579⟩,⟨Z1421,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1421,Z1421⟩,⟨bk107.2.1.2.1.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R (R Z3103 u92 92) u128 128),(R (zp false [18,23,27] [] 0 0 (by decide)) u92 92),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,19,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1610,(zp true [28,31,38] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3464,(zp false [23,51,54] [] 0 0 (by decide)),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 44 5 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u86 Z1131 86),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨bk109.1.1.2.2.2.2,(zp false [3,5] [40] 0 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2680,(zp false [9,23,24] [] 0 0 (by decide)),Z2680,Z2680⟩⟩,⟨⟨(R u8 Z360 8),(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u26 Z1309 26),(zp true [14,41,59] [] 0 0 (by decide)),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [3,6,9] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2872,(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z617 u92 92),(R (R (zp true [35,62] [32] 0 1 (by decide)) u63 63) u127 127),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1471,(R (R (R (zp true [22,31,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1471,Z1471⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,30,33] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨(R (R u126 Z3207 126) u128 128),(zp false [20,23,29] [] 0 0 (by decide)),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z971,(zp true [11,28,59] [] 0 0 (by decide)),Z971,Z971⟩,⟨(R Z1646 u16 16),(R (R (zp true [28,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3521,(zp false [24,30,53] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z176,(zb 53 1 (by decide)),Z176,Z176⟩,⟨Z1149,(R (zp true [13,41,47] [] 0 0 (by decide)) u78 78),Z1149,Z1149⟩,⟨Z2018,(R (zp false [6,27] [40] 1 0 (by decide)) u92 92),Z2018,Z2018⟩,⟨(R (R Z2756 u22 22) u62 62),(zp false [9,29,53] [] 0 0 (by decide)),(R (R Z2756 u22 22) u62 62),(R (R Z2756 u22 22) u62 62)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R u26 Z1325 26),(zp true [19,28,31] [] 0 0 (by decide)),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨bk43.2.1.1.1.1,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u92 92),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk113.2.2.2.2.1.2,(R (zp false [17,23,27] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R Z694 u16 16),(zp true [47,55] [32] 0 1 (by decide)),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1513,(R (R (R (zp true [22,41,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1513,Z1513⟩,⟨(R u109 Z2328 109),(zp false [5,6,54] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3322,(zp false [20,29,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩,⟨⟨Z998,(zp true [11,41,47] [] 0 0 (by decide)),Z998,Z998⟩,⟨Z1744,(zp true [31,38,59] [] 0 0 (by decide)),Z1744,Z1744⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,20,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3575,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 28 1 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1003,(R (R (zp true [11,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1003,Z1003⟩,⟨Z1771,(zp true [31,47,55] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,23,39] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z189 u72 72),(zb 54 1 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1154,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),Z1154,Z1154⟩,⟨Z2026,(R (zp false [9,15] [40] 1 0 (by decide)) u16 16),Z2026,Z2026⟩,⟨(R u126 Z2762 126),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨Z472,(R (R (zp true [14,62] [16] 1 0 (by decide)) u63 63) u127 127),Z472,Z472⟩,⟨(R u26 Z1333 26),(zp true [19,31,35] [] 0 0 (by decide)),(R u26 Z1333 26),(R u26 Z1333 26)⟩,⟨bk43.1.2.1.2.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R u26 Z2966 26),(zp false [17,23,57] [] 0 0 (by decide)),(R u26 Z2966 26),(R u26 Z2966 26)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (zp true [55,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1518,(R (R (R (zp true [22,55,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1518,Z1518⟩,⟨bk45.2.1.2.2.1,(zp false [5,9,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3337,(zp false [20,51,57] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 33 2 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1031,(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u102 102),Z1031,Z1031⟩,⟨Z1849,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1849,Z1849⟩,⟨Z2649,(zp false [6,29,54] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 63 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1206,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1206,Z1206⟩,⟨Z2054,(zp false [17,51] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨(R (R Z2835 u87 87) u127 127),(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [26,35] [32] 0 1 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1408 u92 92),(zp true [19,41,47] [] 0 0 (by decide)),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2242,(zp false [3,20,30] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 Z3063 64),(zp false [17,29,30] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z813,(zp true [11,14,26] [] 0 0 (by decide)),Z813,Z813⟩,⟨Z1578,(zp true [26,38,59] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨(R Z2482 u128 128),(R (zp false [5,23,27] [] 0 0 (by decide)) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3437,(zp false [23,29,33] [] 0 0 (by decide)),Z3437,Z3437⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 38 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R u86 Z1078 86),(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),(R u86 Z1078 86),(R u86 Z1078 86)⟩,⟨Z1879,(R (R (zp true [38,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1879,Z1879⟩,⟨Z2669,(R (zp false [9,15,51] [] 0 0 (by decide)) u16 16),Z2669,Z2669⟩⟩,⟨⟨Z320,(R (zp true [13,19] [32] 0 1 (by decide)) u78 78),Z320,Z320⟩,⟨(R u26 Z1260 26),(zp true [14,31,59] [] 0 0 (by decide)),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2083,(zp false [29,51] [46] 0 1 (by decide)),Z2083,Z2083⟩,⟨(R u64 Z2851 64),(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z590 u16 16),(zp true [31,35] [32] 0 1 (by decide)),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u26 Z1427 26),(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨bk107.2.1.2.2.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u126 bk109.2.2.2.1.1 126),(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.2.1.1 126),(R u126 bk109.2.2.2.1.1 126)⟩⟩,⟨⟨(R Z906 u22 22),(R (zp true [11,22,55] [] 0 0 (by decide)) u87 87),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R (R Z1623 u87 87) u127 127),(zp true [28,35,38] [] 0 0 (by decide)),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3491,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 47 3 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u86 Z1136 86),(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),(R u86 Z1136 86),(R u86 Z1136 86)⟩,⟨Z1955,(zp false [3,29] [40] 1 0 (by decide)),Z1955,Z1955⟩,⟨bk113.2.2.1.2.1,(zp false [9,24,30] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R u8 Z372 8),(R (R (R (zp true [13,62] [16] 0 0 (by decide)) u63 63) u78 78) u127 127),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u26 Z1314 26),(R (R (zp true [14,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2177,(zp false [3,6,30] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨Z2882,(zp false [17,18,24] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [37,62] [16] 0 0 (by decide)) u63 63) u102 102) u127 127),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1488,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u87 87) u102 102),Z1488,Z1488⟩,⟨bk109.2.1.1.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u64 Z3282 64),(zp false [20,24,57] [] 0 0 (by decide)),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z986,(zp true [11,31,41] [] 0 0 (by decide)),Z986,Z986⟩,⟨(R (R Z1673 u92 92) u128 128),(R (zp true [31,35,37] [] 0 0 (by decide)) u102 102),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨bk49.1.2.2.2.2.2,(zp false [6,17,29] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3546,(zp false [24,54,57] [] 0 0 (by decide)),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 30 2 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1007,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1007,Z1007⟩,⟨(R Z1780 u102 102),(R (R (zp true [31,55,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨bk113.2.1.2.1.1,(zp false [6,24,57] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R Z193 u72 72),(m.conC 9 (by decide)),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1158,(R (zp true [14,19,22] [] 0 0 (by decide)) u87 87),Z1158,Z1158⟩,⟨Z2035,(zp false [9,29] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨(R u126 (R u86 Z2775 86) 126),(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),(R u126 (R u86 Z2775 86) 126),(R u126 (R u86 Z2775 86) 126)⟩⟩,⟨⟨Z500,(zp true [19,35] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1381,(zp true [19,31,55] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨bk107.1.2.2.2.1.2,(zp false [3,17,29] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R u126 Z2984 126),(zp false [17,24,33] [] 0 0 (by decide)),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨Z752,(R (zp true [11,13,14] [] 0 0 (by decide)) u78 78),Z752,Z752⟩,⟨(R u26 Z1525 26),(zp true [26,28,59] [] 0 0 (by decide)),(R u26 Z1525 26),(R u26 Z1525 26)⟩,⟨(R u126 bk109.2.2.1.1.2 126),(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u92 92),(R u126 bk109.2.2.1.1.2 126),(R u126 bk109.2.2.1.1.2 126)⟩,⟨Z3372,(zp false [23,24,39] [] 0 0 (by decide)),Z3372,Z3372⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 35 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1038,(R (R (R (zp true [13,19,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),Z1038,Z1038⟩,⟨Z1858,(R (zp true [37,38,59] [] 0 0 (by decide)) u102 102),Z1858,Z1858⟩,⟨Z2653,(zp false [6,39,53] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨(R u8 Z251 8),(zp true [11,26] [32] 0 1 (by decide)),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u8 Z1211 8),(zp true [14,26,59] [] 0 0 (by decide)),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u8 Z2059 8),(R (zp false [23,27] [40] 1 0 (by decide)) u92 92),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R (R Z2839 u87 87) u127 127),(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u92 92),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (zp true [26,62] [16] 1 0 (by decide)) u63 63) u127 127),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1412,(R (R (zp true [19,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1412,Z1412⟩,⟨bk43.2.1.2.1.1,(zp false [3,23,29] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z3076,(zp false [17,29,53] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z826 u78 78),(zp true [11,19,26] [] 0 0 (by decide)),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1586,(R (R (zp true [26,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1586,Z1586⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3454,(zp false [23,29,54] [] 0 0 (by decide)),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 1 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R u86 Z1124 86),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1884,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1884,Z1884⟩,⟨Z2673,(zp false [9,17,24] [] 0 0 (by decide)),Z2673,Z2673⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (zp true [13,26] [32] 0 1 (by decide)) u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1293,(zp true [14,35,59] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨(R (R Z2098 u72 72) u102 102),(zp false [39,54] [46] 0 1 (by decide)),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨(R u64 Z2855 64),(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨Z602,(R (R (zp true [31,62] [16] 1 0 (by decide)) u63 63) u127 127),Z602,Z602⟩,⟨Z1432,(R (R (R (zp true [22,28,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1432,Z1432⟩,⟨bk107.2.2.1.1.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨(R u126 Z3189 126),(zp false [18,29,33] [] 0 0 (by decide)),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R Z933 u90 90),(zp true [11,26,47] [] 0 0 (by decide)),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1630,(R (zp true [28,37,55] [] 0 0 (by decide)) u102 102),Z1630,Z1630⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,39,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3498,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),(zb 48 0 (by decide)),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u86 Z1140 86),(R (R (R (zp true [13,35,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1962,(zp false [3,54] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨bk113.2.2.2.1.1,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u26 Z1318 26),(R (zp true [19,22,41] [] 0 0 (by decide)) u87 87),(R u26 Z1318 26),(R u26 Z1318 26)⟩,⟨Z2200,(R (zp false [3,9,27] [] 0 0 (by decide)) u92 92),Z2200,Z2200⟩,⟨(R Z2890 u128 128),(zp false [17,18,39] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [38,62] [32] 0 1 (by decide)) u63 63) u127 127),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1497,(R (zp true [22,38,41] [] 0 0 (by decide)) u87 87),Z1497,Z1497⟩,⟨bk109.2.1.1.1.2,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R u64 (R (R Z3287 u62 62) u63 63) 64),(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),(R u64 (R (R Z3287 u62 62) u63 63) 64),(R u64 (R (R Z3287 u62 62) u63 63) 64)⟩⟩,⟨⟨Z991,(R (R (zp true [11,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z991,Z991⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [31,35,55] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3563,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 31 0 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1016,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1016,Z1016⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [35,37,55] [] 0 0 (by decide)) u102 102),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 59 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1162,(zp true [14,19,47] [] 0 0 (by decide)),Z1162,Z1162⟩,⟨Z2044,(R (R (zp false [15,27] [40] 1 0 (by decide)) u16 16) u92 92),Z2044,Z2044⟩,⟨(R Z2809 u63 63),(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u92 92),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R Z509 u90 90),(zp true [19,55] [32] 0 0 (by decide)),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1397,(zp true [19,35,41] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z764,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨(R u126 Z1549 126),(zp true [26,31,47] [] 0 0 (by decide)),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [5,17,24] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3393,(R (zp false [23,27,29] [] 0 0 (by decide)) u92 92),Z3393,Z3393⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 37 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1042,(R (R (zp true [13,22,35] [] 0 0 (by decide)) u78 78) u87 87),Z1042,Z1042⟩,⟨Z1864,(R (zp true [37,47,59] [] 0 0 (by decide)) u102 102),Z1864,Z1864⟩,⟨Z2661,(R (zp false [9,15,18] [] 0 0 (by decide)) u16 16),Z2661,Z2661⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R Z1223 u22 22),(zp true [14,28,47] [] 0 0 (by decide)),(R Z1223 u22 22),(R Z1223 u22 22)⟩,⟨Z2063,(zp false [23,51] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨Z2843,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z2843,Z2843⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u26 Z1417 26),(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),(R u26 Z1417 26),(R u26 Z1417 26)⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,23,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R (R Z3100 u92 92) u128 128),(zp false [17,39,57] [] 0 0 (by decide)),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,19,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1599,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1599,Z1599⟩,⟨bk49.1.1.2.1.1,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,⟨Z3460,(zp false [23,39,54] [] 0 0 (by decide)),Z3460,Z3460⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 41 5 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R u86 Z1128 86),(R (zp true [13,28,59] [] 0 0 (by decide)) u78 78),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1888,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1888,Z1888⟩,⟨Z2677,(zp false [9,17,39] [] 0 0 (by decide)),Z2677,Z2677⟩⟩,⟨⟨(R u8 Z356 8),(R (R (zp true [13,37] [16] 1 0 (by decide)) u78 78) u102 102),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R Z1305 u90 90),(zp true [14,38,41] [] 0 0 (by decide)),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2859,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z2859,Z2859⟩⟩,⟨⟨(R Z614 u92 92),(zp true [35,41] [32] 0 1 (by decide)),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1467,(R (zp true [22,31,47] [] 0 0 (by decide)) u87 87),Z1467,Z1467⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨(R u126 Z3203 126),(zp false [18,29,54] [] 0 0 (by decide)),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z958,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z958,Z958⟩,⟨(R u64 Z1638 64),(R (R (zp true [28,38,62] [] 0 0 (by decide)) u63 63) u127 127),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨Z2522,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2522,Z2522⟩,⟨Z3515,(zp false [24,29,51] [] 0 0 (by decide)),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z161,(zb 51 2 (by decide)),Z161,Z161⟩,⟨(R u86 Z1145 86),(R (R (zp true [13,37,59] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1996,(zp false [5,29] [46] 0 0 (by decide)),Z1996,Z1996⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,29,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨(R u26 Z1322 26),(R (R (R (zp true [19,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨Z2204,(zp false [3,9,51] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,20,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z688,(R (R (zp true [41,62] [16] 1 0 (by decide)) u63 63) u127 127),Z688,Z688⟩,⟨Z1507,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),Z1507,Z1507⟩,⟨bk109.1.2.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3319,(zp false [20,29,39] [] 0 0 (by decide)),Z3319,Z3319⟩⟩,⟨⟨Z995,(R (R (R (zp true [11,37,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z995,Z995⟩,⟨Z1731,(R (zp true [31,37,55] [] 0 0 (by decide)) u102 102),Z1731,Z1731⟩,⟨bk113.1.2.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3570,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 31 4 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z1022,(R (zp true [13,19,26] [] 0 0 (by decide)) u78 78),Z1022,Z1022⟩,⟨bk107.1.1.2.2.2.2,(zp true [35,38,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨Z2645,(zp false [6,29,33] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(m.conC 1 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1166,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1166,Z1166⟩,⟨Z2049,(zp false [17,24] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R Z2813 u63 63),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨bk43.1.1.1.2.1.1,(R (zp true [22,41] [32] 0 1 (by decide)) u87 87),bk43.1.1.1.2.1.1,bk43.1.1.1.2.1.1⟩,⟨Z1401,(R (zp true [19,37,47] [] 0 0 (by decide)) u102 102),Z1401,Z1401⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,18,51] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z775,(R (zp true [11,13,47] [] 0 0 (by decide)) u78 78),Z775,Z775⟩,⟨Z1573,(R (R (zp true [26,35,62] [] 0 0 (by decide)) u63 63) u127 127),Z1573,Z1573⟩,⟨Z2435,(zp false [5,18,29] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3432,(R (zp false [23,27,53] [] 0 0 (by decide)) u92 92),Z3432,Z3432⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1067 u22 22),(R (R (zp true [13,22,47] [] 0 0 (by decide)) u78 78) u87 87),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1874,(R (R (R (zp true [37,59,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1874,Z1874⟩,⟨Z2665,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u92 92),Z2665,Z2665⟩⟩,⟨⟨(R u8 Z307 8),(zp true [11,55] [32] 0 1 (by decide)),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨Z1245,(zp true [14,31,38] [] 0 0 (by decide)),Z1245,Z1245⟩,⟨(R u8 Z2068 8),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2847,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u92 92),Z2847,Z2847⟩⟩,⟨⟨(R Z586 u16 16),(zp true [28,59] [32] 0 1 (by decide)),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1423,(R (R (R (zp true [22,26,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1423,Z1423⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R Z3104 u92 92) u128 128),(zp false [18,23,29] [] 0 0 (by decide)),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [11,19,62] [] 0 0 (by decide)) u63 63) u127 127),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R Z1619 u87 87),(zp true [28,31,41] [] 0 0 (by decide)),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨bk113.1.1.1.2.2.2,(zp false [5,29,30] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3465,(zp false [23,53,54] [] 0 0 (by decide)),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(m.conC 4 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u86 Z1132 86),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨bk109.1.2.1.1.1,(zp false [3,23] [40] 1 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2681,(R (zp false [9,23,27] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u8 Z363 8),(R (zp true [13,47] [16] 1 0 (by decide)) u78 78),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u26 Z1310 26),(R (R (zp true [14,41,62] [] 0 0 (by decide)) u63 63) u127 127),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2873,(R (zp false [15,51,57] [] 0 0 (by decide)) u16 16),Z2873,Z2873⟩⟩,⟨⟨Z618,(R (zp true [37,38] [32] 0 1 (by decide)) u102 102),Z618,Z618⟩,⟨Z1472,(R (zp true [22,35,41] [] 0 0 (by decide)) u87 87),Z1472,Z1472⟩,⟨(R u45 Z2312 45),(zp false [3,30,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u126 Z3208 126) u128 128),(zp false [20,23,57] [] 0 0 (by decide)),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨Z982,(R (R (zp true [11,28,62] [] 0 0 (by decide)) u63 63) u127 127),Z982,Z982⟩,⟨Z1653,(zp true [28,47,55] [] 0 0 (by decide)),Z1653,Z1653⟩,⟨bk49.1.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3522,(zp false [24,30,57] [] 0 0 (by decide)),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z177,(zb 53 2 (by decide)),Z177,Z177⟩,⟨Z1150,(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),Z1150,Z1150⟩,⟨Z2020,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z2020,Z2020⟩,⟨(R Z2757 u22 22),(zp false [9,29,57] [] 0 0 (by decide)),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,47] [16] 1 0 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u26 Z1326 26),(zp true [19,28,35] [] 0 0 (by decide)),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [17,23,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z695 u16 16),(zp true [47,59] [32] 0 1 (by decide)),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1514,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z1514,Z1514⟩,⟨Z2329,(R (zp false [5,9,15] [] 0 0 (by decide)) u16 16),Z2329,Z2329⟩,⟨Z3326,(zp false [20,30,51] [] 0 0 (by decide)),Z3326,Z3326⟩⟩,⟨⟨Z999,(zp true [11,41,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨Z1753,(R (R (zp true [31,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1753,Z1753⟩,⟨bk113.1.2.1.2.1,(zp false [6,20,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3578,(zp false [29,30,33] [] 0 0 (by decide)),Z3578,Z3578⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 29 0 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1004,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1004,Z1004⟩,⟨Z1772,(zp true [31,47,59] [] 0 0 (by decide)),Z1772,Z1772⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R Z190 u72 72),(zb 54 3 (by decide)),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1155,(R (zp true [13,55,59] [] 0 0 (by decide)) u78 78),Z1155,Z1155⟩,⟨Z2028,(zp false [9,17] [40] 1 0 (by decide)),Z2028,Z2028⟩,⟨(R u126 (R u86 Z2769 86) 126),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u126 (R u86 Z2769 86) 126),(R u126 (R u86 Z2769 86) 126)⟩⟩,⟨⟨(R u26 Z475 26),(R (R (zp true [14,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u26 Z475 26),(R u26 Z475 26)⟩,⟨Z1360,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1360,Z1360⟩,⟨bk43.2.1.1.2.1.2,(zp false [3,17,23] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R u126 Z2973 126),(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R Z748 u16 16),(R (R (zp true [55,62] [32] 0 0 (by decide)) u63 63) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1519,(R (R (R (zp true [22,59,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),Z1519,Z1519⟩,⟨bk45.2.1.2.1.2.2,(zp false [5,9,57] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3339,(zp false [20,54,57] [] 0 0 (by decide)),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,(zb 33 4 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),Z35⟩,⟨Z1034,(R (zp true [13,19,41] [] 0 0 (by decide)) u78 78),Z1034,Z1034⟩,⟨Z1850,(R (R (zp true [35,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1850,Z1850⟩,⟨Z2650,(zp false [6,30,39] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z244,(zb 63 5 (by decide)),Z244,Z244⟩,⟨(R u8 Z1207 8),(R (R (R (zp true [14,22,62] [] 0 0 (by decide)) u63 63) u87 87) u127 127),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2055,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2055,Z2055⟩,⟨(R Z2836 u87 87),(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R Z1409 u92 92),(zp true [19,41,55] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk43.2.1.2.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3065 64),(zp false [17,29,33] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z822,(zp true [11,14,41] [] 0 0 (by decide)),Z822,Z822⟩,⟨Z1580,(R (R (zp true [26,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1580,Z1580⟩,⟨(R Z2484 u128 128),(zp false [5,23,29] [] 0 0 (by decide)),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3439,(zp false [23,29,39] [] 0 0 (by decide)),Z3439,Z3439⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 38 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z1094 u87 87),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1880,(R (R (zp true [38,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1880,Z1880⟩,⟨Z2670,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),Z2670,Z2670⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (zp true [13,22] [16] 1 0 (by decide)) u78 78) u87 87),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1270,(R (R (zp true [14,31,62] [] 0 0 (by decide)) u63 63) u127 127),Z1270,Z1270⟩,⟨Z2092,(zp false [29,53] [40] 1 0 (by decide)),Z2092,Z2092⟩,⟨Z2852,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z2852,Z2852⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u26 Z1428 26),(R (zp true [22,28,41] [] 0 0 (by decide)) u87 87),(R u26 Z1428 26),(R u26 Z1428 26)⟩,⟨bk107.2.1.2.2.1.2,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R u126 bk109.2.2.1.2.2.2 126),(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),(R u126 bk109.2.2.1.2.2.2 126),(R u126 bk109.2.2.1.2.2.2 126)⟩⟩,⟨⟨(R u86 Z921 86),(R (zp true [11,22,59] [] 0 0 (by decide)) u87 87),(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R (R Z1624 u87 87) u127 127),(zp true [28,35,41] [] 0 0 (by decide)),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨bk113.1.1.2.1.1,(zp false [5,29,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3493,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3493,Z3493⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 47 4 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u86 Z1137 86),(R (R (R (zp true [13,31,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),(R u86 Z1137 86),(R u86 Z1137 86)⟩,⟨Z1956,(zp false [3,29] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,24,39] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R (R (zp true [13,62] [16] 1 0 (by decide)) u63 63) u78 78) u127 127),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u26 Z1315 26),(R (R (zp true [14,59,62] [] 0 0 (by decide)) u63 63) u127 127),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2178,(zp false [3,6,39] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2885,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2885,Z2885⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [37,62] [32] 0 0 (by decide)) u63 63) u102 102) u127 127),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1489,(R (R (zp true [22,37,55] [] 0 0 (by decide)) u87 87) u102 102),Z1489,Z1489⟩,⟨bk109.1.2.2.1.2,(zp false [3,39,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u64 Z3283 64),(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R Z988 u87 87),(zp true [11,31,47] [] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1674 u92 92) u128 128),(zp true [31,35,38] [] 0 0 (by decide)),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨bk49.1.2.2.2.2.1,(zp false [6,17,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3547,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 30 3 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1008,(R (zp true [13,14,35] [] 0 0 (by decide)) u78 78),Z1008,Z1008⟩,⟨Z1781,(R (R (zp true [31,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1781,Z1781⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z194,(m.conC 2 (by decide)),Z194,Z194⟩,⟨Z1159,(zp true [14,19,28] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2038,(zp false [9,30] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨(R u126 (R u86 Z2778 86) 126),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R u126 (R u86 Z2778 86) 126),(R u126 (R u86 Z2778 86) 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(zp true [19,47] [32] 0 1 (by decide)),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1382,(zp true [19,31,59] [] 0 0 (by decide)),Z1382,Z1382⟩,⟨bk107.2.1.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2986,(zp false [17,24,39] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z755,(R (zp true [11,13,19] [] 0 0 (by decide)) u78 78),Z755,Z755⟩,⟨(R u26 Z1531 26),(R (R (zp true [26,28,62] [] 0 0 (by decide)) u63 63) u127 127),(R u26 Z1531 26),(R u26 Z1531 26)⟩,⟨(R u126 bk109.2.1.2.2.2.1 126),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R u126 bk109.2.1.2.2.2.1 126),(R u126 bk109.2.1.2.2.2.1 126)⟩,⟨Z3375,(zp false [23,24,53] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 35 2 (by decide)),(zp false [39,51,54] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R Z1039 u92 92),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1859,(R (R (R (zp true [37,38,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1859,Z1859⟩,⟨Z2654,(zp false [6,39,54] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨(R u8 Z258 8),(zp true [11,28] [32] 0 1 (by decide)),(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u8 Z1218 8),(R (R (zp true [14,26,62] [] 0 0 (by decide)) u63 63) u127 127),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2060,(R (zp false [23,27] [46] 0 1 (by decide)) u92 92),Z2060,Z2060⟩,⟨Z2840,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [26,62] [32] 0 1 (by decide)) u63 63) u127 127),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u26 Z1414 26),(zp true [19,55,59] [] 0 0 (by decide)),(R u26 Z1414 26),(R u26 Z1414 26)⟩,⟨bk43.2.1.2.2.2.1,(zp false [3,23,30] [] 0 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨Z3080,(zp false [17,29,54] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(zp true [11,19,31] [] 0 0 (by decide)),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1589,(zp true [26,47,59] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk49.1.1.1.2.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3455,(zp false [23,30,57] [] 0 0 (by decide)),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z87,(zb 41 2 (by decide)),Z87,Z87⟩,⟨(R u86 Z1125 86),(R (R (R (zp true [13,26,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1885,(R (R (zp true [41,55,62] [] 0 0 (by decide)) u63 63) u127 127),Z1885,Z1885⟩,⟨Z2674,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2674,Z2674⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (zp true [13,28] [32] 0 1 (by decide)) u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R Z1301 u90 90),(R (R (zp true [14,35,62] [] 0 0 (by decide)) u63 63) u127 127),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R (R Z2099 u72 72) u102 102),(zp false [3,5,6] [] 0 0 (by decide)),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2856,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z2856,Z2856⟩⟩,⟨⟨Z604,(R (R (zp true [31,62] [32] 0 1 (by decide)) u63 63) u127 127),Z604,Z604⟩,⟨Z1433,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u102 102),Z1433,Z1433⟩,⟨Z2294,(zp false [3,29,30] [] 0 0 (by decide)),Z2294,Z2294⟩,⟨(R u126 Z3191 126),(zp false [18,29,39] [] 0 0 (by decide)),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨Z936,(zp true [11,26,59] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u64 Z1632 64),(R (zp true [28,37,59] [] 0 0 (by decide)) u102 102),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,51,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3500,(zp false [24,29,30] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),(zb 48 1 (by decide)),(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u86 Z1142 86),(R (R (zp true [13,37,38] [] 0 0 (by decide)) u78 78) u102 102),(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1965,(R (zp false [5,15] [40] 0 0 (by decide)) u16 16),Z1965,Z1965⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(zp true [14,26] [16] 1 0 (by decide)),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u26 Z1319 26),(R (zp true [19,22,47] [] 0 0 (by decide)) u87 87),(R u26 Z1319 26),(R u26 Z1319 26)⟩,⟨Z2201,(zp false [3,9,29] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R Z2891 u128 128),(zp false [17,18,51] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [41,47] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1498,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z1498,Z1498⟩,⟨bk109.1.2.1.2.2.2,(zp false [5,6,18] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R u64 (R Z3290 u62 62) 64),(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨Z992,(zp true [11,35,41] [] 0 0 (by decide)),Z992,Z992⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp true [31,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,18,30] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3564,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 31 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1018,(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),Z1018,Z1018⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [35,37,59] [] 0 0 (by decide)) u102 102),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 59 4 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1163,(zp true [14,19,55] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2046,(R (R (zp false [15,27] [46] 0 1 (by decide)) u16 16) u92 92),Z2046,Z2046⟩,⟨Z2810,(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),Z2810,Z2810⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(zp true [19,55] [32] 0 1 (by decide)),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1398,(zp true [19,35,47] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨bk107.1.2.2.1.1,(zp false [3,18,29] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,24,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z767,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨(R u126 (R u86 Z1554 86) 126),(zp true [26,31,59] [] 0 0 (by decide)),(R u126 (R u86 Z1554 86) 126),(R u126 (R u86 Z1554 86) 126)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3394,(R (zp false [23,27,30] [] 0 0 (by decide)) u92 92),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1063 u22 22),(R (R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87) u102 102),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1866,(R (R (R (zp true [37,47,62] [] 0 0 (by decide)) u63 63) u102 102) u127 127),Z1866,Z1866⟩,⟨Z2662,(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),Z2662,Z2662⟩⟩,⟨⟨Z300,(zp true [11,41] [16] 1 0 (by decide)),Z300,Z300⟩,⟨(R u86 Z1238 86),(zp true [14,28,55] [] 0 0 (by decide)),(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨(R u8 Z2064 8),(R (zp false [24,27] [46] 0 1 (by decide)) u92 92),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2844,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z2844,Z2844⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [28,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1418,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1418,Z1418⟩,⟨bk43.2.1.1.2.2.1,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨(R (R Z3101 u92 92) u128 128),(zp false [17,53,57] [] 0 0 (by decide)),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [11,19,47] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1601,(zp true [28,31,35] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨(R u49 Z2505 49),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3462,(zp false [23,39,57] [] 0 0 (by decide)),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 44 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u86 Z1129 86),(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),(R u86 Z1129 86),(R u86 Z1129 86)⟩,⟨Z1889,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u63 63) u127 127),Z1889,Z1889⟩,⟨Z2678,(zp false [9,17,57] [] 0 0 (by decide)),Z2678,Z2678⟩⟩,⟨⟨(R u8 Z357 8),(R (R (zp true [13,37] [32] 0 1 (by decide)) u78 78) u102 102),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1306,(R (R (zp true [14,38,62] [] 0 0 (by decide)) u63 63) u127 127),Z1306,Z1306⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [3,5,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z2860 64),(R (zp false [15,33,39] [] 0 0 (by decide)) u16 16),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R Z615 u92 92),(zp true [35,47] [32] 0 1 (by decide)),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1468,(R (zp true [22,31,55] [] 0 0 (by decide)) u87 87),Z1468,Z1468⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨(R (R u126 Z3205 126) u128 128),(zp false [18,39,51] [] 0 0 (by decide)),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨Z959,(zp true [11,28,41] [] 0 0 (by decide)),Z959,Z959⟩,⟨(R u64 Z1640 64),(zp true [28,41,55] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3517,(zp false [24,29,53] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z165,(zb 51 5 (by decide)),Z165,Z165⟩,⟨(R u86 Z1146 86),(R (R (R (R (zp true [13,37,62] [] 0 0 (by decide)) u63 63) u78 78) u102 102) u127 127),(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z2006,(zp false [5,54] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2731,(zp false [9,29,33] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨(R u26 Z1323 26),(zp true [19,26,47] [] 0 0 (by decide)),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨Z2206,(zp false [3,9,53] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,20,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R Z692 u16 16),(R (R (zp true [41,62] [32] 0 0 (by decide)) u63 63) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1509,(R (zp true [22,41,55] [] 0 0 (by decide)) u87 87),Z1509,Z1509⟩,⟨bk109.1.2.1.1.2,(zp false [5,6,39] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3320,(zp false [20,29,51] [] 0 0 (by decide)),Z3320,Z3320⟩⟩,⟨⟨Z996,(zp true [11,38,41] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1742,(R (zp true [31,37,59] [] 0 0 (by decide)) u102 102),Z1742,Z1742⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,20,39] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3572,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(m.conC 11 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z1025,(R (zp true [13,19,28] [] 0 0 (by decide)) u78 78),Z1025,Z1025⟩,⟨bk107.1.2.1.1.1,(zp true [35,41,59] [] 0 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨Z2646,(zp false [6,29,39] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(m.conC 7 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1167,(R (zp true [14,22,41] [] 0 0 (by decide)) u87 87),Z1167,Z1167⟩,⟨Z2050,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z2050,Z2050⟩,⟨Z2816,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z2816,Z2816⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (R (zp true [22,62] [16] 1 0 (by decide)) u63 63) u87 87) u127 127),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1403,(R (zp true [19,37,55] [] 0 0 (by decide)) u102 102),Z1403,Z1403⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z776,(R (zp true [11,13,55] [] 0 0 (by decide)) u78 78),Z776,Z776⟩,⟨Z1574,(R (zp true [26,37,47] [] 0 0 (by decide)) u102 102),Z1574,Z1574⟩,⟨(R Z2457 u16 16),(zp false [5,18,54] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3433,(R (zp false [23,27,54] [] 0 0 (by decide)) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1068,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),Z1068,Z1068⟩,⟨Z1875,(zp true [38,41,59] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨Z2666,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),Z2666,Z2666⟩⟩,⟨⟨(R u8 Z308 8),(R (R (zp true [11,62] [32] 0 1 (by decide)) u63 63) u127 127),(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1252 u72 72) u87 87),(zp true [14,31,41] [] 0 0 (by decide)),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u8 Z2069 8),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u64 Z2848 64),(R (R (zp false [15,27,39] [] 0 0 (by decide)) u16 16) u92 92),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [28,62] [16] 0 0 (by decide)) u63 63) u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u26 Z1424 26),(R (zp true [22,28,31] [] 0 0 (by decide)) u87 87),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨Z3105,(zp false [18,23,51] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [11,22,28] [] 0 0 (by decide)) u87 87),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R (R Z1620 u87 87) u127 127),(zp true [28,31,47] [] 0 0 (by decide)),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,29,33] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3467,(zp false [23,53,57] [] 0 0 (by decide)),Z3467,Z3467⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 47 0 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u86 Z1133 86),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u86 Z1133 86),(R u86 Z1133 86)⟩,⟨(R Z1939 u102 102),(zp false [3,23] [46] 0 1 (by decide)),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,23,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R u8 Z365 8),(R (zp true [13,47] [32] 0 1 (by decide)) u78 78),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u26 Z1311 26),(zp true [14,47,59] [] 0 0 (by decide)),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2155,(zp false [3,6,20] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2876,(R (zp false [15,53,54] [] 0 0 (by decide)) u16 16),Z2876,Z2876⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [37,41] [16] 1 0 (by decide)) u102 102),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1473,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z1473,Z1473⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,30,51] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u126 Z3209 126),(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z983 u87 87),(zp true [11,31,35] [] 0 0 (by decide)),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1654,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u63 63) u127 127),Z1654,Z1654⟩,⟨bk49.1.2.2.2.1,(zp false [6,17,23] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3524,(zp false [24,39,57] [] 0 0 (by decide)),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z181,(zb 53 4 (by decide)),Z181,Z181⟩,⟨Z1151,(R (R (R (zp true [13,41,62] [] 0 0 (by decide)) u63 63) u78 78) u127 127),Z1151,Z1151⟩,⟨Z2021,(zp false [6,30] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R (R Z2758 u22 22) u62 62),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R (R Z2758 u22 22) u62 62),(R (R Z2758 u22 22) u62 62)⟩⟩,⟨⟨Z455,(zp true [14,47] [32] 0 1 (by decide)),Z455,Z455⟩,⟨(R u26 Z1327 26),(zp true [19,28,41] [] 0 0 (by decide)),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2942,(zp false [17,23,51] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z697 u16 16),(R (R (zp true [47,62] [16] 1 0 (by decide)) u63 63) u127 127),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1515,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z1515,Z1515⟩,⟨bk45.2.2.1.1.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3327,(zp false [20,30,53] [] 0 0 (by decide)),Z3327,Z3327⟩⟩,⟨⟨Z1000,(R (R (zp true [11,41,62] [] 0 0 (by decide)) u63 63) u127 127),Z1000,Z1000⟩,⟨Z1754,(zp true [31,41,47] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2575,(zp false [6,23,24] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3581,(zp false [29,30,39] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)

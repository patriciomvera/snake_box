import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s40975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564759124213952) (lf 7010564470111323176980) (lf 57349)) (node (lf 10478164980977407000588) (lf 13422362659) (lf 1153051262549065832) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 112160789856286) (lf 12953575583) (lf 12953575583)) (node (lf 1827019) (lf 950367284923760682) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432583) (lf 3244337) (lf 1062947379332612146) (lf 84122371432583)) (node (lf 26940786663461) (lf 7822176171160722800656) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503794375) (lf 13825065004) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 747685508200841224) (lf 1990851) (lf 1990851))) (node (node (lf 13892722831) (lf 3309929) (lf 1153025969217847332) (lf 13892722831)) (node (lf 11879669927) (lf 6862945483724127797272) (lf 11879669927) (lf 11879669927)) (node (lf 130306960629901) (lf 9298113886230101524552) (lf 130306960629901) (lf 130306960629901)) (node (lf 59930564993069) (lf 9002677717688710758412) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 83572884127876) (lf 1135014318682636312) (lf 8707664940288851722288) (lf 83572884127876)) (node (lf 12819308711) (lf 116553870049308) (lf 12819308711) (lf 12819308711)) (node (lf 134705007206549) (lf 140751649472524) (lf 134705007206549) (lf 134705007206549)) (node (lf 1693418338862825560) (lf 9002947933666353479692) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 1597579) (lf 3293449) (lf 1153035863748902932) (lf 1597579)) (node (lf 8191210140627843104910) (lf 14227767363) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35738356228145) (lf 102265856147496) (lf 35738356228145) (lf 35738356228145)) (node (lf 6241820701) (lf 140752455073840) (lf 6241820701) (lf 6241820701))) (node (node (lf 6198790635083801870468) (lf 3375425) (lf 1044949473497514064) (lf 6198790635083801870468)) (node (lf 31339370061833) (lf 9297996761853464100880) (lf 31339370061833) (lf 31339370061833)) (node (lf 99135754527523827993837576) (lf 8265042167208377647162) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241477) (lf 8560027915313891016712) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398537) (lf 3473785) (lf 6567833615037838524454) (lf 44533509398537)) (node (lf 12819161231) (lf 7822257240352062128152) (lf 12819161231) (lf 12819161231)) (node (lf 131405532717255) (lf 139651667968076) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826438291535) (lf 6493992581253686394892) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10671546515) (lf 1335324) (lf 8707908134668730171440) (lf 10671546515)) (node (lf 3825541145) (lf 1144019866924613660) (lf 3825541145) (lf 3825541145)) (node (lf 103367511432038938879508502) (lf 116009886548010) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980599019) (lf 6567779558648170446862) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 1098968479770247204) (lf 10000343173)) (node (lf 1008911880453079184) (lf 17047249022) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 17248559281) (lf 9371873823335123632168) (lf 17248559281) (lf 17248559281)) (node (lf 2089183) (lf 1062972120357503038) (lf 2089183) (lf 2089183))) (node (node (lf 13624270987) (lf 3490125) (lf 6567806592340562624548) (lf 13624270987)) (node (lf 101716168319113) (lf 113259361976336) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 139650460008506) (lf 5302231115) (lf 5302231115)) (node (lf 15638257831) (lf 8707655911099364409352) (lf 15638257831) (lf 15638257831))) (node (node (lf 97316510998665) (lf 3473791) (lf 7231916403891613597738) (lf 97316510998665)) (node (lf 1369129474381381648) (lf 9298086838244058185752) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 44535388905489) (lf 139653010145376) (lf 44535388905489) (lf 44535388905489)) (node (lf 16846315699) (lf 7010528436916257636364) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954929289) (lf 900812289282998307) (lf 1153049059901898802) (lf 88520954929289)) (node (lf 11585104749883086422042) (lf 16912449564) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1777753) (lf 129756533358700) (lf 1777753) (lf 1777753)) (node (lf 17249050869) (lf 936836693356052500) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 1044928582776586282) (lf 11208302727)) (node (lf 125355601207458) (lf 864770297587531792) (lf 125355601207458) (lf 125355601207458)) (node (lf 97926681115943859833552900) (lf 1144016568389681196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 876647) (lf 6051162634893771505672) (lf 876647) (lf 876647))) (node (node (lf 112709673787525) (lf 3359067) (lf 1153018272636338212) (lf 112709673787525)) (node (lf 10994736873683535806474) (lf 918817891967795224) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344237589254090412032012) (lf 9298113881832055013440) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108407095464) (lf 9002947931467330224136) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 3422724115) (lf 1144021517400522768) (lf 9002839863767970807850) (lf 3422724115)) (node (lf 7852204083) (lf 1008893184392282140) (lf 7852204083) (lf 7852204083)) (node (lf 1008921229322190992) (lf 1004384090159480844) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 134706416615636) (lf 8707664920497642422284) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7969822190145161576584) (lf 13087752250) (lf 9003074058645175894072) (lf 7969822190145161576584)) (node (lf 16913006778) (lf 7822257243650597011486) (lf 16913006778) (lf 16913006778)) (node (lf 778333) (lf 950363985986175012) (lf 778333) (lf 778333)) (node (lf 141304358985919) (lf 6494019607249497178132) (lf 141304358985919) (lf 141304358985919))))) (node (node (node (node (lf 155655) (lf 3195139) (lf 1153019371074240532) (lf 155655)) (node (lf 1279072873654419468) (lf 927853686511222860) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 140200686117023) (lf 8265096195010743402526) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 1098994318964588586) (lf 1728667) (lf 1728667))) (node (node (lf 110511187370119) (lf 3227955) (lf 882806692772347960) (lf 110511187370119)) (node (lf 31339370061863) (lf 837748699420786704) (lf 31339370061863) (lf 31339370061863)) (node (lf 15503777927) (lf 14227767340) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 855771899257929736) (lf 7315726437) (lf 7315726437))) (node (node (lf 13892706439) (lf 3244397) (lf 8707800041680603316260) (lf 13892706439)) (node (lf 12819243175) (lf 92369177608216) (lf 12819243175) (lf 12819243175)) (node (lf 8707854109071898132620) (lf 9371954905720602493000) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429720636300764741676) (lf 765699906978791436) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 116558232961156) (lf 107214866432028) (lf 7674674293757002055728) (lf 116558232961156)) (node (lf 12013854871) (lf 139646432804892) (lf 12013854871) (lf 12013854871)) (node (lf 9003002018649834406036) (lf 950349691261059092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1693418338057388088) (lf 9003074034455920082956) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1089541) (lf 3293453) (lf 1153051256911921172) (lf 1089541)) (node (lf 106113677910169) (lf 15033720928) (lf 106113677910169) (lf 106113677910169)) (node (lf 1441187619047669808) (lf 105564391079976) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101305045) (lf 1062965522482430002) (lf 15101305045) (lf 15101305045))) (node (node (lf 7379454317793767399558) (lf 3506497) (lf 1099005863165591656) (lf 7379454317793767399558)) (node (lf 97318121824421) (lf 7600923328666862616592) (lf 97318121824421) (lf 97318121824421)) (node (lf 110514274869385) (lf 112162668904506) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676901) (lf 7674593206973476683784) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605734408) (lf 3219847) (lf 9002803832771928522790) (lf 10035389090457605734408)) (node (lf 1071961176731369638) (lf 9371783742546483036184) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 8191291231262545068174) (lf 9298113889528636407886) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718443) (lf 7674584201973245181964) (lf 17114718443) (lf 17114718443))) (node (node (lf 1237127) (lf 139651063988252) (lf 1153051258790969392) (lf 1237127)) (node (lf 4362543129) (lf 954875276826345500) (lf 4362543129) (lf 4362543129)) (node (lf 2023641) (lf 97867272970290) (lf 2023641) (lf 2023641)) (node (lf 17114816699) (lf 9002812826777043746830) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 828753601639153702) (lf 11074117765)) (node (lf 352291) (lf 6198790635077291409424) (lf 352291) (lf 352291)) (node (lf 141300197695649) (lf 9371900844932887904296) (lf 141300197695649) (lf 141300197695649)) (node (lf 1585320401457348696) (lf 1098994320709419076) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1155085) (lf 3457359) (lf 7674611236765148987428) (lf 1155085)) (node (lf 128105521225897) (lf 123154966773776) (lf 128105521225897) (lf 128105521225897)) (node (lf 13758980235) (lf 109964048269376) (lf 13758980235) (lf 13758980235)) (node (lf 15503777959) (lf 8707664918298619166728) (lf 15503777959) (lf 15503777959))) (node (node (lf 114910844559501) (lf 107212047613968) (lf 1153018273038991402) (lf 114910844559501)) (node (lf 106114751733905) (lf 9371900836136794882072) (lf 106114751733905) (lf 106114751733905)) (node (lf 114912858317001) (lf 1004379691844468744) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566579) (lf 9002776796880513089548) (lf 8389566579) (lf 8389566579))) (node (node (lf 119307817394325) (lf 13087604776) (lf 9003083062545895768114) (lf 119307817394325)) (node (lf 16845889723) (lf 7084306415907579953182) (lf 16845889723) (lf 16845889723)) (node (lf 6510288969) (lf 134155385176180) (lf 6510288969) (lf 6510288969)) (node (lf 16980549853) (lf 140748226986004) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 140748898172970) (lf 7305658333200028598407)) (node (lf 1324114368224616482) (lf 1134986279256293392) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 125908377215173) (lf 954873077803057196) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 7674476113383164837896) (lf 1892581) (lf 1892581))) (node (node (lf 112159850864778) (lf 3408225) (lf 7674647265562168016932) (lf 112159850864778)) (node (lf 15772115115) (lf 10200776728) (lf 15772115115) (lf 15772115115)) (node (lf 130306155323595) (lf 9371954901322555981888) (lf 130306155323595) (lf 130306155323595)) (node (lf 7449960491) (lf 1153051256106614792) (lf 7449960491) (lf 7449960491))) (node (node (lf 12013723795) (lf 837759151089598488) (lf 8707746001783609655338) (lf 12013723795)) (node (lf 3825508373) (lf 837761893560287260) (lf 3825508373) (lf 3825508373)) (node (lf 1745107) (lf 950349690724188172) (lf 1745107) (lf 1745107)) (node (lf 974963) (lf 7231952416195958210572) (lf 974963) (lf 974963))) (node (node (lf 1946378251) (lf 1008911880586788928) (lf 1153035866567475262) (lf 1946378251)) (node (lf 35738356244511) (lf 9371783745845017919518) (lf 35738356244511) (lf 35738356244511)) (node (lf 680011) (lf 1062972118612672548) (lf 680011) (lf 680011)) (node (lf 140204578824383) (lf 8707628896098669903892) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1153022669609173012) (lf 1204357)) (node (lf 10551960982613777399822) (lf 1135019269370642508) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12819325087) (lf 123155906297886) (lf 12819325087) (lf 12819325087)) (node (lf 9224371956932425629850) (lf 1004400585250062384) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110510650499205) (lf 3424565) (lf 1098979474886524984) (lf 110510650499205)) (node (lf 57728185999399) (lf 9664036880) (lf 57728185999399) (lf 57728185999399)) (node (lf 40136939708425) (lf 1144037459110920236) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 1098966279136378888) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 3244399) (lf 1153049058962374692) (lf 9346855575561)) (node (lf 16040583345) (lf 900803493190008856) (lf 16040583345) (lf 16040583345)) (node (lf 61028331806735) (lf 9298086866831360507980) (lf 61028331806735) (lf 61028331806735)) (node (lf 1135037413930598604) (lf 882793497290637324) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 2080579607) (lf 112163272884252) (lf 1153022671488221232) (lf 2080579607)) (node (lf 1107989974287270038) (lf 12482723868) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 778329) (lf 950367283447365652) (lf 778329) (lf 778329)) (node (lf 8389615731) (lf 738678309348737038) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 792723705108496420) (lf 4630585349)) (node (lf 123708011454623) (lf 1135030259721961539) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575585) (lf 109962437656616) (lf 12953575585) (lf 12953575585)) (node (lf 16980353237) (lf 140751649783858) (lf 16980353237) (lf 16980353237))) (node (node (lf 2885787659) (lf 3195205) (lf 140753864228980) (lf 2885787659)) (node (lf 101716705222823) (lf 9371810759746200797200) (lf 101716705222823) (lf 101716705222823)) (node (lf 128107668906181) (lf 8265096210403906191418) (lf 128107668906181) (lf 128107668906181)) (node (lf 9003074085041038983332) (lf 6789167505832317108232) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059469) (lf 3441021) (lf 8707691956389057855526) (lf 114908697059469)) (node (lf 1450033) (lf 105563317338136) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 139651802185806) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 6272640659568023879692) (lf 17114718415) (lf 17114718415))) (node (node (lf 10330428896601853558792) (lf 954849988058832926) (lf 9002839868166017318962) (lf 10330428896601853558792)) (node (lf 12416524441) (lf 1144026463994478620) (lf 12416524441) (lf 12416524441)) (node (lf 1728663) (lf 122607895838776) (lf 1728663) (lf 1728663)) (node (lf 1711436586065756268) (lf 9003074035555431710734) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 1062940782262845478) (lf 13221798021)) (node (lf 1400995) (lf 7526956208386795044880) (lf 1400995) (lf 1400995)) (node (lf 1614019) (lf 138549740404776) (lf 1614019) (lf 1614019)) (node (lf 141302345375905) (lf 140753059438696) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 24740957921293) (lf 3391829) (lf 6567833613938326896676) (lf 24740957921293)) (node (lf 8560118009301034123428) (lf 139647641436176) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8634004080183119200394) (lf 8265060184905422045248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13282128667113555558440) (lf 1153022668803866632) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 114910844690577) (lf 918841536031588368) (lf 8560090984400371990570) (lf 114910844690577)) (node (lf 11289920815357025861650) (lf 139648178307096) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 123709085573265) (lf 950352988990685192) (lf 123709085573265) (lf 123709085573265)) (node (lf 958549) (lf 7010555458514021908492) (lf 958549) (lf 958549))) (node (node (lf 101715631349897) (lf 1335340) (lf 1153025970560024632) (lf 101715631349897)) (node (lf 12550758555) (lf 9371702681051725103134) (lf 12550758555) (lf 12550758555)) (node (lf 5973286937) (lf 950352990869733412) (lf 5973286937) (lf 5973286937)) (node (lf 69827243663423) (lf 6789140490831622602772) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 40133852274697) (lf 3326247) (lf 936845490254381104) (lf 40133852274697)) (node (lf 1384615) (lf 6862900443329807499280) (lf 1384615) (lf 1384615)) (node (lf 7822338331541218279556) (lf 927853678659469356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876131) (lf 7674485120582419595272) (lf 1876131) (lf 1876131))) (node (node (lf 43432789811215) (lf 3539297) (lf 1153019372147982372) (lf 43432789811215)) (node (lf 59926672416811) (lf 711652306961285144) (lf 59926672416811) (lf 59926672416811)) (node (lf 130305886871693) (lf 7822338331533634011208) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726059) (lf 720657313635139596) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704425491) (lf 900827138058944536) (lf 1153049059365027882) (lf 5704425491)) (node (lf 1387139474911428628) (lf 1008898681950502940) (lf 1387139474911428628) (lf 1387139474911428628)) (node (lf 1744981) (lf 950357387305697292) (lf 1744981) (lf 1744981)) (node (lf 17114783987) (lf 8781478918390379118604) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959676955) (lf 1135012670153392192) (lf 1153035866970128452) (lf 3959676955)) (node (lf 1432179870104240158) (lf 8265006123018195828766) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 614427) (lf 140752454975524) (lf 614427) (lf 614427)) (node (lf 9445881518900173848766) (lf 6789194534027151147028) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 9002893894868871446548) (lf 1204359)) (node (lf 105014166282383) (lf 1008922871206674499) (lf 105014166282383) (lf 105014166282383)) (node (lf 2089151) (lf 139648580960286) (lf 2089151) (lf 2089151)) (node (lf 8389402717) (lf 1062965522348212272) (lf 8389402717) (lf 8389402717))) (node (node (lf 92919001391241) (lf 3391803) (lf 1044942876427747396) (lf 92919001391241)) (node (lf 57727649128485) (lf 7527109330774125920272) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729259970569) (lf 8265006138411358617658) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 6567779555349635563528) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 3375481) (lf 6494019617145101828134) (lf 44531361898505)) (node (lf 16040419495) (lf 1134990677302935576) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929432590) (lf 123158993305676) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598604) (lf 1071944681640542220) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10268893331) (lf 116561319460892) (lf 8707746005082144538672) (lf 10268893331)) (node (lf 1515577) (lf 954868679756480540) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 116009483894820) (lf 680007) (lf 680007)) (node (lf 8523833451) (lf 855771899660582926) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 2483200005) (lf 3375385) (lf 936838893184614436) (lf 2483200005)) (node (lf 123708011454609) (lf 16912769148) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953526449) (lf 112161460944936) (lf 12953526449) (lf 12953526449)) (node (lf 1040479) (lf 1098994319904112696) (lf 1040479) (lf 1040479))) (node (node (lf 11476770955) (lf 3424585) (lf 7674593222366639472676) (lf 11476770955)) (node (lf 128105521160359) (lf 8265060158517142978576) (lf 128105521160359) (lf 128105521160359)) (node (lf 8560262138234951729288) (lf 123157785346106) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449927719) (lf 6567833598545164107784) (lf 7449927719) (lf 7449927719))) (node (node (lf 97317584773263) (lf 3359103) (lf 1153051258119880742) (lf 97317584773263)) (node (lf 35737416572945) (lf 112160387203096) (lf 35737416572945) (lf 35737416572945)) (node (lf 53331750412361) (lf 138552693194836) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577896691) (lf 1153012773467504652) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560988168) (lf 1134993975838007326) (lf 8707746006181656166450) (lf 10330573028832560988168)) (node (lf 34638576115755) (lf 14227767324) (lf 34638576115755) (lf 34638576115755)) (node (lf 2023623) (lf 122609506451536) (lf 2023623) (lf 2023623)) (node (lf 17249050875) (lf 792721505279934484) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 4764803079) (lf 3490079) (lf 801734202898137130) (lf 4764803079)) (node (lf 55528357437477) (lf 9371630615761105649680) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734412161093) (lf 918836583665713196) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005126304) (lf 140753462091886) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 7674638258362913259556) (lf 81000833945388945089052676)) (node (lf 8560118009301034107016) (lf 83565836730392) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 44535388872717) (lf 113262583201856) (lf 44535388872717) (lf 44535388872717)) (node (lf 128108541542568) (lf 1153029265873731592) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7674638256168252850316) (lf 9664225296) (lf 7010591503803715354666) (lf 7674638256168252850316)) (node (lf 133603213598867) (lf 864777994168942620) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085524113) (lf 1004417075240370184) (lf 123709085524113) (lf 123709085524113)) (node (lf 139104664461525) (lf 9002803818478277361676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6789122479188201341064) (lf 864793393975787578) (lf 1153035866164822072) (lf 6789122479188201341064)) (node (lf 16980123835) (lf 1008893184392396830) (lf 16980123835) (lf 16980123835)) (node (lf 14564368537) (lf 950357388916310052) (lf 14564368537) (lf 14564368537)) (node (lf 14093884494345342271550) (lf 9002749779680795328532) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 79791760605864921497911300) (lf 3309867) (lf 140749300826160) (lf 79791760605864921497911300)) (node (lf 1368199) (lf 86871082516496) (lf 1368199) (lf 1368199)) (node (lf 1630279) (lf 1135019264605519916) (lf 1630279) (lf 1630279)) (node (lf 1892515) (lf 8707529810309797806088) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365063) (lf 3309923) (lf 8707691955289546227748) (lf 87420906365063)) (node (lf 26941055082509) (lf 8264852997332330070040) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 113263120072776) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846250155) (lf 6567707499954620760076) (lf 16846250155) (lf 16846250155))) (node (node (lf 1946329093) (lf 1008895936929988632) (lf 6789203556619568693296) (lf 1946329093)) (node (lf 12819308723) (lf 102258474057756) (lf 12819308723) (lf 12819308723)) (node (lf 102762974726248130400632852) (lf 1004407179904008204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023655) (lf 9002866868873060663308) (lf 2023655) (lf 2023655))) (node (node (lf 12550627475) (lf 918844288233209928) (lf 1153049061915164752) (lf 12550627475)) (node (lf 12953575611) (lf 8265042151815214858270) (lf 12953575611) (lf 12953575611)) (node (lf 1810643) (lf 950356289807319082) (lf 1810643) (lf 1810643)) (node (lf 141304358772929) (lf 8707655917696434176020) (lf 141304358772929) (lf 141304358772929)))))) (node (node (node (node (node (lf 90117) (lf 141304291655872) (lf 7674647256766074994708) (lf 90117)) (node (lf 1279072873654468628) (lf 13422362691) (lf 1153055660595642472) (lf 1279072873654468628)) (node (lf 17114341567) (lf 9298077834343338311710) (lf 17114341567) (lf 17114341567)) (node (lf 2056415) (lf 950373881993625642) (lf 2056415) (lf 2056415))) (node (node (lf 92918464454791) (lf 3309873) (lf 1098976176351641650) (lf 92918464454791)) (node (lf 31338833174565) (lf 8264898028930557345808) (lf 31338833174565) (lf 31338833174565)) (node (lf 13490512007) (lf 1135020364117164076) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 765699906710355976) (lf 1990819) (lf 1990819))) (node (node (lf 10671480971) (lf 3342697) (lf 8707745998485074772004) (lf 10671480971)) (node (lf 12819243179) (lf 7084306412609045069848) (lf 12819243179) (lf 12819243179)) (node (lf 8707854109071898132676) (lf 9371900862525073948744) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 1153002877862707212) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 954846693886673028) (lf 1144021517937393688) (lf 9002812845468741419056) (lf 954846693886673028)) (node (lf 12416508055) (lf 123151745122332) (lf 12416508055) (lf 12416508055)) (node (lf 134704470204565) (lf 140752454778892) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693418338862825528) (lf 1153035863212032012) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 1335443) (lf 3326217) (lf 9003056024455457079316) (lf 1335443)) (node (lf 8191210140627843072142) (lf 14228676692) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047669808) (lf 7379562412976084877352) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8389369933) (lf 950360688390766642) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379382255801213173892) (lf 3408193) (lf 1062963872007028816) (lf 7379382255801213173892)) (node (lf 57728186064937) (lf 9371783738148436525072) (lf 57728186064937) (lf 57728186064937)) (node (lf 99135754527527676485877768) (lf 109963645616186) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15638241445) (lf 1153011673687425032) (lf 15638241445) (lf 15638241445))) (node (node (lf 10035244958226898321416) (lf 3506553) (lf 6789194543922755797030) (lf 10035244958226898321416)) (node (lf 16040583335) (lf 8264979098121896673304) (lf 16040583335) (lf 16040583335)) (node (lf 131405532717199) (lf 9372081008709192351820) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648386740300103782) (lf 6567779557548658819084) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1237139) (lf 548892) (lf 9003056039848619868208) (lf 1237139)) (node (lf 466985) (lf 954873077803057180) (lf 466985) (lf 466985)) (node (lf 1777875) (lf 122606956314666) (lf 1777875) (lf 1777875)) (node (lf 16980598971) (lf 1153011674090078222) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 140748495519780) (lf 11074084997)) (node (lf 1008911880453030032) (lf 1144052856904466556) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17248559265) (lf 8265096200508301541416) (lf 17248559265) (lf 17248559265)) (node (lf 1826975) (lf 140751649882174) (lf 1826975) (lf 1826975))) (node (node (lf 11476885643) (lf 3359055) (lf 6789167521225479897124) (lf 11476885643)) (node (lf 128105521160357) (lf 9298086833846011674640) (lf 128105521160357) (lf 128105521160357)) (node (lf 7181295691) (lf 7527172407557188288576) (lf 7181295691) (lf 7181295691)) (node (lf 16040911047) (lf 9002803816279254106120) (lf 16040911047) (lf 16040911047))) (node (node (lf 114908697043081) (lf 3506559) (lf 8560081977201117233194) (lf 114908697043081)) (node (lf 12953460905) (lf 8265096191712208519192) (lf 12953460905) (lf 12953460905)) (node (lf 53331750395921) (lf 9372081019704308629600) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 7231889365801174908940) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715094462601) (lf 900812289283219496) (lf 8781713126461723738162) (lf 101715094462601)) (node (lf 12819325107) (lf 17046683676) (lf 12819325107) (lf 12819325107)) (node (lf 6510288981) (lf 129757338665068) (lf 6510288981) (lf 6510288981)) (node (lf 17249050861) (lf 1044923084413141012) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 13355786375) (lf 3309861) (lf 1062942981286101034) (lf 13355786375)) (node (lf 1026913085091496068) (lf 918813493921284112) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 117111747322053) (lf 12885426220) (lf 117111747322053) (lf 117111747322053)) (node (lf 942183) (lf 6272523563778688778248) (lf 942183) (lf 942183))) (node (node (lf 79174300680324) (lf 3490139) (lf 6789203550022498926628) (lf 79174300680324)) (node (lf 90068884532266470469812234) (lf 927825091356753944) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 100344827939109294114947084) (lf 9371900858127027437632) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1925227) (lf 1153035862943596552) (lf 1925227) (lf 1925227))) (node (node (lf 10134659219) (lf 107212584484888) (lf 1153022671085568042) (lf 10134659219)) (node (lf 3422855189) (lf 10603446300) (lf 3422855189) (lf 3422855189)) (node (lf 1008921229322158224) (lf 87970326142988) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1135041812513980628) (lf 9002812825677532119052) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7969822190145161560200) (lf 918841539252813888) (lf 1153051259327840312) (lf 7969822190145161560200)) (node (lf 2064570) (lf 8264979101420431556638) (lf 2064570) (lf 2064570)) (node (lf 761931) (lf 1004407181514620964) (lf 761931) (lf 761931)) (node (lf 141304358953151) (lf 6567806583544469602324) (lf 141304358953151) (lf 141304358953151))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 7674674278363839266836) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 954875284275494988) (lf 1302559) (lf 1302559)) (node (lf 1564859) (lf 116558836432926) (lf 1564859) (lf 1564859)) (node (lf 2056395) (lf 1099000916034355242) (lf 2056395) (lf 2056395))) (node (node (lf 110512261111943) (lf 3277107) (lf 936849888300892216) (lf 110512261111943)) (node (lf 26940786663433) (lf 864770297587662864) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 1135023662652096556) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852597349) (lf 936836692550746120) (lf 7852597349) (lf 7852597349))) (node (node (lf 13892837519) (lf 3309933) (lf 9002947946860493013028) (lf 13892837519)) (node (lf 11879637135) (lf 9297915701458217795608) (lf 11879637135) (lf 11879637135)) (node (lf 8707854107422429315212) (lf 138551887888456) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 110016824868412175078228012) (lf 792721504743063564) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 116558434312324) (lf 105564055535644) (lf 8560118009296671146032) (lf 116558434312324)) (node (lf 16577355943) (lf 918836583665713180) (lf 16577355943) (lf 16577355943)) (node (lf 9002984002601856041108) (lf 1004392886789505044) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1693417238545760312) (lf 1153051256375050252) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 872488965) (lf 3244303) (lf 1153055654958497812) (lf 872488965)) (node (lf 123705863954585) (lf 15033983072) (lf 123705863954585) (lf 123705863954585)) (node (lf 175926222979120) (lf 7527172394363048755240) (lf 175926222979120) (lf 175926222979120)) (node (lf 15101305037) (lf 1062972119552196658) (lf 15101305037) (lf 15101305037))) (node (node (lf 7379454317793767399556) (lf 3522881) (lf 140753058922600) (lf 7379454317793767399556)) (node (lf 101716168335525) (lf 8265006115321614434320) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 8265069188806141919290) (lf 114912455614601) (lf 114912455614601)) (node (lf 16443547845) (lf 8560036922513145774088) (lf 16443547845) (lf 16443547845))) (node (node (lf 79724190736521) (lf 3375485) (lf 1153018272770555942) (lf 79724190736521)) (node (lf 1071953479747289230) (lf 7527136356769936703512) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 8781650092566125297806) (lf 123159127523406) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943823) (lf 8707601870102859120652) (lf 16040943823) (lf 16040943823))) (node (node (lf 1253401) (lf 756691603313459230) (lf 1153055656837546032) (lf 1253401)) (node (lf 3825541145) (lf 1008918473160097820) (lf 3825541145) (lf 3825541145)) (node (lf 1777815) (lf 116010423418930) (lf 1777815) (lf 1777815)) (node (lf 16846315707) (lf 8707691943194918322190) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 855775199403425830) (lf 13221601413)) (node (lf 417827) (lf 684626311150501904) (lf 417827) (lf 417827)) (node (lf 141300197630113) (lf 123156577386536) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457348688) (lf 140750642372676) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42332338626571) (lf 3539279) (lf 8707628904894762926116) (lf 42332338626571)) (node (lf 128104984289417) (lf 9298167898639304491024) (lf 128104984289417) (lf 128104984289417)) (node (lf 15772278987) (lf 9298059838636526469184) (lf 15772278987) (lf 15772278987)) (node (lf 9076870068535266164902) (lf 9002812823478508863496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 97317584773257) (lf 878304191582781456) (lf 6789203553321033809962) (lf 97317584773257)) (node (lf 105564995911824) (lf 123155503644696) (lf 105564995911824) (lf 105564995911824)) (node (lf 123709085573325) (lf 116009215262728) (lf 123709085573325) (lf 123709085573325)) (node (lf 8389566549) (lf 1153014972490792972) (lf 8389566549) (lf 8389566549))) (node (node (lf 101715094446217) (lf 112161125400620) (lf 1153055656971763762) (lf 101715094446217)) (node (lf 12550824107) (lf 8264898036627138740254) (lf 12550824107) (lf 12550824107)) (node (lf 794713) (lf 17181179987) (lf 794713) (lf 794713)) (node (lf 16980484317) (lf 6272631656766815633428) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1122313) (lf 3227943) (lf 801737501433020464) (lf 1122313)) (node (lf 10847144904496058220550) (lf 1143993478645252112) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111478853765) (lf 1008916274136809516) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925349) (lf 8707493781512778776584) (lf 1925349) (lf 1925349))) (node (node (lf 112159649513604) (lf 3440993) (lf 8707664933691781955620) (lf 112159649513604)) (node (lf 1053944578863022218) (lf 1134990677302804504) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 114912724082829) (lf 138551351017536) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040960235) (lf 1153055654153191432) (lf 16040960235) (lf 16040960235))) (node (node (lf 12013756563) (lf 878304192119652376) (lf 1153029268155433002) (lf 12013756563)) (node (lf 7852204069) (lf 864783491727163420) (lf 7852204069) (lf 7852204069)) (node (lf 1728707) (lf 1004392886252634124) (lf 1728707) (lf 1728707)) (node (lf 1040503) (lf 7674674273965792755724) (lf 1040503) (lf 1040503))) (node (node (lf 3959660571) (lf 1008913531800387648) (lf 9003074061943710777406) (lf 3959660571)) (node (lf 69823350956091) (lf 7379562407478526738462) (lf 69823350956091) (lf 69823350956091)) (node (lf 1007699) (lf 1098994318561935396) (lf 1007699) (lf 1007699)) (node (lf 9445881521099734106334) (lf 9002776801278559600660) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335429) (lf 3293443) (lf 8707718968091217477652) (lf 1335429)) (node (lf 10551960982613777367054) (lf 1144026468625399884) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325179) (lf 9298167906335885885470) (lf 17114325179) (lf 17114325179)) (node (lf 1810525) (lf 950360688256548912) (lf 1810525) (lf 1810525))) (node (node (lf 92919001325701) (lf 3506485) (lf 140749837697080) (lf 92919001325701)) (node (lf 57727112241161) (lf 1134986279256424464) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 16912449580) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693637) (lf 140748226887688) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854093) (lf 3342703) (lf 9003074047650059616292) (lf 26939175854093)) (node (lf 16040468623) (lf 918817891967926296) (lf 16040468623) (lf 16040468623)) (node (lf 100949364644900102929465414) (lf 116561923440716) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 138554371817700) (lf 936836692819181580) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1677910023) (lf 116553869975580) (lf 8707718983484380266544) (lf 1677910023)) (node (lf 1107986675349635222) (lf 1144016568389681180) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 729159) (lf 1062965520469164052) (lf 729159) (lf 729159)) (node (lf 8389615723) (lf 765699907113009166) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1409392645) (lf 3408145) (lf 801730904363253796) (lf 1409392645)) (node (lf 106113677861009) (lf 1135030264486920288) (lf 106113677861009) (lf 106113677861009)) (node (lf 17248559295) (lf 9371846801737359360040) (lf 17248559295) (lf 17248559295)) (node (lf 16980353229) (lf 140752455090226) (lf 16980353229) (lf 16980353229))) (node (node (lf 2885804043) (lf 3227973) (lf 6494001601647080685604) (lf 2885804043)) (node (lf 97318121824393) (lf 7822320286348798918672) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560262142083443769540) (lf 116560715481146) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892455) (lf 7674611221371986198536) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992841) (lf 3473789) (lf 1153022670817132582) (lf 88520417992841)) (node (lf 35737416605737) (lf 7822320290746845429784) (lf 35737416605737) (lf 35737416605737)) (node (lf 44535523156041) (lf 123159530176596) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 6494001588452941152268) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10330573011789929414664) (lf 1008895937332641822) (lf 1153022671622438962) (lf 10330573011789929414664)) (node (lf 106115288604825) (lf 954876376337989660) (lf 106115288604825) (lf 106115288604825)) (node (lf 1827015) (lf 107762877620292) (lf 1827015) (lf 1827015)) (node (lf 1711436586065756252) (lf 1153055654555844622) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 7231862348606289805445) (lf 3408159) (lf 1098969579281874982) (lf 7231862348606289805445)) (node (lf 1466531) (lf 7822104113566684741648) (lf 1466531) (lf 1466531)) (node (lf 1630403) (lf 139649252048936) (lf 1630403) (lf 1630403)) (node (lf 9445746397716005191888) (lf 1099008065611399276) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 42333143965709) (lf 3424597) (lf 6789194542823244169252) (lf 42333143965709)) (node (lf 8560081976655523119240) (lf 9372080975723843518480) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1679437) (lf 112163071557696) (lf 1679437) (lf 1679437)) (node (lf 128108608430249) (lf 7674701293364533772296) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 6493974569610265067656) (lf 1008895936393117712) (lf 8707664936990316838954) (lf 6493974569610265067656)) (node (lf 12550824083) (lf 9372080980121890029592) (lf 12550824083) (lf 12550824083)) (node (lf 123709085556937) (lf 1004399483054063624) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389566565) (lf 7231916387398939181068) (lf 8389566565) (lf 8389566565))) (node (node (lf 119307817394313) (lf 1597484) (lf 8707746009480191049784) (lf 119307817394313)) (node (lf 16845856939) (lf 837756396002181150) (lf 16845856939) (lf 16845856939)) (node (lf 729113) (lf 1004396186398179364) (lf 729113) (lf 729113)) (node (lf 14093884496544902529118) (lf 7010501419716539875348) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 40134926016521) (lf 3162411) (lf 1044931881311469616) (lf 40134926016521)) (node (lf 11342766215) (lf 7084261372214724771856) (lf 11342766215) (lf 11342766215)) (node (lf 8412634141899923931268) (lf 954875276826345516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925351) (lf 6493920521460625080328) (lf 1925351) (lf 1925351))) (node (node (lf 9961593089371192508422) (lf 3162467) (lf 7010591500505180471332) (lf 9961593089371192508422)) (node (lf 24741897609229) (lf 6862900447727854010392) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306155323589) (lf 8265060189303468556360) (lf 130306155323589) (lf 130306155323589)) (node (lf 16846282987) (lf 6051198665889813790732) (lf 16846282987) (lf 16846282987))) (node (node (lf 1946361877) (lf 918841536568459288) (lf 9003074050948594499626) (lf 1946361877)) (node (lf 1387172460663029796) (lf 11274616860) (lf 1387172460663029796) (lf 1387172460663029796)) (node (lf 64327135043605) (lf 950360685840629772) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023667) (lf 9002839847275296391180) (lf 2023667) (lf 2023667))) (node (node (lf 10671579283) (lf 1135014321366990912) (lf 9003074065242245660740) (lf 10671579283)) (node (lf 1432213955031851066) (lf 105563719991326) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1007643) (lf 950352991003951142) (lf 1007643) (lf 1007643)) (node (lf 9408965512754617893054) (lf 7010555462912068419604) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 1153029266679037972) (lf 1597575)) (node (lf 87421577519247) (lf 1008922877850550356) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 9372080983420424912926) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 1098994319367241776) (lf 6510321693) (lf 6510321693))) (node (node (lf 110511187435657) (lf 3506491) (lf 1062957274937262148) (lf 110511187435657)) (node (lf 31338833158153) (lf 7600896307069098344464) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874249) (lf 105565599039546) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 6789140484234552836104) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175837705) (lf 3408249) (lf 6789167522324991524902) (lf 26939175837705)) (node (lf 12819193999) (lf 1143997876691894296) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300559) (lf 9298167931624653324364) (lf 114912858300559) (lf 114912858300559)) (node (lf 138554371768524) (lf 1098966279404814348) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10671562903) (lf 123156241842204) (lf 9002893910262034235440) (lf 10671562903)) (node (lf 4362543145) (lf 1008911876090232860) (lf 4362543145) (lf 4362543145)) (node (lf 974919) (lf 122606553661476) (lf 974919) (lf 974919)) (node (lf 8523833403) (lf 1098966279539032078) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4630683653) (lf 3408153) (lf 1044925284241702948) (lf 4630683653)) (node (lf 864779649745617040) (lf 16912449603) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 12953526433) (lf 9371864816135868874792) (lf 12953526433) (lf 12953526433)) (node (lf 778271) (lf 1099000916973879352) (lf 778271) (lf 778271))) (node (node (lf 13624254603) (lf 3457353) (lf 8560036937906308562980) (lf 13624254603)) (node (lf 101716705222821) (lf 112159850332176) (lf 101716705222821) (lf 101716705222821)) (node (lf 8560262142083443769480) (lf 9298167921729048674362) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040927463) (lf 6789194527430081380360) (lf 16040927463) (lf 16040927463))) (node (node (lf 114909770817679) (lf 3383707) (lf 6567833617236861780010) (lf 114909770817679)) (node (lf 1369129474381414440) (lf 9298077831044803428376) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 44535523123217) (lf 139652204838996) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 6494019602851450667020) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330573028832560971784) (lf 1144001175226703902) (lf 9002893911361545863218) (lf 10330573028832560971784)) (node (lf 67624193450027) (lf 1144030862041055260) (lf 67624193450027) (lf 67624193450027)) (node (lf 1630359) (lf 127557510103144) (lf 1630359) (lf 1630359)) (node (lf 16980599029) (lf 801728704534691860) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 2617368583) (lf 3522847) (lf 828755800662409258) (lf 2617368583)) (node (lf 88255274378863047984037892) (lf 711647907975233552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904130) (lf 954865381221548076) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9445746397715736690848) (lf 140753864646772) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 8560081973902582349860) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 837753097467166744) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 9298086860234290741312) (lf 59928820162573) (lf 59928820162573)) (node (lf 1049465172316979368) (lf 8560226073697495678984) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7674638256168252850312) (lf 13087408144) (lf 7231952432688632627242) (lf 7674638256168252850312)) (node (lf 1089973376418857106) (lf 900806791724777500) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1008921229322191048) (lf 1062965519663857672) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1135041812513980628) (lf 1153018271025725452) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7969714099905612644488) (lf 900827140340645946) (lf 8707908139066776682552) (lf 7969714099905612644488)) (node (lf 1573050) (lf 10603560990) (lf 1573050) (lf 1573050)) (node (lf 15101272265) (lf 1004400584444756004) (lf 15101272265) (lf 15101272265)) (node (lf 115457101795695841518534718) (lf 1153011674492731412) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 79791760605869319544422404) (lf 3326251) (lf 828760198708920370) (lf 79791760605869319544422404)) (node (lf 1892519) (lf 756683905188560912) (lf 1892519) (lf 1892519)) (node (lf 5302198343) (lf 1144026463994478636) (lf 5302198343) (lf 5302198343)) (node (lf 1990891) (lf 9002677715489687502856) (lf 1990891) (lf 1990891))) (node (node (lf 9731956871) (lf 3342691) (lf 9002839860469435924516) (lf 9731956871)) (node (lf 59926672416805) (lf 86871619387416) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960629957) (lf 9371873840927309676616) (lf 130306960629957) (lf 130306960629957)) (node (lf 15772246187) (lf 6789068428839538032652) (lf 15772246187) (lf 15772246187))) (node (node (lf 5704491029) (lf 1008913529116033048) (lf 7010564485504485965872) (lf 5704491029)) (node (lf 12416606375) (lf 109955994976284) (lf 12416606375) (lf 12416606375)) (node (lf 102762974708232082422267924) (lf 950367282910494732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 7986815033) (lf 1153025967607234572) (lf 7986815033) (lf 7986815033))) (node (node (lf 12550627467) (lf 927851487487967304) (lf 1153051260938453072) (lf 12550627467)) (node (lf 106115691405471) (lf 109961766567966) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810635) (lf 950357389318963242) (lf 1810635) (lf 1810635)) (node (lf 141304224555201) (lf 9002803822876323872788) (lf 141304224555201) (lf 141304224555201)))))) (node (node (node (node (node (lf 155653) (lf 141304157438144) (lf 8707664924895688933396) (lf 155653)) (node (lf 1279072873654468620) (lf 13423370312) (lf 9003083094431732973676) (lf 1279072873654468620)) (node (lf 12953575583) (lf 113260301500446) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 1044951123436044330) (lf 1728715) (lf 1728715))) (node (node (lf 110510650499207) (lf 3162419) (lf 140749435043890) (lf 110510650499207)) (node (lf 22542605918217) (lf 92368640737296) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 1144027563506122796) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 792721504474628104) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13892706443) (lf 3178861) (lf 1153029267752779812) (lf 13892706443)) (node (lf 11879669903) (lf 7822176175558769311768) (lf 11879669903) (lf 11879669903)) (node (lf 8117504253868195217548) (lf 123158724870216) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13429788191944845590604) (lf 738678309214519308) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 116558434312338) (lf 13086588956) (lf 1153019372953288752) (lf 116558434312338)) (node (lf 16577405095) (lf 360476) (lf 16577405095) (lf 16577405095)) (node (lf 9003002018649834406084) (lf 116009215361044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1693418338862694456) (lf 8707908114877520871436) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1597587) (lf 3178765) (lf 1153049057888632852) (lf 1597587)) (node (lf 8191210140077751713934) (lf 1135023667417153620) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028280) (lf 7822284270745919422504) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241755165) (lf 1004403883919212594) (lf 6241755165) (lf 6241755165))) (node (node (lf 7379454313395251101828) (lf 3440961) (lf 1098992669026058320) (lf 7379454313395251101828)) (node (lf 57727649128457) (lf 7379562399781945344016) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 9298059835337991585850) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443613413) (lf 6494001586253917896712) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035389073414974177288) (lf 3539321) (lf 8560081975002093977638) (lf 10035389073414974177288)) (node (lf 16040386703) (lf 102264782405656) (lf 16040386703) (lf 16040386703)) (node (lf 131405532684431) (lf 8265096221399022469198) (lf 131405532684431) (lf 131405532684431)) (node (lf 1648378493627318350) (lf 6789140486433576091660) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 10671546503) (lf 1597468) (lf 1153049059767681072) (lf 10671546503)) (node (lf 466969) (lf 13422362652) (lf 466969) (lf 466969)) (node (lf 1827033) (lf 116010289201200) (lf 1827033) (lf 1827033)) (node (lf 17114816755) (lf 6789167509130851991566) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 765703206855852070) (lf 13221568645)) (node (lf 303139) (lf 684626310076760080) (lf 303139) (lf 303139)) (node (lf 106115288670369) (lf 116559507521576) (lf 106115288670369) (lf 106115288670369)) (node (lf 1843297) (lf 140752455188542) (lf 1843297) (lf 1843297))) (node (node (lf 13624500363) (lf 3408207) (lf 7010528450110397169700) (lf 13624500363)) (node (lf 128104447385737) (lf 9371873810140984098832) (lf 128104447385737) (lf 128104447385737)) (node (lf 13893214411) (lf 7600959383852160712768) (lf 13893214411) (lf 13893214411)) (node (lf 16040911015) (lf 1153018270757289992) (lf 16040911015) (lf 16040911015))) (node (node (lf 97317584773261) (lf 139651063988259) (lf 8707655929791062081578) (lf 97317584773261)) (node (lf 11879653521) (lf 116558433779736) (lf 11879653521) (lf 11879653521)) (node (lf 53331750363153) (lf 139654889193596) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 8560054939110678544396) (lf 2007157) (lf 2007157))) (node (node (lf 88520954912905) (lf 11274616867) (lf 9003074055346641010738) (lf 88520954912905)) (node (lf 12819325099) (lf 1144052852273938460) (lf 12819325099) (lf 12819325099)) (node (lf 729173) (lf 134151156957267) (lf 729173) (lf 729173)) (node (lf 17249050845) (lf 1062937482922655764) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 13355835527) (lf 3326245) (lf 1071950180540858410) (lf 13355835527)) (node (lf 125355399856260) (lf 1008885487810871312) (lf 125355399856260) (lf 125355399856260)) (node (lf 125907840344261) (lf 918844280247222316) (lf 125907840344261) (lf 125907840344261)) (node (lf 942187) (lf 6493884492663606050824) (lf 942187) (lf 942187))) (node (node (lf 918813498284261508) (lf 3318163) (lf 7010564478907416199204) (lf 918813498284261508)) (node (lf 10994736881380117200906) (lf 954846689523630104) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344827939107644646129676) (lf 123158187999296) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449976939) (lf 1153049057083326472) (lf 7449976939) (lf 7449976939))) (node (node (lf 10403094675) (lf 89620398571544) (lf 9002866885365735079978) (lf 10403094675)) (node (lf 7852154917) (lf 1134993975837704220) (lf 7852154917) (lf 7852154917)) (node (lf 1008921229187940496) (lf 116009215295500) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 138554908639444) (lf 1153019370537369612) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 1269787) (lf 954868685058244672) (lf 1153052358839484472) (lf 1269787)) (node (lf 2064576) (lf 102265185058846) (lf 2064576) (lf 2064576)) (node (lf 1007709) (lf 950367284521107492) (lf 1007709) (lf 1007709)) (node (lf 141304358887615) (lf 6789167512429386874900) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1106053) (lf 3227907) (lf 8707691946493453205524) (lf 1106053)) (node (lf 10551960965571011592206) (lf 1008918479804039244) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12819325087) (lf 9298113863140357341214) (lf 12819325087) (lf 12819325087)) (node (lf 1663131) (lf 140751649718314) (lf 1663131) (lf 1663131))) (node (node (lf 84122371432581) (lf 3309875) (lf 1044936279357980728) (lf 84122371432581)) (node (lf 57727649128487) (lf 900799095143497744) (lf 57727649128487) (lf 57727649128487)) (node (lf 1646665) (lf 1144030862041055276) (lf 1646665) (lf 1646665)) (node (lf 7047258181) (lf 1044923083607834632) (lf 7047258181) (lf 7047258181))) (node (node (lf 7600770206283894702214) (lf 3342701) (lf 1153035864822644772) (lf 7600770206283894702214)) (node (lf 16040468647) (lf 9371702677753190219800) (lf 16040468647) (lf 16040468647)) (node (lf 8707854109071898083468) (lf 139651399532616) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 801728703997820940) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1237015) (lf 107215269134364) (lf 8707691961886615994416) (lf 1237015)) (node (lf 855785096216887446) (lf 927843783054671900) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9003002017000365523092) (lf 950352989795991572) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 1153052355886694412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1409359877) (lf 3293455) (lf 747687708834709540) (lf 1409359877)) (node (lf 106113677910161) (lf 1135030259721961507) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575609) (lf 7600959370658021179432) (lf 12953575609) (lf 12953575609)) (node (lf 16980386013) (lf 1098994319501459506) (lf 16980386013) (lf 16980386013))) (node (node (lf 1138699) (lf 3547567) (lf 1099008062188847212) (lf 1138699)) (node (lf 92919941079177) (lf 105562780467216) (lf 92919941079177) (lf 92919941079177)) (node (lf 128106595147913) (lf 113262180548666) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 6494019600652427411464) (lf 16443547813) (lf 16443547813))) (node (node (lf 88520417992845) (lf 3391869) (lf 9002812839971183280166) (lf 88520417992845)) (node (lf 1071961176731369614) (lf 7822284261949826400280) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 8781650092566125265038) (lf 9298167932724164952142) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773452495) (lf 9002749775282748817420) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 31337759301653) (lf 864780749256523806) (lf 7674674294856513683506) (lf 31337759301653)) (node (lf 12953526441) (lf 13690830876) (lf 12953526441) (lf 12953526441)) (node (lf 1728711) (lf 122607493185586) (lf 1728711) (lf 1728711)) (node (lf 16846250171) (lf 9002839848374808018958) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 936839992696242214) (lf 11074183301)) (node (lf 1351843) (lf 6862873421732043227152) (lf 1351843) (lf 1351843)) (node (lf 9445602264933327044768) (lf 9298167911833444024360) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1585320401457315920) (lf 140751649931332) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42333143932939) (lf 3244369) (lf 9002776810074652622884) (lf 42333143932939)) (node (lf 128105521160329) (lf 9371954874934276915216) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893197963) (lf 9371846814931498893376) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 7674674271766769500168) (lf 1908841) (lf 1908841))) (node (node (lf 114909770817673) (lf 864780748316999696) (lf 7010564482205951082538) (lf 114909770817673)) (node (lf 1466419) (lf 9371954879332323426328) (lf 1466419) (lf 1466419)) (node (lf 114912858316945) (lf 122606285029384) (lf 114912858316945) (lf 114912858316945)) (node (lf 1024117) (lf 6567833600744187363340) (lf 1024117) (lf 1024117))) (node (node (lf 119307280490633) (lf 112163272884268) (lf 7231979461982978293816) (lf 119307280490633)) (node (lf 12550824091) (lf 92369580261406) (lf 12550824091) (lf 12550824091)) (node (lf 6510288921) (lf 17181597856) (lf 6510288921) (lf 6510288921)) (node (lf 9445872513900345131228) (lf 6493992585651732906004) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 40134925950981) (lf 3260711) (lf 828759099197292592) (lf 40134925950981)) (node (lf 10847144904496058220550) (lf 6198817656675055681552) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 125908377247941) (lf 13422362668) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990885) (lf 1152998479547695112) (lf 1990885) (lf 1990885))) (node (node (lf 112159850864772) (lf 3490145) (lf 8781451909986754379812) (lf 112159850864772)) (node (lf 26941055131685) (lf 1143997876691763224) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 139650862661696) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846266603) (lf 6789041407241773760524) (lf 16846266603) (lf 16846266603))) (node (node (lf 7748434236364146507923) (lf 864780748853870616) (lf 8707908131370195288106) (lf 7748434236364146507923)) (node (lf 7852204053) (lf 900812289282998300) (lf 7852204053) (lf 7852204053)) (node (lf 1990867) (lf 950350790235832332) (lf 1990867) (lf 1990867)) (node (lf 974951) (lf 8560117989505461846028) (lf 974951) (lf 974951))) (node (node (lf 2080595987) (lf 12886237248) (lf 1153051259730493502) (lf 2080595987)) (node (lf 69823350956063) (lf 7527136360068471586846) (lf 69823350956063) (lf 69823350956063)) (node (lf 679963) (lf 1099000915631702052) (lf 679963) (lf 679963)) (node (lf 9445881521099733975230) (lf 1153014973027663892) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 3326211) (lf 1153025968144105492) (lf 1597573)) (node (lf 88521357615247) (lf 13826023502) (lf 88521357615247) (lf 88521357615247)) (node (lf 140200551866527) (lf 9371954882630858309662) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510321749) (lf 1004403883784994864) (lf 6510321749) (lf 6510321749))) (node (node (lf 110511187370117) (lf 3522869) (lf 1044939577892864062) (lf 110511187370117)) (node (lf 31339370061861) (lf 1143993478645383184) (lf 31339370061861) (lf 31339370061861)) (node (lf 57729796874309) (lf 17046683692) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 6125057697579801018376) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 3482023) (lf 1153051257985663012) (lf 44531361898509)) (node (lf 12819194023) (lf 1008889885857513496) (lf 12819194023) (lf 12819194023)) (node (lf 100948774286038799349235726) (lf 9298113888429124780108) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307833233612) (lf 1044923083876270092) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 2080563219) (lf 116559171977244) (lf 9002866888664269963312) (lf 2080563219)) (node (lf 1107989974287171734) (lf 900825483422728220) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 974937) (lf 140751649538068) (lf 974937) (lf 974937)) (node (lf 8389615675) (lf 792721504877281294) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 828752502127525924) (lf 2483134469)) (node (lf 123705863905425) (lf 1144037463741677664) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197744825) (lf 7822338313941447966760) (lf 141300197744825) (lf 141300197744825)) (node (lf 794719) (lf 1062965522885083192) (lf 794719) (lf 794719))) (node (node (lf 9597722763) (lf 3293509) (lf 6567788577942053109796) (lf 9597722763)) (node (lf 128104984289447) (lf 8265042144118633463824) (lf 128104984289447) (lf 128104984289447)) (node (lf 7969930299079227113608) (lf 9298113878533520130106) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449944167) (lf 8707628889501600137224) (lf 7449944167) (lf 7449944167))) (node (node (lf 97316511015049) (lf 3506557) (lf 8560226090190170095654) (lf 97316511015049)) (node (lf 26941055115281) (lf 109961363914776) (lf 26941055115281) (lf 26941055115281)) (node (lf 53331750412365) (lf 9298167936022699835476) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 6789149493632830849036) (lf 1990771) (lf 1990771))) (node (node (lf 10330573028832560988180) (lf 10940039198) (lf 8707718984583891894322) (lf 10330573028832560988180)) (node (lf 105565532782744) (lf 13825064988) (lf 105565532782744) (lf 105565532782744)) (node (lf 2023647) (lf 116011631378500) (lf 2023647) (lf 2023647)) (node (lf 1711436586065690716) (lf 738678309751390228) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 140748629737510) (lf 1006706695)) (node (lf 1351717) (lf 8264825971336519286800) (lf 1351717) (lf 1351717)) (node (lf 1663171) (lf 9372080988917983051816) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 1099008066416705644) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 42334217707533) (lf 3473749) (lf 7010555471708161441828) (lf 42334217707533)) (node (lf 8560118005452542083208) (lf 711652306021744664) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551710733) (lf 9298077853035035983936) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 1153025967338799112) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7674566190327676371080) (lf 1008913528579162128) (lf 9002812842170206535722) (lf 7674566190327676371080)) (node (lf 16308986035) (lf 756691601501437980) (lf 16308986035) (lf 16308986035)) (node (lf 114912724066449) (lf 1004403881100640264) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389566549) (lf 8560081960708442816524) (lf 8389566549) (lf 8389566549))) (node (node (lf 119309428072601) (lf 139648916504620) (lf 8707800052675719594040) (lf 119309428072601)) (node (lf 102816351084699) (lf 918821190502809630) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 950356289404665892) (lf 15101272277) (lf 15101272277)) (node (lf 14093884496544902398014) (lf 7674584206371291693076) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 40134926082057) (lf 3195179) (lf 1062946279820984368) (lf 40134926082057)) (node (lf 11342766215) (lf 7526983229984559317008) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 1008918473160097836) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1990887) (lf 6789068426640514777096) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 3195235) (lf 7674674287159932289060) (lf 87420906365067)) (node (lf 59926403964965) (lf 7084261376612771282968) (lf 59926403964965) (lf 59926403964965)) (node (lf 114912724033677) (lf 112163608428616) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040943819) (lf 6272559594774731063308) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190542357) (lf 954852741401444376) (lf 1153051258388316202) (lf 46731190542357)) (node (lf 1387172460663029780) (lf 1134999473395925020) (lf 1387172460663029780) (lf 1387172460663029780)) (node (lf 102762974726248130400632900) (lf 1004403881369075724) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783975) (lf 1153022669072302092) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 1144019869408149568) (lf 1153051260133146692) (lf 10671579275)) (node (lf 1432213954964701214) (lf 9298023791147809767454) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 104576584825608356753915930) (lf 1062965521677123622) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 141304359002337) (lf 7231916391796985692180) (lf 141304359002337) (lf 141304359002337))))) (node (node (node (node (lf 1204363) (lf 3211529) (lf 8560226080294565445652) (lf 1204363)) (node (lf 8191075032088930599054) (lf 14227767331) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 17114325151) (lf 11274649640) (lf 17114325151) (lf 17114325151)) (node (lf 6241820749) (lf 1099000916437008432) (lf 6241820749) (lf 6241820749))) (node (node (lf 110512261177481) (lf 3244351) (lf 1098986071956291652) (lf 110512261177481)) (node (lf 57728185999397) (lf 8264979093723850162192) (lf 57728185999397) (lf 57728185999397)) (node (lf 99135754527527676485877828) (lf 9298023806540972556346) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 7010501413119470108680) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361882121) (lf 3424633) (lf 8707628905994274553894) (lf 44531361882121)) (node (lf 16040583339) (lf 7379535382582227583000) (lf 16040583339) (lf 16040583339)) (node (lf 131405666967751) (lf 9371954907919625748556) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 140748226920460) (lf 1957999) (lf 1957999))) (node (node (lf 10268893319) (lf 123158389325852) (lf 1153029268558086192) (lf 10268893319)) (node (lf 4362543129) (lf 12885426204) (lf 4362543129) (lf 4362543129)) (node (lf 581655) (lf 116009618112550) (lf 581655) (lf 581655)) (node (lf 17114833147) (lf 140748226936846) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 4630814725) (lf 3424537) (lf 1062939682751217700) (lf 4630814725)) (node (lf 1008894837821472912) (lf 16913031292) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 17248559289) (lf 8265069178910537269288) (lf 17248559289) (lf 17248559289)) (node (lf 1843423) (lf 140751649833016) (lf 1843423) (lf 1843423))) (node (node (lf 10403045515) (lf 3391821) (lf 1153012775078117412) (lf 10403045515)) (node (lf 97318121808009) (lf 9298077826646756917264) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 9371954898024021098554) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16577798375) (lf 7674638242969750470664) (lf 16577798375) (lf 16577798375))) (node (node (lf 114910844559503) (lf 3408255) (lf 6789194546121779052586) (lf 114910844559503)) (node (lf 1369121227708629008) (lf 9371864807339775852568) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 53331750412305) (lf 9372081013107238862932) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 6567806579146423091212) (lf 16443662515) (lf 16443662515))) (node (node (lf 88520954929301) (lf 1144001175226966046) (lf 9002947954557074407474) (lf 88520954929301)) (node (lf 11585104751532957909018) (lf 15033171996) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2023575) (lf 127558315409512) (lf 2023575) (lf 2023575)) (node (lf 16980599021) (lf 828750302298963988) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 882798996190953514) (lf 9597689991)) (node (lf 125905424130181) (lf 79167790219280) (lf 125905424130181) (lf 125905424130181)) (node (lf 97926681079912863791333380) (lf 1008908577555300396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 140753864745076) (lf 843877) (lf 843877))) (node (node (lf 81000834017453136196747268) (lf 3408215) (lf 8707655926492527198244) (lf 81000834017453136196747268)) (node (lf 10994520700901422022666) (lf 864774695634042904) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 59928551661581) (lf 8265096213702441074752) (lf 59928551661581) (lf 59928551661581)) (node (lf 1049465172316979368) (lf 8707800026287440527368) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7674638256168252833928) (lf 1135014318145765392) (lf 8560118005998136262698) (lf 7674638256168252833928)) (node (lf 3825623077) (lf 918821190502694940) (lf 3825623077) (lf 3825623077)) (node (lf 8265082710607389065360) (lf 140752454746120) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 138554908754148) (lf 6789203536828359393292) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7969822190145161576596) (lf 1008908582051905594) (lf 1153049060304551992) (lf 7969822190145161576596)) (node (lf 16913006778) (lf 1134993975837818910) (lf 16913006778) (lf 16913006778)) (node (lf 15101272217) (lf 950360687451242532) (lf 15101272217) (lf 15101272217)) (node (lf 141304358985975) (lf 6494001592850987663380) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 79791760605869320014209030) (lf 3178801) (lf 936846589766008882) (lf 79791760605869320014209030)) (node (lf 15503515783) (lf 6862945479326081286160) (lf 15503515783) (lf 15503515783)) (node (lf 6912860231) (lf 954876376337989676) (lf 6912860231) (lf 6912860231)) (node (lf 1925315) (lf 1153002877594271752) (lf 1925315) (lf 1925315))) (node (node (lf 10671497359) (lf 3211625) (lf 1153022670682914852) (lf 10671497359)) (node (lf 59926672416781) (lf 9297870665461944008728) (lf 59926672416781) (lf 59926672416781)) (node (lf 121509793800333) (lf 8265096218100487585864) (lf 121509793800333) (lf 121509793800333)) (node (lf 9224444023324234301610) (lf 7010429357724455305228) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 117108257235091) (lf 10939990040) (lf 7231925414389403238448) (lf 117108257235091)) (node (lf 12416606359) (lf 112155286667292) (lf 12416606359) (lf 12416606359)) (node (lf 119311307415701) (lf 1044951121422778380) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852597337) (lf 8707745985290935238668) (lf 7852597337) (lf 7852597337))) (node (node (lf 837756402512576650) (lf 954873085252239432) (lf 1153055658985029712) (lf 837756402512576650)) (node (lf 140200686117051) (lf 9298059819944828796958) (lf 140200686117051) (lf 140200686117051)) (node (lf 2056413) (lf 950360687853895722) (lf 2056413) (lf 2056413)) (node (lf 141304291885280) (lf 1153018271562596372) (lf 141304291885280) (lf 141304291885280)))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 9002812830075578630164) (lf 90119)) (node (lf 10478164980977407000588) (lf 1135017070347386952) (lf 1153055660864077932) (lf 10478164980977407000588)) (node (lf 17114341567) (lf 9298086841542593069086) (lf 17114341567) (lf 17114341567)) (node (lf 2056403) (lf 1062965521945559082) (lf 2056403) (lf 2056403))) (node (node (lf 92919001325703) (lf 3195187) (lf 855785095008075832) (lf 92919001325703)) (node (lf 57727112241189) (lf 9371702673355143708688) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165191) (lf 1008922871206674476) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 828750301493657608) (lf 1876069) (lf 1876069))) (node (node (lf 10671480967) (lf 3195245) (lf 8560226089090658467876) (lf 10671480967)) (node (lf 16040468651) (lf 8264898033328603856920) (lf 16040468651) (lf 16040468651)) (node (lf 8707800064226900869260) (lf 9298167929425630068808) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429788191944845590572) (lf 747685508469276684) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 954846693886673028) (lf 102265520603164) (lf 7010591507102250238000) (lf 954846693886673028)) (node (lf 12819259559) (lf 138546786959388) (lf 12819259559) (lf 12819259559)) (node (lf 8117540287063797563540) (lf 122606285127700) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13872483031964266987576) (lf 1153049057351761932) (lf 13872483031964266987576) (lf 13872483031964266987576)))) (node (node (node (lf 7158066364012550996100) (lf 3244301) (lf 9003074038853966594068) (lf 7158066364012550996100)) (node (lf 88521357598865) (lf 1144030866671910996) (lf 88521357598865) (lf 88521357598865)) (node (lf 175926223028272) (lf 8265006128515753967656) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369885) (lf 950367285460631602) (lf 8389369885) (lf 8389369885))) (node (node (lf 7379454317793297612932) (lf 3473729) (lf 1062977066146562152) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 7527136352371890192400) (lf 57728185999369) (lf 57728185999369)) (node (lf 128106595147973) (lf 8265060181606887161914) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676933) (lf 6789149491433807593480) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605750796) (lf 3187075) (lf 8707655927592038826022) (lf 10035389090457605750796)) (node (lf 855780697633505422) (lf 9297996766251510611992) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 8781650092566125297862) (lf 116562057658446) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 7010501415318493364236) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1302679) (lf 138551552344092) (lf 9003074054247129382960) (lf 1302679)) (node (lf 4362543145) (lf 1144024264971190300) (lf 4362543145) (lf 4362543145)) (node (lf 1777863) (lf 122607358967856) (lf 1777863) (lf 1777863)) (node (lf 17114816747) (lf 8707664921597154050062) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 792724804620124198) (lf 10000375941)) (node (lf 319523) (lf 5829855753602429288464) (lf 319523) (lf 319523)) (node (lf 141300197695665) (lf 9298113868637915480104) (lf 141300197695665) (lf 141300197695665)) (node (lf 12986944728738600517712) (lf 1062965523690389572) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7453250302387237781643) (lf 3440975) (lf 7231889378995314442276) (lf 7453250302387237781643)) (node (lf 101716705222793) (lf 116557896908816) (lf 101716705222793) (lf 101716705222793)) (node (lf 15772262603) (lf 7822320312737077985344) (lf 15772262603) (lf 15772262603)) (node (lf 16577781927) (lf 7674647250169005228040) (lf 16577781927) (lf 16577781927))) (node (node (lf 114909770817677) (lf 878285499884830736) (lf 9002803834970951778346) (lf 114909770817677)) (node (lf 12953460881) (lf 9298113859841822457880) (lf 12953460881) (lf 12953460881)) (node (lf 12396576851988690042896) (lf 950336496316022792) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 958579) (lf 8707628891700623392780) (lf 958579) (lf 958579))) (node (node (lf 101715631349909) (lf 11274838056) (lf 1153051258925187122) (lf 101715631349909)) (node (lf 12819325083) (lf 6862945487022662680606) (lf 12819325083) (lf 12819325083)) (node (lf 5973385241) (lf 134154579869812) (lf 5973385241) (lf 5973385241)) (node (lf 16980549869) (lf 1098966279941685268) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 13356032135) (lf 3162407) (lf 1098971778305130538) (lf 13356032135)) (node (lf 1324080283297005574) (lf 9663905808) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 112713432342661) (lf 927851479636181036) (lf 112713432342661) (lf 112713432342661)) (node (lf 106994141370981130044981282) (lf 6789032397843495747592) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918813498284261508) (lf 3375457) (lf 7231925407792333471780) (lf 918813498284261508)) (node (lf 12550758539) (lf 1008889885857382424) (lf 12550758539) (lf 12550758539)) (node (lf 114912724082885) (lf 9298167925027583557696) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742763) (lf 9003074032256896827400) (lf 7315742763) (lf 7315742763))) (node (node (lf 12013707411) (lf 107212584615960) (lf 1153025969620500522) (lf 12013707411)) (node (lf 7852154901) (lf 1144001175226662940) (lf 7852154901) (lf 7852154901)) (node (lf 696403) (lf 122606285062156) (lf 696403) (lf 696403)) (node (lf 2023543) (lf 7010591487311040937996) (lf 2023543) (lf 2023543))) (node (node (lf 2080612379) (lf 954870336271843392) (lf 1153055657374416952) (lf 2080612379)) (node (lf 1564735) (lf 9297996769550045495326) (lf 1564735) (lf 1564735)) (node (lf 761883) (lf 1062965521542905892) (lf 761883) (lf 761883)) (node (lf 140204578889967) (lf 7010528441314304147476) (lf 140204578889967) (lf 140204578889967))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 9002839851673342902292) (lf 1138821)) (node (lf 10551960982613777399830) (lf 13691805772) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 17114325179) (lf 9371900839435329765406) (lf 17114325179) (lf 17114325179)) (node (lf 2056347) (lf 140752455024682) (lf 2056347) (lf 2056347))) (node (node (lf 92918464454789) (lf 3391797) (lf 1062950677867495480) (lf 92918464454789)) (node (lf 31338833174537) (lf 918813493921415184) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259987013) (lf 15033172012) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258149) (lf 1062937482117349384) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3162479) (lf 9003056033251550101540) (lf 1187857)) (node (lf 12819243151) (lf 837753097467297816) (lf 12819243151) (lf 12819243151)) (node (lf 1695823) (lf 113263388508236) (lf 1695823) (lf 1695823)) (node (lf 139104127590605) (lf 828750301762093068) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1677910035) (lf 109964249595932) (lf 9002839867066505691184) (lf 1677910035)) (node (lf 1107989974287270054) (lf 1008908577555300380) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 729171) (lf 950356288330924052) (lf 729171) (lf 729171)) (node (lf 8523849851) (lf 1153055654421626892) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 2483101701) (lf 3326223) (lf 765702107344224292) (lf 2483101701)) (node (lf 123705863954577) (lf 1135030262339436640) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575601) (lf 7822320299542938452008) (lf 12953575601) (lf 12953575601)) (node (lf 14832804045) (lf 1099000916571226162) (lf 14832804045) (lf 14832804045))) (node (node (lf 1006739467) (lf 3178821) (lf 140753327358060) (lf 1006739467)) (node (lf 128104447402149) (lf 9298023783451228373008) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107132035269) (lf 9298086856935755857978) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 6567806576947399835656) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015053) (lf 3416479) (lf 8560118003799113007142) (lf 97316511015053)) (node (lf 1071961176731336846) (lf 8265006119719660945432) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092016033906830) (lf 138552290541646) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718439) (lf 1153011673955860492) (lf 17114718439) (lf 17114718439))) (node (node (lf 31337759285257) (lf 954849988058570782) (lf 8707691962986127622194) (lf 31337759285257)) (node (lf 12953526425) (lf 1135019264605519900) (lf 12953526425) (lf 12953526425)) (node (lf 2023635) (lf 116010826072120) (lf 2023635) (lf 2023635)) (node (lf 2072701) (lf 7674701296663068655630) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 1044926383753330726) (lf 13221666949)) (node (lf 1368227) (lf 7084234350616960499728) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 9371954888128416448552) (lf 565315) (lf 565315)) (node (lf 141302345441441) (lf 1062977069569114216) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 15944059559941) (lf 3375445) (lf 1153014974101405732) (lf 15944059559941)) (node (lf 6789194545579406164104) (lf 138548129792016) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 15772246155) (lf 7822338327135587500096) (lf 15772246155) (lf 15772246155)) (node (lf 7047028777) (lf 8707691939896383438856) (lf 7047028777) (lf 7047028777))) (node (node (lf 114910844559497) (lf 900827137522073616) (lf 7231925411090868355114) (lf 114910844559497)) (node (lf 3959840787) (lf 138548666662936) (lf 3959840787) (lf 3959840787)) (node (lf 123709085573321) (lf 1004392885984198664) (lf 123709085573321) (lf 123709085573321)) (node (lf 958565) (lf 6789194529629104635916) (lf 958565) (lf 958565))) (node (node (lf 119309428007061) (lf 116561319460908) (lf 8707718987882426777656) (lf 119309428007061)) (node (lf 16845856947) (lf 9297915704756752678942) (lf 16845856947) (lf 16845856947)) (node (lf 729161) (lf 17181696160) (lf 729161) (lf 729161)) (node (lf 2089087) (lf 6567779561946705330196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 22541666230281) (lf 3309863) (lf 882802294725836848) (lf 22541666230281)) (node (lf 1324114368157466630) (lf 711647908914774032) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 117111747289221) (lf 1144024264971190316) (lf 117111747289221) (lf 117111747289221)) (node (lf 1876163) (lf 720654014831771656) (lf 1876163) (lf 1876163))) (node (node (lf 1171471) (lf 3514795) (lf 9002812838871671652388) (lf 1171471)) (node (lf 26941055131661) (lf 6198817661073102192664) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 9372081002112122585152) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726091) (lf 1152999579327774732) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 878307490654584856) (lf 9003056036550084984874) (lf 1220629)) (node (lf 7852040213) (lf 954855485616750620) (lf 7852040213) (lf 7852040213)) (node (lf 1728659) (lf 950352989259120652) (lf 1728659) (lf 1728659)) (node (lf 8523800679) (lf 8707691942095406694412) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080595979) (lf 13087801408) (lf 1153055657777070142) (lf 2080595979)) (node (lf 69823216705567) (lf 7822284265248361283614) (lf 69823216705567) (lf 69823216705567)) (node (lf 1007691) (lf 140751649669156) (lf 1007691) (lf 1007691)) (node (lf 9445881521099197104318) (lf 6567833605142233874452) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 8707745989688981749780) (lf 1138823)) (node (lf 105014166282395) (lf 1008922871206674467) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564831) (lf 138549069316126) (lf 1564831) (lf 1564831)) (node (lf 6510321741) (lf 950367285326413872) (lf 6510321741) (lf 6510321741))) (node (node (lf 110512261111941) (lf 3359035) (lf 140750240350270) (lf 110512261111941)) (node (lf 26940786647049) (lf 7084387473004291375120) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 1144052852273938476) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 6493992579054663139336) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854089) (lf 3252619) (lf 1153055656032239652) (lf 26939175854089)) (node (lf 11476983951) (lf 10200907800) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465358) (lf 9371900864724097204300) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 138554371817676) (lf 1062937482385784844) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 2080563207) (lf 116553870237724) (lf 1153025970023153712) (lf 2080563207)) (node (lf 1107989973884518550) (lf 918839882200645660) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 729111) (lf 140752454844436) (lf 729111) (lf 729111)) (node (lf 8523833459) (lf 828750301896310798) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 4630618117) (lf 3522833) (lf 882795697656070180) (lf 4630618117)) (node (lf 123708011454617) (lf 16912449571) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691323553) (lf 8265060171711282511912) (lf 106115691323553) (lf 106115691323553)) (node (lf 778319) (lf 1062972119954849848) (lf 778319) (lf 778319))) (node (node (lf 10403029131) (lf 3342661) (lf 6789149506826970382372) (lf 10403029131)) (node (lf 101716168335497) (lf 109960827043856) (lf 101716168335497) (lf 101716168335497)) (node (lf 8560226109437932765320) (lf 9371900854828492554298) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274535) (lf 1153014972222357512) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697059465) (lf 3539325) (lf 1153049059096592422) (lf 114908697059465)) (node (lf 35737416605713) (lf 9371846792941266337816) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535523155985) (lf 9371954912317672259668) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 8707610877302113878028) (lf 7852679219) (lf 7852679219))) (node (node (lf 84628054252196339615170568) (lf 13087522846) (lf 1153025970157371442) (lf 84628054252196339615170568)) (node (lf 1531963) (lf 1008922871206674460) (lf 1531963) (lf 1531963)) (node (lf 1826967) (lf 116012436684880) (lf 1826967) (lf 1826967)) (node (lf 1711436585663037532) (lf 765699907515662356) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2617319431) (lf 3473695) (lf 792727003643379754) (lf 2617319431)) (node (lf 3020234789) (lf 83572547584016) (lf 3020234789) (lf 3020234789)) (node (lf 1613893) (lf 900822184887795756) (lf 1613893) (lf 1613893)) (node (lf 9445746397716005191840) (lf 140753327874156) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 42334217805837) (lf 3490133) (lf 7231916400593078714404) (lf 42334217805837)) (node (lf 8560118009301034123400) (lf 756688302966538264) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 59928820162629) (lf 9371864829330008408128) (lf 59928820162629) (lf 59928820162629)) (node (lf 128108541542600) (lf 7674728314962298044424) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7674638247921714299016) (lf 10939924496) (lf 1153019372550635562) (lf 7674638247921714299016)) (node (lf 16308920467) (lf 86864371630108) (lf 16308920467) (lf 16308920467)) (node (lf 123709085556881) (lf 950373879711924232) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664576213) (lf 8707655913298387664908) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 119309428007049) (lf 139651063988268) (lf 9002947957855609290808) (lf 119309428007049)) (node (lf 9224227823600260169882) (lf 954849988058644510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 1004399484933111844) (lf 14564368585) (lf 14564368585)) (node (lf 14093884496544365527102) (lf 8707601874500905631764) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 79791760533807327459983364) (lf 3244331) (lf 1098975076840013872) (lf 79791760533807327459983364)) (node (lf 15503532199) (lf 8264852992934283558928) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 13690830892) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892547) (lf 7674512142180183867400) (lf 1892547) (lf 1892547))) (node (node (lf 9731956875) (lf 3228003) (lf 8560118002699601379364) (lf 9731956875)) (node (lf 59926403964941) (lf 7822131139562495524888) (lf 59926403964941) (lf 59926403964941)) (node (lf 121510062301325) (lf 9371864833728054919240) (lf 121510062301325) (lf 121510062301325)) (node (lf 16040943787) (lf 6493920523659648335884) (lf 16040943787) (lf 16040943787))) (node (node (lf 5704458261) (lf 954870333587488792) (lf 1153055656434892842) (lf 5704458261)) (node (lf 1387172460662915092) (lf 1144006672784883740) (lf 1387172460662915092) (lf 1387172460662915092)) (node (lf 102762089264516544363790356) (lf 950363984375562252) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2089207) (lf 8707718963693170966540) (lf 2089207) (lf 2089207))) (node (node (lf 12550660251) (lf 1144021520621748288) (lf 1153055658179723332) (lf 12550660251)) (node (lf 12953575611) (lf 9371810767442782191646) (lf 12953575611) (lf 12953575611)) (node (lf 1827037) (lf 140752454991910) (lf 1827037) (lf 1827037)) (node (lf 141304359002305) (lf 8560081965106489327636) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 1335435) (lf 3227913) (lf 9002947938064399990804) (lf 1335435)) (node (lf 8191210140627843104918) (lf 14228414548) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1581121) (lf 8264979106917989695528) (lf 1581121) (lf 1581121)) (node (lf 8389369941) (lf 140751649767472) (lf 8389369941) (lf 8389369941))) (node (node (lf 110512261243017) (lf 3350935) (lf 140750643003460) (lf 110512261243017)) (node (lf 57727112224777) (lf 102264245534736) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135164195684672269221896) (lf 9371810782835944980538) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 7674584199774221926408) (lf 16443580645) (lf 16443580645))) (node (node (lf 44533509398541) (lf 3449251) (lf 1153014974235623462) (lf 44533509398541)) (node (lf 16040419471) (lf 7600896311467144855576) (lf 16040419471) (lf 16040419471)) (node (lf 131405666967695) (lf 138552156323916) (lf 131405666967695) (lf 131405666967695)) (node (lf 69826438324303) (lf 6272631652368769122316) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1253527) (lf 286748) (lf 1153035865627951152) (lf 1253527)) (node (lf 532537) (lf 1135012667535654940) (lf 532537) (lf 532537)) (node (lf 974871) (lf 122606687879206) (lf 974871) (lf 974871)) (node (lf 16980599027) (lf 6493992582353198022670) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 9463472261) (lf 3473689) (lf 1071946882005975076) (lf 9463472261)) (node (lf 1008911880453079192) (lf 17046986878) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953460897) (lf 113260972589096) (lf 12953460897) (lf 12953460897)) (node (lf 1827023) (lf 140752455139384) (lf 1827023) (lf 1827023))) (node (node (lf 11476787339) (lf 3457357) (lf 6494019616045590200356) (lf 11476787339)) (node (lf 128104984289445) (lf 9371864802941729341456) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 138550948364346) (lf 1663051) (lf 1663051)) (node (lf 15638257863) (lf 8560081958509419560968) (lf 15638257863) (lf 15638257863))) (node (node (lf 88520417976457) (lf 3441023) (lf 7010555475006696325162) (lf 88520417976457)) (node (lf 1369129474381414416) (lf 113259898847256) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 53331750395977) (lf 138553498501216) (lf 53331750395977) (lf 53331750395977)) (node (lf 16577880243) (lf 6789167508031340363788) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462613) (lf 878304193193394216) (lf 8707908135768241799218) (lf 101715094462613)) (node (lf 11585104751532957843482) (lf 1144037459110920220) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076798002143725928598) (lf 129753110380627) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 141304224719085) (lf 855771900063236116) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 936842191719497770) (lf 10134560903)) (node (lf 92370051022980) (lf 837748699420655632) (lf 92370051022980) (lf 92370051022980)) (node (lf 97926681115941660810297348) (lf 12482723884) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 827459) (lf 720652915320127496) (lf 827459) (lf 827459))) (node (node (lf 112709673787531) (lf 3424599) (lf 9002803831672416895012) (lf 112709673787531)) (node (lf 10994736881380184383522) (lf 900803493189877784) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939109294114947140) (lf 116561118134336) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541313192) (lf 8781587002582412951560) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 1204243) (lf 1144003925214478352) (lf 8707691958588081111082) (lf 1204243)) (node (lf 3825623061) (lf 954849988058529820) (lf 3825623061) (lf 3825623061)) (node (lf 941365585509941392) (lf 950340894631034892) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 138554908754132) (lf 7010564465713276665868) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 7969822186296669536392) (lf 1008913531397734458) (lf 8781713129760258621496) (lf 7969822186296669536392)) (node (lf 16913006778) (lf 1144001175226777630) (lf 16913006778) (lf 16913006778)) (node (lf 14564270233) (lf 1004403882979688484) (lf 14564270233) (lf 14564270233)) (node (lf 141304358985967) (lf 6567788569145960087572) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 79791760605869320014209028) (lf 3211569) (lf 1044932980823097394) (lf 79791760605869320014209028)) (node (lf 1384489) (lf 7084306408210998558736) (lf 1384489) (lf 1384489)) (node (lf 13893181639) (lf 1008919572671741996) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 738678308946083848) (lf 1925283) (lf 1925283))) (node (node (lf 113810124972175) (lf 3228009) (lf 8707718976887310499876) (lf 113810124972175)) (node (lf 59926403915789) (lf 9371657641756916432920) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 116561655005256) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941613) (lf 8707529812508821061644) (lf 1941613) (lf 1941613))) (node (node (lf 117108257235077) (lf 13087473688) (lf 8560090987698906873904) (lf 117108257235077)) (node (lf 16577405107) (lf 113254932512796) (lf 16577405107) (lf 16577405107)) (node (lf 121510330671253) (lf 1098994316951322636) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852597305) (lf 1153029266142167052) (lf 7852597305) (lf 7852597305))) (node (node (lf 1279038238836817932) (lf 1008916280780783688) (lf 9003074085033454960744) (lf 1279038238836817932)) (node (lf 1581247) (lf 8265060166213724373022) (lf 1581247) (lf 1581247)) (node (lf 1810587) (lf 1004403883382341674) (lf 1810587) (lf 1810587)) (node (lf 141304291885248) (lf 6789203541226405904404) (lf 141304291885248) (lf 141304291885248)))))))
set_option maxRecDepth 524288 in
private def p40975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97e126804904bd0b8e494887e81bb03741718ebd049a098412f86a900923b74412880681bb205c06e83b7049a49ec76692ab1d8e49c4770836d252d49c61269270a52f39dc026816704ca19b41ad527b902e03741db83ad07b523d6246847490db249c433481784963b1c12492a281bb0b8c75e824d01ba205c130825f0d52012476e882585fa39a240bc0dd049a205c3548260902f0374403480b8d22113c01b84dd08c21d5438548079dba093493b825f1dae012443641618d761b6206ec0dd1d8e05849558ecc80130d4400482668e03241438441618e020b0c76d82ab1d520374763827f102e00a4024805104ba013473b83671dc205844128eb282c3058476b868d089e1adc47a86f10f8e1c64269826910ce21a4403880b115e221c23083510ae21cd43b048f591ea3b5a40bc70105863b6c1558ea90d6e0374763827f05c63af412682650d0e1aa435786ad1dba3b5c770844f0e6e205c759927b0172038c087833d110209a4407c80f10d549ee12682650d5e3b5c35488f59dba21b6734850709ba31da40bd2ad0dce21ec408c667102e23ea380c2e31d7a0934380927b1d651c061618edb05563aa435b80dd1d8e09fc12687011dbe204413286870d521abc3568edd1dae3b84372844f0e6e199c94b88f490230b0c76d82ab1d521adc06e8ec704fe0b8c75e804904ba01347348e7705fa0d9c0b08edd1dc21f1c3ae82690e6a21b440883508e030aac75480dd1d8e09fc126831f1ce2016c133886710d2201c40588af1012221c47a870104ca00a40248051009a39a476b8e77015e113c0b0800a8e030b0c76d82ab1d521adc06e8ec70d0e1aa435786ad1dba3b5c770844f0e6e199c1a887510e02001423052ab849a0d7c1b08e771dc2013435682648a4b114c03285250d86122a06ec2e31d7a093406e8e77009a059c132866d0d520d6c76e92ab25620bc495752b184fe0cec43e880710e64ab4957c3cb1d654ab637382dea557037473b824d009a0994336816706b60b8c75e83cb07863acc769882508423b32954c6ed254f1bbc308427d8d0a009c13e8685004e1de4952c1a90729037606e92a39d664a6612692910cd619b41e5835b003a0baa948c24d04ca003c00883cb06b619ec175528787964a4293dc2ef05e239a476e80490d52099243ac7c10eb903764128ecd06da0374770482584fe0b8c75e824d05560b0c7548edb0d6e09a4434880b10ea1974734804904ca1aa476e86e705e20b7a32ec0b105de0b7206ec27f05c63af412686ad0e7a099400a8029009201447348ed701620bbc16e887310ea201c405886901ba09c475440dd889e09a432e86b30d7203743428edf09ba1bac76e42e3849a49ec76692871cee0d7c412836d05c63b1c7598ee104fe0aa415f82490d5a3aa476d82650d6e0044024927f1cd20edc1349299254321a494fc92910e90b8e93b8ed7049a0984171825ea53b0aa494dc24d0d5a098294cc0b105ca1b8c3738edd11171f1c38948119022222a94bc80b10d209a294ac45100a21abc23947e58fca200a949c45100a21abc23a52918de20baa947c24704d14a3612686a304c14a2e4938872a51305147455287809a49ec766824d04ca1a8c3568edb0efe3b82286c5ab0729141e28685fb0a0d4a164139283922e22ca93fc73d06b549ee15d824d24ee3b5c93d826105c7013473b80491cd200a422786870d461aa43568edb1dba3b8426e857308c222bc4598807101e219c439890924fe3acc12486e701620bdc171870b076e4a063d783e2a4ff0c1c18283011dbe39c475486b500b649f6123826ea4f70aec93cc24d04bd49de12680510d5e098a93ac91710c149ce37d80c505d520964128e7724e63b3415d826104be19ac356800f1dc20bac1b383cb1d8d49ce1af836d1d8e3b841e592718d5a1cf41ad801104c92096026825f04ca0aec33686ad1d9a3b841b08ec70796059c1ad40dd904a22bc06e817b08c123de40788f70ccd49be31485d50ca91c5e38b866b0e3549b6124805b04d549ae49d8850a4d31a8436b52678d4e1f32932c73d0ec14986930849923ed12f602b84bca4c70b5c16786a30dad4986768877f1dd5497e3b5878924bb10a448e891f11491b863708bfaa4b7248492cc9151175495e31e85db0ab21952370c6cf17991b7e37086690dbd495631e85690baa16fa929c28d05023a826bcc63d0a96131429444b1a1ba135c86c44a78962129c2df4d779aee35e42df52518de61cca927c7ad0f561a12926d217044a492e0fa8026897b1adc13644b7897a169c25b46f588a2160c35584768de71bd43798610a493132c30886f30a5d491e2ef81dea48b177c0f0524391d2490649788d0a47f080491ec8d3123e212291dc61b0402191c91cc847246f24bc474523589821382266c4cd0a5d48ce81b82bb20dd48c678282bb1e1548be31f847f098a1524294522d8c7a153c23f852ca45711fc31e854f0a5148a63d487eea44f18f42a9862b0ca548960dc922390a224ec41c52218c7607c43cd8211243f1f5442c88ef128548763bc868483c71bec30841d983c616ac0ec521b87a2030c17552198d6a1ba43925217834207cc11252158d3e1b5a909c39f08494846386870f0d0917860fb821e8b23159c2c885e10af1483e31a85c30c2a1922906c6170a861382905c0b701761842904c24504b5) (ReplayFast.packedGroup 6 0x2cc37486b904b20b9443b891710d609ba12cc0dd1d3e0c5475980ed05ea3b741768ebd04d60c2475482871db60c4476f86b90dd20c3c738805b05e639a412c81bf1d8e09141db887b1dc21cdc190866711f6227c438826e86431a746ab8d59089e3b5c27f804b0e350c5613580dd1d3e0c0c18a8ebd05023aa2076c26b01ba3a7c1228381122e21dc0768ebd05023aa4191832125110e0606e8e9f048a21ac1c08309061e0c447548e711dbe016c35c826e870309ac06e8e9f1d7a0a541408ecd07023aa243dc7c7085e0f72135c1bf1d8e037474f824504d63aa4184831506460c8475e8eb31dbe39c417686e9116621dc43d8917113e2184486836306ca39dc77086f50d0e1a6c34a92b39dae3b742c192c48deb06fc76380dd1d3e0d9477083631cee091412d8029007a11dc76b8edd0dea21ce269870884d7037474f824510e63acc1358edd0d2a1b9c17a92af122e21dc1708003000e096c9798266a55f0914430886b04b60004133426b90e63acc06e8e9f048a4abc1db826b05da3af418783111ce23b7c05986e90d724acc172426ba55e0f241e383b710e63acc0df8ec701ba3a7c122826b06c60d944938e771dc2217496c847704b54abe0df8ec701ba3a7c1b2835d1dc23b343e3842d07bd21ce06e8e9f04a20c0c18e8ebd1dbe1ae49478867124e241442e887305f20bec7348edd078a1972439cedf037e3b1c06e8e9f048a0d941ae8ee11d9a0f1421688731dba1a54372870904b6134c01e92c290e71f1c1ee41bf837e4b4232ec6f105bf02e417541bfa55e0edc1e783cd25e23af406e8e9f05da06fc7668295048a355c6ac836906d639dc77092e125b2096c42e892710e6197495682df1cd23b7437192ef0f8e1a9438c52d981ba3a7c6ab8d5925e94ac6061861081db0c4495880dd1d3e091418792d881d303a400780eca5e34b6c0df8ecd25e23b8a97ac69b0d2a3b5c76e804f09da1bd2978c0dd1d3e0dac77092ed8f820f92971c16703014b6e745844b1dc54b664058e70a5a306fc76680dd1d3e0da41b58e771dc220a61298828a54f1aac3ae52899dbe39c4459c6e9101520a60b3927e901702cc170470b8c5216220dfc37b1d520de496d835306aa0dfc1be83b7037e037474f82451aae356497183cb079e0f3421c8eb325124a9c76e86e7255a21dc43d8917113e2184486880b1cd21c2c414804707ca03ac0c48631241520a606e8e9f048a355c6ac8e7700720dbc12d8ee1050e3b6c34f92d88e17134c38587af07c9202e06e8e9f048a3aa4956887b113e243443c88e5105221dc48b88b310c221cc49386e70872355c6ac80350162096c96882871dc23b6c1b7880b1cee3b5c9788451009e129c350810f08e6134c06d52a78872037474f82451aae356497692f71cd200d497a82dd10ee21e448b88e510c220a412d82871db61a74978810f01b6134c1f287150f964a9a97bd2ef26014bb606e8e9f1cee4bb41b78ee0a5134b6c1e58eb3037e10e41e683cf01ba3a7c6ab8d5925ee0bd47348edd25de4bfc94480e8a603011c07592ff90860f9297ec611241613bc07552fba516217297cc8e511694bde06e8e9f05e64aba97ac0b1015e3acc1828e70a5e721b442e52f181ba3a7c122834b04fe0b2476d82dd0d1e21dc93a825aa5df13c42808610a5db10e4975c7c707c94b6616483b50eba1d8431892d8a5d3071c1da52e782ce4b960238180a5b3176496c8586a5bb13bc30852db837e10e41ed52878d7a1a122bfc483004d06fe06e8e9f1d7a06fc14092da839f113c2b9845e837f0dec7548ebd04a6037474f82451aae356496e892710ba4a1c971825b00520004001803d007200d476b8e771cd211440b381810312073c0df81c70afe4b9433687410e7e482c2df80270906019423984ef0c220f340fe837904454b960b3825301ba3a7c122835b076e0f2c1338eb310d24a7c16e52e381ba3a7c34c8ee10e7a4b8a943c25301ba3a7c17c82ed05f639a47598edd01724a1a971c0dd1d3e1a1c34a8edd0f8e1d72970c0dd1d3e00a401e80391dae39dc2c18167031111de35280dd1d3e00a401e8039006a3b5c73b8e6908a2160c23b52dd9d523af4439886701ba3a7c12292dd04ce198435c800700b63b7c73892e305c24b82971c0dd1d3e0bb4970c31f1d6509ae439886705be0b74330800704d54b7e06e8e9f05da0bac75952dd81ba3a7c122837b1d520a0413452db86f63aa296cc4a70b7e1afc36e52d19d52037474f885d006a1a5490482871db60a0c766827f1aae356434f83b5033e4b64763839706c61de43b98e7725a21d842c18ed6a5b3067c34f873d06fe1d842ec85bf25af1afc36c52d58bae16fa969c69d0db14b4622780dd1d3e217401a920904fe241445786e709ba202c22e8ee1091a1a7c36d52cf809e160c0c452cd894e1b6a965c27f0db14b2615c92c78d3e1b62962c7c70ec94b0e76b92c181ba3a7c1b183651cee3b8495fc04f0de94af63758712a57707ec0fc8026a5730edc1ed52b7887a3b8a95ac6a304cb093413252b390ee203c93652b18dd23b7a955c27105ad4a8e404800aa52f1aa4389527b8df2184238dc0eb0e36210e3e587bd24152096228847789fe11da27dc24d009a0992276c4fb09da184240cc8191085205e37286b50e0e199c482892711e5201e228847685c71c1c19d82e3120d)) (q (ReplayFast.packedGroup 6 0x195298ec61b0b9a39dc0da931b91d64c6648f883c90bf217c10747358e6a24e298bc6430822178298ac6432627104433253118c82102410f860f0fd94c3e3d387a50d094c360238181003a03aa985c56d0f4a1d0a983c569260d4c2623c85bea60f18bc2c453058ad21622981c4630b094bfe2a684c50a094bde0648204a5eb08140648152a5e315a42c252e191de23b296fc1eb04054b6e0da92d984064b46433883a8dc7079c0c886e3041d4b3691181b4a5970f9c21340ab834a120c2df40a98152003405552c98f521e741f052c590a24b0e49d92c19142109a95bc5970c914ace394872f0d094abe20c87eca55b05d4440c56711014a263ca87b2910f18e4443526f8c86100491bc1a7043d221e32488e71276214449c88869113189c4444ee391de21341014ee183ea03d410e48b38b8e159c4594edfa41e3b762128ed791da23bc4544eb38c2a3aca769c8e71d9b24ec49c4ec7a57e426a75ec11104013ace0bb88fa91ff05ec47f4ea9881a190c0d385e091130fb44444e9f84f60e5a73bc5cd0c9139c63ea8939127639a645084249ab311fc25d4d57925e24b2545d2430af129ee31d83e903e2083a53ac93111a615e2537c8e9241d243646b88ef126a1eca483c0d300e2397a482c87b241d234e48f88d291ff188447dc5670b8615e4921920e91eb18e43c787090faa22d6496892f127922ce2bc81b511172344497883a911318e43c78709125a24bc429893d110f083c2cf87d4910b103c3f648818af2234c48f8849040521fe3d9864910f748dc496485991de2162439c3e7041d21ae91c820290cf24bc42348638f0a218647688ef1245217e212880990a21cd649d88a08e37067c3bb83908e131e3c3d946e384062144363c93b108919960cd85e08cc718f4937447783ea087a12dc03d04b50e0631784630b0d0cfe1d485d303710cee03c8867124e206a191c6c90d8e16fa18ac7a9037f1ddc3f640dd8cf619fc0b5835a800b06fc76380dd1d3e355c6ac83151d7a001417682fb05f23acc76e8e6904a21bc432e80b924360f4c977831106c639da188c04701d509a649180ed91de2102004c0b901c500160048ea9037e3b1c06e8e9f06ba3b341b28ee106c639dc18a8ebd048a001423b87c70d4a0cfc76d82990d1e096c43188e5116a0cf43ae87651dae19ec2b8844f08c2134c38c400580123aa40df8ec701ba3a7c1ae8ecd000a0ae4745843b0701001606e8e9f1dba1a540df8ec706ca3b841b18e7706460c5475e82451db60a64076891710c2222447f825b0052001401e83511dae198c22886ab0b0623d436840ed862a3af476e8edb01ba3a7c14c80091d5206fc76383651dc203b4769887711022444188833b1d66107c18c8ee31dbe1f0437286b50e461f3c3ff4009837e3b1c06e8e9f06ca3b8419183151d7a091414080091db61a3c35b92af04d2245c43388691212249c494885d110e096c002803d08ee0d4476b8edd0cca21cc96040099dc606fc76380dd1d3e0d94770869f062a3af414083631cee0c8c12287c110ea0cf439a8ed70d3600f412d885d124e219c4428008870306fc76380dd1d3e0d8c1da81c71ced0cfe13d92c8867b1aac2c1876486470c5475e80dd1d3e0cf414a8ecd256e03b476981bf1d8e0ee4759832306323b7c18b83150702055c75e80dd1d3e39a417c8e7102260cf414a8ecd0dc63b743728695076e1c2419f887f1252241c38387af07bd1c2606e8e9f01da0c8c76981bf1d8e0ee47598317062a0e040ab8ebd1cd20be47388113067a09fc14a8ecd05323b6c371831907d20fac76e86c11cd2355c6ac8383070a1c6c76b850709ba29d43848abe8e371a8496647098fe6183c11246e39da606fc76383b91d6609446ac86f124360e0c1128a6f07d24adc545433d862a3af40768ed3037e3b1c1dc8eb306460c5c73883811cd2044c06e8e9f006a0be40ab8245067a096c347835d1db63b3415c8a7a867b0c5475e80ed1da606fc76383b91d660c8c18b8e71070239a408980dd1d3e0be442f892910fe0cf232fc69d0e290e060768ed3037e3b1c1dc8eb306460c5c12883b7062a3af406e8e9f0cba0b7c76e86e30d2a0bec1c0885f10c224a448b887f12121c1c38487af09a6197c19d86f5883e0f8232fcebd01ba3a7c14a8ecd07c21bd40744381862a03b476981bf1d8e0ee475983b705be19cc335865f07011bd621d815a8cbf3af406e8e9f05324b2c76d4381862a3af406e8e9f01da3b4c0df8ec707723acc12883b70cba3b7417d869505be1b8c37a8907125221fc19d834f883e0f6a191c0ed1da606fc76383b91d6609441db83151d7a037474f82451d520a041918e71063e3b7c35c826910ce249c482885d069e39a432e82df1dba1b8c34a82fb0de90d3e06e8e9f050206fc763824505f200d412d836306ca1a1c34d86951cee4acc7704323862a3af406e8e9f1d520a040df8ec701da3b4c1dc8eb3076e0914077805b065e099c37b886710d2249c494885d10120c8c1a782df1cd200d4057825b0cbe002a16fc25105bd0c8e12880dd1d3e0be496f80b91cd10c560df8ec701ba3a7c18a83651dc10c86352888a862b3b8c96d92ec862309141dc82f525590c3e22087fe84df11041f2426b825e038a12cc67b0eb903b606e8e9f048a0c5475980ed05da3af4184830f06223aa47388edf00b6) (q (ReplayFast.packedGroup 6 0x24e649d863912721f5299bc63d266d500e30d879b03d60fbc443c8870b2e50062ca921ea7ff034c78953fd83e6492a9fdc79d255f19043bb92aea7f3172c3cd83ef110d4fde0cd82270c86106c2c453f38c864fca9fac79d037f190c20d81bea7e7107410f53f181c2009a9efc5670aed4db6321862d0bba08ac32b53218a863e0a2f0c19b044e190c1f3858981fa088a1cdc39b0bc2318c2c48c1d26da1fd49908c94a77705cc9dd842aa75706e49d5883ca6db16242f08c6307364f7c31e936d19294f7e60e9321a6422c5a9e7c1730c424e0e3a888b2873716249e787f5073632529b3c63b26cd4b0e2cf8788a45b219c4514851881642521cdc5890bc2318c316863b183a0fb41cd93c310a2165c2ca92c32705214660e81e727860fb431d83a70ed6497c9f786cf11422a44636893b10a224e410887d901de03c438e922d19010e6e2ee8c1d27ce0e6c2e78c6c87370fb40f3839aa79f16242ee863d0c5a195c11a834b183a318c9e185e103ce4f3c9ef85970c7630741f6820f10a224ec45093c327df0e9c21453cf8b12177431e862d0cae08d49e7834b183a318c9e193dfa7da489c9b680e927be3d6a9f6cc1d074e4f0c36f8c6d15221b3c039918b03a23afa9e7c5e118c6162460e83ed27860d2c9e7922701d24f0c7ad8a9101a631da9e7cc1d074e497c468c6cf18d90e6e1cd876b242639c445188a50bca24bc48f884711a2247410193cf0f121e140b786cf0e8a4c1463453eb88f6128a9c5c62527154f9e11a9256a79f18849e753a382f6080a440c17b110116262c48c8ea6430fb43b583a70c7606442e993a32705204e00588e51025274631d93208b131784631863b0b964cfc475891f107a162440189d1183a0e9c9f38b16a70b06440da49d18f461ddc320840b0fe618ec99f88e9125e234442385cb0c36079c4e989d1279e32249f587290e5e4e129f5c203279e05bc644934b8ad218c49a548738c7621ca9f4c3ed08494f9e0c8817303694f8e1f6840b210d162663185e1041630749f3823f27b618ec99f88ed11de248c474892f108e0e9c2e5861b03ce4f8c2b48588a7cf17846e7936d0816425c1f68c948b1317642c487450f0a1dac64a53e38c764cfc474892f11a2172c30d93e327cb0fb49d848738ece167c4398390a7c74f3c64653e180de06e29efca9527bb034c63d45898c62080c0b78588a7b719049b653d991d224bc4238204a7af067c92253d5833e16fa9e9c09b0bbe4f460cf81daa79f159c0bd87510af14f362ef809b02ba056c05a80eb0096011c25a93cb8b76076a9e4c86710654f1648e93ab923e4eaa2f0c5e1278a2f6a46bc8ef11ad20de4568836a78f20e4461c93b11854f166318c1d074e318c60e931308223aa41179391076a041c54883390696307458b806f02e63aec7f8804101414f0e19c8a90962301bc0398b10a783482c0ddc03f01c506c60dd859703614c4e31e822b262517862f08bdaa77f17cc2f28202a77b0d9c10153bb836a4ee698c88a48bc3318c60e85e1191d4ede2b385c502f61d443108578a60715a498153b581a614dc09343818ad20e029d9c6cf0b9e01cc23d853b0945178631a839b034e103499f88ed11de22a421583390bc23aa41138a90a76318d499f8ed7242511962328506a75f18cc3e653ad88d216129d5c8a508554ea620681a70bc307dc32185e1264608929d3d33f274b23b447788a908554e8e49d88a1123220e42148789054a06e29d0c19110bf18ec42f539f8e121e141c7c38f125920261f48191084a202453d539d9aae228a96dc62702e64b6a9cdd2d103694e661f7921f8c72487a9c0c5d327014e5e9ad87849ce318e473853958f1e4e3a9c9c31907194dc62b3817526e14e4632181a703ee08929c7c74d10fd4e360f5932ea717034c10043158c820c529c4c4c50c210c56207880506294e1e0be8026a70b1d643ab868490c7172c907875110c54e0e4288939041e17cc3ea5381836a09a43c2537f82f618843a88880a6fb0fdc31e87f906290e3e497891a871b0e342de838ea6f721344778934a6f31e549bbc74d0f65487e90f820ea6931ddc9a45375833e17640ee53498c821fdc9a453738ace4dc63a58578a6df03ec0ad536d881e0c529b5c6270ba61d2c95653698ed60fac7385367841e202421453658ba618840ba92da8e6b1cd4213536382de080a9b0c5d9260d48de2ff85f7246d4d7e31a886b267d4d7604d9244a6b7490448d5359811a020401353578ea21e12995c3af26554d563b588f490ff18d42e5861910fd4d4e2ef81dc913324bc44c535192361e129a7c72926992a2e2b38615241e1d4454548db9276236c2d0534d8ee21dd4342534b8bb21622455c8ad115525064a088c9922a2322906d20d0be208129a4c79d0fd94d1e03881b8a68b03a40698f1ca687034c78b53418e9a1e1299fc5cb0c36192299ec7fb266d4cee32184150bc14ce63fa93378c5a195a99ac36d03654cce2b686108db71b0436d5331a416009a997c17304054cb603881b2a65707740f0804126511b1e10186c712710fee32183faa653190c200847700ba088a23bc643080249bc23b81f3004d4c9e2e485450c8d0fee1fd85e0a64b186c73b532381fa090a95bc8a1115224ec477885111da4adc107470b8ad21c2a990ce77032223c4107885b915a216a98fc62b0aae) (ReplayFast.packedGroup 6 0x4d462e3874b0c3e15e445992410b3e4d42a38c4c10a2951be2f88514a8db1a3c90452438c8e490c2bc546b90ce4b7aa34c3e70449519e3ce87eea8cb204c46f54518fea5142a31c7770fd951863fa93daa8bf189c944545d8ba605d49b8888b911606caa2dc71d28b309c419752a584e20e5213ac2752549515e05c80eaa89b51343c054558dee0baaa29c0510d5e0992a28c777289f1e743f6544d8b361272a25c79d0fd551262608512a88f219c48b54458d9a0b62a20c61b288150e626f85ef0f6950ae97893f9809e11ca9e1c0fd27214eee138838ca67f11fc259532982de4c1a993c041008a161a98ec1a925d3018c2df52b782de162a956c6290ca54a8e026858aa4a7068c013524d834e249a924c637287148ee2ec942aa4430e749dd48818c42220223bc1a708ed24ee0d393288c6b18d498e46e38c761b8a497c621255924a631a92b6924f190c926491f8c6a48ea48ec1f127f123ee30a88fa922f189c99749158c7e4922489c3ef2441243e19993c2920718d4993425b8d36096a47cc635267d02ae32180aa9017091c40548ef88764ba2456c28b24a512f614984bc842318ec1084267848e099a326c6350c990d46125835085c3092417042dd84920b72172c24905c91176227845c88bf113c22f445b889e116a230c44f08c115ee2b3857a8a2b18dc28a45798ace15e22bac5670ae9192e31a864a8fab18e43ea420d8c760832109c63b04251f5e31c87d68fa718e43e947db8c721f6a28cc6370a31144e31b85128a2f18dc28b4895915a22522fac8ef0be92136477884c901b245c406481f922e207a479c929254522c649488b0917f245445f4835922a20d22d0c91f0b41239648f891c9123247c44848bd925e22f2447c92f111d237649d88dc912f24ec44b489f913e244a471c89f120522de44f88b6905b2394416482191ca2082333c9270ccd2386493890e8ccf23cc33348df91f2199a2fac8e30be9237647085f48b43237c2d0481591ba1682005c81500152036406800aa8871dac9ccc79b03e24e62136c24704d921d634f8874841f18ec10754418b9a191e31a8646a87f00741ad53038bae18bc98147d98c721f629d6c63127594c7e31e931e8ccb190c33253398c824ce299ec63d267949963569264a4ff094c93f52298c8248a2266c63f099911d622884748e8715b43a1521b84a2486a0b6c56f02d90986126826084c7093413146598c7a196232bc63d0cad195631e86548ca718f4329458d8ad216322c3c5690b0d162e2b4858a89a31154268447188a211c2239c45108e514a631f85288cb718f432d448b88a6122a175c25105d514ae31f852a8a4f18fc293452d8c7e14b2297c63f0a5d1fce32087f28fd719043f547ef8c821fba1adc25306b5088e3218222843b190c10e421f8c86087a110c64304411fb632087ec8fe319043f854278bb6509a9c8c40d27214d262019348a6171dc4985465d84a21972939c25124e5489e2ed9226a42f190c90b543d8332076a112c643044950ee24085bea87308342f88514a86f131428446cb84f61b2aa1ac03f014150ce3df8506a863155425a542f8cea1b62423c6190f1e1dac42353ad8ad21d649d6538382ee4e0a07cc6cf01f150b631f847f0b7d50ae0ee81e102fa4d62770c6431dc150a62b98e1a90831d5442054278c7a18ac2a98654a84b067c92353258c4e4b7a73bc755284929d649a88c191de2302420c5670c4e2102476c8d7126922ee0f38202910b1e3c31387b290831ecc0bd8a74907b19043d488848b0b18d473b88ed11d623bc48f8923107a4b0a134c635264903e62b480750ba60eac134859f0b3606e441f8841122a23bc45d892309421e2c22b87450b0903d607a80f9004d4dc62e9862726e14b0e2e983ab00ea1b3c96152d7896e12d434f92d6a84b189c440542383364cea324c6350c91211e2e58846a8431e5443f541fa5b206c2134c5690ba60eac36782690f1216744908923122a23bc45d8841094206c422b816f0b0d09a62e983ab00ea1b3c0dc82690f11507611581dca83718ac2a58502a81718f4115866494f71dac3c786270e9a211a496c5c50e96211e3c2891b125e24b43d9442392361e021cdc8470846318c1cd8c1d074e317c53d8c8f0bb61754a0554198c76064410754138c4205d496f4a7b983a0e6c63194130846211c62f83a70f3a19046478b170c5a1fd499c865314f606fc11d484788460e6c423540b962e3224a058c6ca82f2c5ca0ac1751911211e4238c5ea82314e49f548478c3618d458b933f0b1323a449788472719108ea098c630736108c2ee8589191d4fb647688ef11524e9e1d3842a8847318c60e83a718c650441cd94130b12190460e8c8f0c5a4ce43fa822b046a194c5ed93c306962a4429883e927da108c913854f114e31dc640891501a603c441a81268b1330741d3864118be162431a93a68b1318d49e1933f11da23bc454842507ce0fa45ed819b044e162253dc22f0ab22f6c53d8c6ca827318c60e83a718c650449b48c94a8230e6c62f540f8f421e7c342454d8a9a140a45cc91f117115de2b3817525be48f42bb531ba63606c2a06c8f125be213e456884ea81701d4911c62102ea06c496892de94f7174403a81910372488c53d540980ea2a32961d2c3037131d62998c74a80f0e9c9b4c6390f364da2a02c7891232)))) (q (q (ReplayFast.packedGroup 6 0x1632afbc75d0d56161aafad30525e2059caf9c04f030157c6a07952aabdf183411243818bae0e02af6c6ef09a157ae023804b0b0d57a604180fb02a503d6ae980f4a4f70bac939927a84e709cc19340f581ea492eae982230442069492555e7a69a1fc2af2c0f701f6009aaf1c0492b3d5786987934f8fda4d3c3f755df8b9a1922adec22d2b7957760fb8220abb716ac2dd84b8abb3155425b55d785f64312aeac67b0ec1574e0f981a1043d5746432845cab9f0644ac255cd85f20bfc7fc55cb90422402ae4c8e904d14e6e0b9861b27364e32ae3c4c10a2d57163988d28a95b1714a5655c38b8a4dfaa3ec1a528f9570607e8220ab6f18acadb55bf81a63bc2988c7f9262156f620294d781fa088a988d4d70cae16a42d59310ab1f563c1ba54d78bfe17f420494d708121fb2addc4050445196e2ed85590cb556e64728788ab6f155c32c55b581a6189410255b38cf61c52ad8c4d10c2156be20387f0ab5b05dc7e355ab8e9a5082ad4c75f2161536e23d94da921b1d2c4868578ab4f233c7ac82f3228d49d693a8826ab471c0c3da52cd8b56195a423c74d108d233e17682f91e911646026857b8d5a0992247c5cb2b4506de2b3848f119e236492088db1032246c0db84930f0d12460c892cd2831123e2b385910af612440db88391032236c492848e8923124424c88db12321e1aa6dc07129b556962f28648ab4717142e98b42ab431afc35e85beab3f1aa4132559d8ea218749cb559b91da1c22accc38f0e11565e3c2886190c2191aacac5d311ca4c643c4859f0369564e05982dcab2310f432b558f912a2492ac6c5db0cad562e0f586270409562630d95878b9654b245dc61b1175558e30d956311f14f5e04f83b127ad55f6abe8c88ab0b05cc31a557daafa2c5aac1c78f07de517c45a87d4aafb318cabe8b850b8e05d411882390c422a445ed81e70322520c64987fb07b2317cac194e110a621544339319040206cc069807118ee489c636558384722a441188bdb290655d46495581923a2c3aabfc1eb26fd062e1d5806f036106160c58011030950260379408923f150c069891eaafb2e14647957ba41e55e64749241276d55de085922eaaeb4d2464a55738c42558c9074ebd8e961eca445c19103ce171c0ba8621111615e446788d924d6213c75e820caae307ac9b5556f91ba2112a41c19103ce52249b8945d0222520aab6c173074a18d2955c3432555002e45b800aaad7012407155698f1e210294bc6f1252d559e9929565a47209a2ab1c8e910ce22ea435c86b04d155861d28862a7c30eac9f0543580c250d2aafc5430a8a3192aaec4550c21538e3a694e2891f123c3c3555b8c2a191aaacc4070e621fc2aabc5bd044909d61388275071a0d4c013555580920992aa9c76b0f0955461a1954f84e20b42369c6d30daa1a12aa6c8df25f21172aa5c7310fe553b607894ed0a2d55260788124aa8f03c410654e183e25382aa2c2972321219645b88648e5b46742b98ffc8e4f1cb43938684aa87122c2df55418aea54fe9ad8780902b355c40a551f8732547aa9ec5a1127d54ee422926b118653d6a7a820caa73482c0715537890e04246bc4f299ed60dac79455358d3e4854a99c6750eb954c6264850aaa5f22eca96d2390c9154ae39d875caa530674052552780aa002aa92c0b501c5548e4728784aa431ea43f9551f80d60782a8ec19f03c1546e23f8526aa334844a0787cca84b027c1d89424aa2f23a4a3cc8671aae51e2a26c8e511725132a8ac4c111b9544e2d485bd03b554460258470aa1f16f40ee550d88f651229efc6150b8614fc22c93deaa1712fc28a5509844a541e0818107004d54163bf908e8e03199c3805503881e1fcaa80c09903b153fe37f850aa9fb02640f0474386aa1d0aa7dc6af100d53e62de81e0a9ef066c0f054f58b3a1452a79c535289153c62cd8514a9df115c25c54ed8be20832a75c47f0ac153a63758714a9cf018416854e588ae1d1497853f58fea4fd2a71c3a50f09244e0788912a72f4e5c2bc54e187de5062239c04b08e5537e28989410fa5537699382d8a9b7064407881b324934c6492454d9a48215e2a6bc5bd043d53460d394d0a9ab11ec07894d52491222e4458578a9ab22e425154d39172127aa68c417043d533e0d3877708360e42a66c60b0a15532e3bb841b0fe553260778224a98f138ca62c8bf1095530e46788d91d9a213c3e985f3040153060518019030152fe20e94bd8f521fb2a5dc8c910ad22ce0bb88b2a973503c30854818b9a05dca4054b7874a06d4a5ac59f0f0952ce022803f0a0d52c62f884e0a95f011c07154ada76e1d449cb54ab8bde1f4aa54c5f30fa9039e90580e6a7f71fd49fd54a7874a1d440bb9380a55b175495654a58ba60e9453d54a38f1e1dac3e954a183ee0892a4fc01d0301492642a88c7249152763cd949b8ed61f52a4cc6f30a461342a4bc4790a31525623d8514a92701142385491a64e028aa47c6a50e2552362638610a91702d407552538352494aa41d483119d50ce9818463286552263138175247e4dc2a43c19103ce0832a42c7bd0c21520e935820c9da73b4c32454818c2a1d4492153dfa7be4904a3fc8e90c8d250e2fa8942a8fb0684013547b8c1a14baa3cd3bf0f6551de0638026a8eb1aac2395473a6b615d23b2c4c50a4d1d7e3b2866d0ebd) (q (ReplayFast.packedGroup 6 0x96e0d393f2848b091412d43fb83360feab74c5d52dd12e2e2ee8b8aa62308c498853ad8bae4eb2b8ec79b07d6526ab3bc3af033e59dab8dc5c51ced55ce0bd9572910f1e3c1f68886adfb0ef444d889910b224f4b7e52c5a58a0842b8cc2372c2d0fee11483faa5ab15a496a57178a7211ec28954998c220304a4c539f8ed64e7ab8ac0630952122a73bce770be621029acc1f70c861e8c31986109dc3089c0cd81e11dc24d62b89c4c12cf15c463fd96169fb3114422986770cde175c7ec570f8cee19bc36c570d8ea21d34512570b84ae58e272ace2b1bd20d9472a541b88a21154a0d57098baa18a4978570788aa114c2a881010a515c1622884530cee19bc2ed85591fb312cc25a809d0db13afe22886810cde17643ae92f09d573ffc807835d1fb13a5615e8262915b3a5475f88ad21760a5c755570388a2114c2ef84b8ae03576c92256ff8f921842b7ec1f107de5bee3ea96f98b3e083ab7bc35d2deb5bcc8af82fb22795bce17682f523194f56320856b08a628263bb93d493f71e8c30849f993f214d429f89fa93f3282429c89f8ade3177c25a56ef9e9e3dbc1788f3e9d7f3a5475f90db050a4492aadc61527b2556ab6bc2bf2dad16262c49440addb069c1ca4fdf9f760d947da4fcf9fde3f3c1408fdeadd70ea4aff55618ed65582b74c6290b0d5b9e06880d317a95b9613896e388160e52497c58308e91ede2e3892e8f631ec42f287b6adc3177499c56df83ce221a4e8c5e50be62742412c04b0d4e209225ec247097950d60a09434adbb0944175867d004d5b6e00980eaadb3366c6d382ed1b455b5e351804904c55b0631e85b70c861694b6081dcadab0fb41f48b289c83366c6e182fb1b4d35de6f185b30b6a16dc2d28e411aed5b4e70782f31b055b4670a82fd1c6d5adeb5b8876ad9f0a6417c8c1cad9b0bfc72b56cb9c42360c1778e0ead9307c4a0c42c58d460b140218262ad5f19cc38a4e4185fe39026aac4dd18c9354eb5783269a9f35546a78dd70536354a6a7c2a1052a353a6aace151bbe0a5c6aa56c7865a04cc08656c5838e08fab61c5b30b6e09e407d8068ad83090409f81dead7f010405256bd80aa01e2b5dc271059d5ae618c8396ad6f203c94756b580ae5a7ab59c05704d95ac6320863d10055abe3628732ad5b2174436928ead571ad436856a980b65a7ab53c05b04cd5a9642e96a390da099ab50c6bb0c7e19043758732ad3f1ae4136569d816a0432100c1e70c360802b4dc53d187d5a660ef823ead2f192c32685e30b261452b4ac5cb0c99556e2e1955aad274f6432556918c7a190c120568f84da5a36368968b91c621c297dd2fb05c15a262ee8656ad0f1014ae0965101414a1601b845d250a0362b42c02f24115a0e01a9208ad0301e4b3fc8b71045570620295c0acfb05cc1d08634acf7177411a931eacf311ec29c8514acef177411b81dcab8308b4ae051ad82164e427eacfd5201643d41b191acace359c467a85391a1d59d61b4835f21a13f567ea900306d243a27eac35d06be3f52b39d67306d20d7c8755673a1f20d8c8d756718a6a14fc67c566f9f92410c1b49092acdb4084886836923b159ae2368502a97318cca5c55498a6e5522b34c5c90a72191a05ec165017a009ab00c5c92c01599e2e4864c902f1a2440b56658bb202340bf81daacc7186c76e8648acc31bc4b2fc6a90e29597602480eaac5718c431988069d4b004c00f863301d53a567528299051a0a9474a4ea5ac560a7c1438ea4ac5758ac74b565b8d5a1d82468c8d1183959661a380e8acaf008400a80ea98b32a245bc80d318b159560e280a0a487170c9215653906e23c2b28c229043d593e0698128ac9b152c3294b8b846e4cf254ccb8b01ae034454c48958ea222525c5ca5f01aa2e2ab25d0f3239e578c7b3564985da0bc417790e3235e578c7ae5647a41652bab22d18523220d841af835d23563ff42c890e0a4cf18c43ac926725e1590e41d886703fd59060f58880a737172c1d28191273551fe433947e912b4edc0bd88d9112a0ddab1fd0cd22260bc486f563d9e5a444c17e90deac770d948155639a1c23cbc17e9114ac6f42bc17b9068ac6b0ee48345633a2c60d7486751eda4e61bdc90d8610a2cf433c1b282fb22ee1f1c8ba4f7ba2ce465c17682f105de44048f695e31ef521864308788ac63024c0438026ac5f0d0c226562d85ea3f12b15c29321655596ab2938cac530af493c5627a30a43c417d91c6a1834304b1382f505e63d82b13d0eb05ee3c8a860d15321820bfc79e56258b9a4e6a8d8d1b12c4a460417690eaac4b0bc417a90d0ac4700740c451b1a2a644ec17d90c0a00f482caf580e29fff3ffc80390ef06da3f3a803c36b06d2401a7ffd1b11ffe0dbc87151c1a366472c3bf91c0ac43588479182ed1e99588617982ef21a1587e79e913b05f24302b0ec6a904c1586e0238188ac33189406b8206ac2f18a42ea8656841331740688a9c83ff07fc2f38208ac2b295c2a18b38ac27172c32456118a2e178c323560f8c2e191ab06c0e91e39483647488bd10ce186c906560b809a1632b04c04d00a2161ab03c6750dad581633880130d0606043ae9304ac07186c10256018c32191a2f4c8571192215431d80f108f616842f48514abff174c0da55fd8e7a57ee352875cabe74bc4af99304ab2310ecac855f98c5e) (ReplayFast.packedGroup 6 0x832a1cc623287160be9bd8204afef0834102833f2fee10aac16c271076960ae83c8e93052e410aa9dc0f1098254ec10254ef88f253ba96dc1e70322174c96d57fb914a165cbfd582989ba1272c13d22d0855609642788caafcf079c2ea839f2426217c45188a50b3e219c47287852fce080ac11c0cd0b2e5392066c62503ce0e7c3b583ed2a4653949098e710e8e1d3c0ca81971142228c45287991d9a219c47287d9040608143c486b502f20334a3248818b8a1d4444054c781a6531cada5821a5b25baac0fc41f07c922060f38880b03b0fa4909581b874e0ce421454718a6a51c2c0cc3a3185124e61f68938b02f33242968c28aff31304bfc5815924a22ac212525d8e6234aa49cc76b1272165c92e543b8ef250eac09c3391895604699381deb01f1ddcc06c40f2a41602e0cf83b103bd5fd607797f4aa470fb43b59751084a165ca9188a4b0130ec4a8058078c46568ac02c74d0ea234d2c01c39f03e20fa4aa0859710bd55061f481f1073e484c42f97fb114924fe2e295408f031dac0f883ef0f365014a4d893d127e2264472878106c20ef2413c80f104d60061cf9368afff176c2a78652a4bb49743c246fb8df61342bfec53724695fee47294b4aff314dc28a44e5afca1392bfbc0ef019201acbfac33102a51c2e2ea870a8aff114c2bf57f389261682bf8c5d52bd65ee2bf7c3cb06515f7e1e597dea9cb1dacba849438982250a3c5c8e511721e2ca72849cafdb1ddc20c87f2a9530ea42e9876b07da52a2082c47f02095faebab891aafd31ddc3f557e782de1d1438557e588ae1d14b8444df88ae137a486c17712195f8e3ff9616afc31a7436b57df81de0c9a19dc4bd00ae0ceabeec8050fd95f6e3ac9304ad4709c41a2832699d3000402b96a31035166626088c311ba1664a244c9999d232641f68cbc99d30fa41f78ce8afb319c4bebc6830eb954ce3349532afab0ea440457d3873e2cbe1d28b2eafa319bc340875caf9f1d343a88d38af9b19bc33b86d6af9719c433c86d8af9317149cb57c7833e0e52be2c271160b0e541c6877306b5294e582807314a553ee02894faaf8702a474954058ed61e6c1f79404af83013413154a98f0a24649358ecd29525062bdfc04d2b3d5ef60b3835aaf774a54b8457b98baa1c2ca3a96e88907120c96a55b38cda56cabdbd2730c215ed637882eaaf673b34a4d521585b20b3c3609214aeeb1fe41fe97750cad5ec62e29372af5f0dec19357ad8d52098abd5c70319295ea62d485ab0721022e241808b09715e9e0c8938084b319ac12c57a581e21452bd1d78b2bf55e863fc94638806518abced79d211d5e7e335867b0eb55e767e281af1d1d5e6e1389799871a0e540d1835aaf2f0644aa3579586ba4012bc9c7770fe15e462d28610af1f1cf4bb8578d8d4a1a9c2c6578b8cda1c4633d8710af1317142e78cfcaf0f1d34bbb57858a6a583abc1c6ad04c55e063b59398ab3b0e94ace5473a3ce10ec858452d8d9e187422c9472821302fc1974105820a14b40848026aeff1abcaaa577d87fa48a2a73d4e705b121ee43d9288aef70bb4821450d8b521432a73d4e7014552761f7949caef30ff4a5e57778b96192447588e5263252daa75c4b929d612dabbac5a929795dce1d18a84aee31ab43ae576f8e621fcc305976d8a5614bc23f8564aed318443799768aed71c0c3d857698e6213429c1c3a52705575633595d4aecf14fc55b57658ea215e2955c3ad25555d8e17482e704f95d8630b95deaebf0eb4b72575d8b5216acb72575ba64e076a9ccc19127315d66212885f114617ccbabcd5726ed4e0eace859f270535662ed854f1ab1497e1f689390b2e497abaac90f066e30728c4d18920d939a61f68e692e9f49ac766974eaea70cdc215575187da217c2f98e70a3ab47548474e69875239a29c1c61d27054d9e3bc848524a924e63b583ed08524d9c45085f312715d3e1f6949b0be650628c4d1890ca246428ead1e30ca24752ba6d26b1d9a08442f9949aa89f1fd4a27574ba2be1dfc8b9574985d619ac132574788a615ac2df5745974a5d0e3678b72ae8319042b486310f3a482aa1ec5d902fa50f2a39c5c528e55cfe969869d2d5d0c2618683090fe512be16184af00a54d5e07d827926ad5cf687e919123ba5b3c7ba573b86060c041ca57398b4616c40ed563fac7e5cdeb9b82fb05da45cab9bd1a705ea451ab9acf590ae63bda8a0d14105fa0bbc8b45141a3320bdc8a057338cd619cc36e416d833205b2b98c5a30b620772a87c5a92a1d01a60ce8068ae5f587413086ad0f995cb677f8ef305f63bdab95c253049e0e4ab81c5af0ada0d6c1c953cb8b4e4f2a9abc48300d1265604d970f2e05201e25d84b50d42201a03fc5c526ad01f64ca8999004d000603e800100fd1e0e3c185950f1551cea39878aae53067c04c83b103c1133620c8777033e0ec49524105820a1332aeec4112bb94b3611082230bfe4b3247ac76b07da23d2b93c79d0fda4d3c2d49266ae4b176c2a78654ae471c0c5ed559d8ba605dcace5721834e105c111571f8aa219542d385ab0a52183410e55e98cf2093c128867f0e660ca262cc3452bd12a6654c8c58a7c3174c9f0565d8d3e0582b2ac0412ca9490e30a92429113079c444492f8d5624baa1ac2b328695936315964caca3066cb285629817259729f9c0432c51))) (q (ReplayFast.packedGroup 6 0x1ddc2b486410b7e4f6cba0802700ce0e5c96ec6310ad21e8c3e083cd25ba4bc2aa0c40f0eee54842b4819f0c8217642df85252cca55040aa974101d555062ec8569081e60d42ad4cf79146219c9df492987d207c4494981c966f0c4cbf64b1d8732067c9ae4adf9252109204ec09d094218b492b8cf7073e550458e9357166e1dac1f68adf03ce220442f8e711666165caecc5e52fcd550667b809d094218b492b839f27f64da459b4cf7813a1284316925727f639a41d485d3174e05cc44081e7270a340c41d866310ce155c101862519ed513e0f3885ea6af104c825d3390b52513a674c7450e1527460f3896982e61242439c6250405027643995d9094225a43d189d112f625e4be98ae711022d0c9d6840b013a0fb45a687772fda4acc514c7570e85274643995d90ba60ea44e88e6903222efc0b981e724424e141988839107649ac433820d040607fc0778625019234742aa815893a325a425088730f4657643bb97ed27b61ca439787a30f822ef43a18a2b14521a1444093ad1a6525a64398b4b0752202465c487392d221ccaec89d119d23f662058803212d33a61f68aed03ce186c47c888111d22d24ab1886702de08141c08b3d01ae2c6a04ed087021e0ed413f809d04e23a24674904a93a312843d193db0eee1f043a18ae912fe618c44093ad168925a643995d9094225a47ec89d111f260045764fd9873e12843ce83e903e2172cb3192132a8222a4494875125c2185c5728fd90c9925a64b58adb12d24ec4440956307ce5b54590877702de1e749d686310bae61043f949d191e222acc0e41a9810a06a49ab4873abb2605cbfa85cb07522744c4395df2ec223e432698810c26179c5d885310bae4c0c1c084630e8a05bcbd393851072206493589250f061b3425b84b3013a4c9c2dd83b50302059c43958878b960ea44e8819111d64c649c298872b0a624e0bb8bbab10f172c1d4819111d64c640dc806b270a05bc47284a1275a18c42eb93050b0e1d1423587830d9a200c84983b5068a09c413282d2afeb12842e587a32fea5d8447c920f0c9a2ee47ecc5311fb24eb45d689a12fae4c0abfac3a90b96064447388e911d623c49358867263222ac0dc806b2fea12842e583a911d6239498c938502de621c0bb8bb8b10f18c42eb93050e8a1e143b387c11079620647c920f17755fd60f3861b2fe9605e1d4880907520644c0b5841a5661d5c9825817ab0a2e42bebc75730b94bd619892f4abb3341459a839f032256145d244a1b03e128467548cb82de0762250c4a1119659ec40295d90e9615c4ad455d9b03e232c66f84a12bb259ec40285d9303e5ca4c4355d98aaa0e040bf93032bb2605c34f97d6b02f176431785690702118c04d984102fa12d42d9857f241613249165439b11a16329b9c8e911ab219c45d44a1b03e128466944d581ee056a250c4d511961774311981f033e5ca49b9848d0b9e62043a584591852605c2ba86cf073223540f0925900d612829b9c4d5119650e4c0f988126e61ffc32d8cc8a6e717143a585dd033e188c66492570ab2026c9ae85fd0bfe076c1cc816f26e64904469891b12621e0c36684b7009e06240b38b9d28be326cc48c777081e54841cb831907ad6206a1c981f19bd24fe1d18a7a8943173c49f859b094160a692c93ea9197232cc405439b03e334c26a86630ab2607ca1c85cf199150e6c0f88cb09aa5f8c598874d173a079c33185590a6217540cf97290eee4954b3284792f7205bc66486230c52175461498190d9e615c3c5891b12422124a1c92593052081ac40d81f1661372e35386a525e113564028dcb3102607c6728cd30b9660ec26a8c9b271e1e3c9ed8cecb11f4dd4c46c16f1175232ec0f988d19d5216e465885b04196236c4092db874a4b6a968d2d12709622e2658526b1134dec3da5887b0fe3322c42d3db1741620e3a2858a89ab23a443381e70c761e5426a958ab103607c5ce587f8dbe42acc3ec6cf185161ee3398712b0af0e8cc2b58798de2486ac3bc2e7065961d637f96ef05ee0bf489e52258322489410658738e965082486c61f121948b62aa84630a09109e213922d04091cd639a971cab4b5694a4d58718bc60812a88c4f52a2161be2ab8662b0db189406b8204acc70fa4b31586b8c1e5f72c34c1f12df95feebfd8424afbb1ddc20c97dcaeab11b42c644d591ce23a46ab84d4921f243cbaa8a84b0cf0cdc213586581a20812c31c97d30b961864048b90b0bf5d14846405388d64c9caf5960900a55436299950cb0bb4accbf6585b84e21ddc20c8394a98b1304a6284e0b087494c1cb49d18b960fb43b581912e9e27444739843243d61662e5983aaf63187cbd857f5840a083421580c92fe9615e3678782abb3118c04d95d8b0ab16b4308585399ea1b3c61c585187521242c27c16f2ac561362a58654b097156433158498582097ab02c0232c09611e2369708b08b09e4b5f54d3a9a623aac21c5e70c91610630585fd2606118ca9586a50a0560fe3c6887eb07b17bc2f19376b077186432455978b96565ac1cc7510f0560de16486deaeb31d341cf8425114a2394a5a97590bce217aa5ac59729695feebfd885eb06b19043bb819f2a4214742df58338e625fb2bf2c7772a41135631188dd09aa1ed2adcc59f2b714a9e2c392a7260950e645e8d5728725f943d858318322) (q (ReplayFast.packedGroup 6 0x23e447888ab084a0fb45008b50811f12849fd808f09421e7404081e700ce173c5a581910752202465c83d50e3a48840b98331270a20e441d925d24d6230c433847b041a080c0ff80ef0bc60324289853102b1023e040806d00ce12841cf877711f223c445588e910ce239c461861b0f3a19040f385cf2cc64ec4440956307ce10ac10281730fe603244be8b2512fe2d1438e873118b215a43188b3f08f614e4b8b8519097e03bc30892f5011e4aea040c06d01020cfc5de85dd2e510f563bb9502867f020403680670b9e5ca4c0485d902de2a2c5dc409d809e24ba040c493013a019c5748bc30322173c31d876b07da5d3c5b68919107217b42f980810f11027603680670942124c240946115d22ef40c88777081e548438e89a1134a1e74320834504e21cc404e8bb52cce520423d877d11ce23ac5dc8bad11864c642b486312e2e146419f84bf01de01ac30896a302a62c741ea80e13085214617f907489270ea45744481b0c22ba223ac91927de248a214c6af08e9020619f949b092654f2036c39f08520204428806d0902019c2e78c4b2cf6271c4e28c53019a30e2214c08100da120461584a08103270c033885100da120425080811382314a040c64111f223c445588e910ce186c0f3848d033e1ddc5df85690bb25994214842b0b7e020403292f4977f220462249c380da120425089c3073e2efa615d6e118952efe62596e118424da462949c3873e270a5d3c16f25bd270e428806700da173cb318c20938323e447888ab27d1237e2c39475260921460368b728efb11ecb3388e7118653ca036c0670b9e1b3c1d3877d03ce1da41f684a100da019c367877d091a1b7c85588030c5a12042ee86552cf62e9c83981491e2a0e6c06b8d208ed31da4212477d8efa019c036848d0dbe1b3c5e183ed10a11df603683a700ce1b3c2e78bc3280a2e423b4c85f2b722292036c06d00ce1b3c24684a10dbe42ac3ce87770ed2103c3f98ba720e60c1c1cd90610f86429c17b82f51e2a097c81d4769890201b403386cf091a128436f96e10f3a1da44e083e919711da61d386cf0eee079c2e7848d11f2598c47388eb24d623943c487830b3e1d141078bbf1102558c3be8cb302de4d82261c04d24f112763a8852c80db120425096e10f3a0e9c033848d13861b7c20787770fe61c7436785cf091a2ef44d1899f0e6202743be8bb52cce134c23d88e711d6230c47288b90a261e243c1849d27d6130c3b687690e9e1d4403688df25f211824e1c0670d9e123436f89c317212efe1f3954a890312045848067091a1b7c36783a7177d120603384811856328c0f38b6d18a5328e5b98c2b8752019c24686df0d9e2efe1da908c96db0ea40c885cf0c761dacba783ed243e246441c94190bd61e2419f97f310a9280ea6c84248903019c2e7848d094212043fa904b0dbe585c1f38a0303ce42ac3678c45161205d4c284a038fea123436f974321551206033848d09020ed41cf86df211a1b3c58495cf1895280647c88f1115623ac98c88e910ce239c935861b03ce0644bfb4481873e0ed4240806693870fa44e0c41921291df62ad96712141120624686df30bd027629c8bb480cf027403385dd2e52019c25084810c5a495cb6a4481873e027425080672cf65b84316925709021df404697b903964f8c686477d813a1284033967b2dc218b492b8481174a34343be89c11386608c615477d88160fb436f8e89212a0a94c298a03140224e43be80cc89030e7c131cd0d26d2328a033c09d07b6019c5b6848127ae098a58ec0f72416054a131cb1d04c63f644408d3684c712849d6863116de098c2058803212e410c1f68c4f04ae0e6a58ec09b0bbe4f440b78b1d09422efc3b583ed1a062edc2e2875100fe4e5c48c85e52f65340e9d6863116de098c5b8840b1706200c12b9100890302740338b6d07b6340c250848126c722046994d03977a2db603383db013a2db468185df0136067cc2781da9a07177c04d819f03b605bc68193631fb30fb47ec54d98b9656929b1c5cb31022eec47486150ea25362681c19f27ae12849d6966504c6102c401909720860fb45bb825717112db604e83db16da019a5b7c5df02fe014a5b6c5df013612840cf93d726ba076c0b784812ac6172c5b68a8b16dd2db61cc8b6d241e2ee25b6c8f1115610ac1998b84890705940b398908903067c20787770a4a54842ef93d50c821e8c2b493ad0c624b54241966509024aec379989106aa1a12033c0671a0914869b1930480cf148404e8067013212845b6839f11f223c445593b107da30cc2158ba786660e6a5b6c5cb174e2db41f68d032b4b228445493ef9d9a4b84ad24d03a7de0ccc5bd4521813a019c040808d07b61284b6a8429833e1ddc20785252a4219043d185690c6217649ea85bf25761b0c24585210c21019e03384292fa64ec444083ed1a055f4e5d18ba7073e5d863b58862885302740cf806707b61764b9481db03c205bc1cc95630b962e9c5b6876b07da10a432485e51ce110a63b588eb11e22394455878908520a942058e8880cf0f6c04e84a100ce5b565d2888119fd550612b903aa87b0d4c0c453a583ce0812033c19f081e1ddc29285cb0bb250f4b32954127aa07841cc80668a4b094c127839680cf103c3bb95210ad219042df852500ce05540a9853106624e943264067881e) (ReplayFast.packedGroup 6 0x5e96bd28299052a4232bd2d073053a41b2bc4d0411f6a15cc81b533f8646550a661c8c324d6330a2a4c549267d5d9630b85430c95545631b86172a295d8e318879d0f995d5681591e706d2445ab31c16503011d8e2b4856d0ec5576620f8080a9571ddc3f945178a32145c2cd94aaab7303fcb31822f0bf617fc29485bb04394d761d7935c91e714f442b88e72b725762437c19b0456088a065c44f10d221bc45888f3104211740658078ae9f004400783cb05d619ec1ad574380561a2426e971f89321172b8bd093088241b2b7cc3ed073a1092b72c2332e515b56114819f075e491404a893aaccf186c324530981d24d0a500c3ed2e992326987985c90af230c93593088b27215c50088c90b261462aecc64b0c9a178caec52f58c32192a109c0f124d6230c10983e70fe21c7497a54bb8426239ca5d5663845e5c7a9e7c1f9279d1d0e3b98742ac23172cbc44275881609d20dbc5d1036d401e2b49006a96f174ca5b48878c32221a2f4c53b0bd151362e7944cab4b131c37e487b8c3221ecc1d54bb81e214f4ad2864d0bce178c2c9821129765e92aecc59710b556e62f3864a90b703c442d8516a5af03c429e95a50c960f9c47387f324d6230c38e92d6ab5f1514b3353a786664e9aad2c53d0c96084c47347d7a4d63b343eb87d90be65be2540ca8100e230baab6c6a309f555761e18394aa97552c222844921c1552e87e844b21a554fe2bd975504c954f622a84510a1554be3c787b4a66b4cd40dc44658aaa1192a37c2e7018d21ce4398cc88427230c93580f1042608442ce946eaa5b064410953978b964e5aa8fc77708321494c2e44df8dfe137a23ac5cb08e9540e2ef95db03bd487e2e5921ea9f3102c1a282712bca0b3c1c682d7064e0d543519762a9eb16ac1cb54ed8c324de2a69c0ef2cf1529e2b5955ca9033b5cba95475838a0b5a662caa50a7a3312a0cd0cf222a0bdc79754058a8a14e455453ef810e602a9f5c6190e114fa61d896e4a7c715b43b053cf86a605b29dec089248d4e86262852aa72f1854bb25389898a61542975341873e4d029b9c337067230729b7c06b03bd4d8e1d28846a6c318fc9c4535b8a7a03c4999c8c324d617cc2f794f488df11bc2c3531f809a0b3a96bd2d7263d4cc645888fca63f14f4a76530981e24bd6a7692d78b3a146290fc3a5270944d6035980aa20f14f430b864711ce49ac4618dbca0971a1492793329db71ddcad74dbd8982330e07894f49403215c93588c911ce5842497c751276e4d6c3c1449d8a72534cb344081963a019c040849d2cf63392250c61b26e6191a040c081163a019cb9485d91fb22e72040c067198661f424686df0b9e128424e8633163a59ec0cf892f0a62020430d8647140236f46dd88eb0eee3b6c7ecd57b19bd3b6e2e785d926123f62497cb1d00ce330cc3e848d0dbe1274b3d84a1140224bc8504e9f9db6441c14291349d130d149b74da988320c241ca42018c3654b4100406984f201a267bd53f0af1330e58e849d2cf6019c6728b1d19ee026c2ef819f03b605bc9ae8399093a155466180670b962e740f3861b0c92239c47488eb24d6219c472820101920554077820d0b3e3a7a661c49d00ce330c2aa8cc899872c742ec9729093a33dc04d930308c64b5a24ec06719a6330c90f8b1d00ce36a42ee972919be30a4c0c849c9b533a246d44cc380ce1284661862d209548862d8819d2661487e0338cd3094218c458e85d9033e599490f848d11be05bc033808103ce488448d88672c32318a910c067163a1764b94921f0b9e48843b5909518514886910806719d9121624285bea443128458e80671d125b84672521f8942019c3188cc32097495c6644e89a0963a2284ac6cf07461e22825c067163a191466184a10bb25ca4825864500ce2802825c6310bb2067c2b486410eee16fc23c987d19a6172c29f86170c8e23ac7ecc8b90bb21e2ca8f84a2900f16ec403804f0969330e6618da980ce3392661c067163a330c04d8cc89987019c6d48cc300ce2c742ef85cb27a205bc5cb861b2a5d3a7e03f8cde9b5336a4744c067173a55cc66f4da9963a17649e8816f0c2e172c033952f173930ae2d494f8977f102c74f4b1d98562efc0408067163a155c3318cdf1a0706441d293ce999f004c0118180994705bc2c64bbf80ce2cc45df80670322328c6818da919ae333c3b594a69b53019c681938319bd340e0338cd31a062efc65180670cc6154466c806709421754040862d0c4a11ec2e9819103ce18ec676876b074a05cc9c29381107220ec3a288db10ce57d49de8da89a072efc250862d24ae33de0338cc899474fec2504c2b80ce2cc25dfc06716622c76040806715163392581c0d719a52a2e0c8956c94031234401987e938f1d14aa949c5a60a16342eb9294938718540bb87512eed27061a296ba92d322641df492f8f3a5fb4664873110e714e466c477d874a0e8c58145ed80221206336835a8103019c5ce406da0860a0482a406780da019c0409729301217742ec816f2ac64d8a1eace7119ee10920acc167011f01340c44067873e0564047808100ce0f542e7848116a222043b58e712bb22d12240c1e70b9e25a21eac5cf07da079c5a8888102e634ec9c285d510764c7c43388731a410cfe436826c82b30e7c047808102b20cfc5a581e727410cfe1f68d4082b3))))) (q (q (q (ReplayFast.packedGroup 6 0x64563188716aebf6454074991932421aa4c8f84fb00a2010cbaf82ef1f6e4174741811b3246419c2b98ac72c161f2cc935929b23a416ac93d92501ae1d3455e59258e9a29a2c91c6a90e215d7e074991932426454354975f0e223c6abafc0e932326484c8f80511e22645435484fb1de215ccb0e975f158e0cdc66f83ad06da3c3abafd61d0e8a1aa427d80512c16162c3e583e507c616a42d5975eb243648478482ed1e09648617c82ef205d647eacf9914b23b1dfc830591981d2645482b99190f961c5ac8dc77f20d9646678582f320621aa4c8c87118f8e1c443ae59198d5213ec7dc959f20ee582c028906f322f15cc56380d101aa2ea2c8ad91101d261c2c89c3cf0e820d6ac88d91105fa0bdc82b5911a0c60bbc83a58719e163c5c1788f08906703c40f380d1066e049c41888331986219cc38590f846a020299fc279267d609e19b80d1304e07fac86c22f31f9642ea838926a6a305d49a8590983ee0f9c322954cb20f49dc2c5590586724fb2c81c22731f95a4e1178ea8a7d3067c9f447d787da1f5a9d0c61b03d60344b4947d9a7421c743ec5901a08e40c41428e84ac170144b0558ff84b6183ca6558fd81fa5c82c7dc2430482066ca5058f98c4205d41f486e2b1ef0ebc3bb8394b1bb11ec29d8518ab47189cad158098c36034419b92ca963b08fc58e5807845a636abc3c62703d62374c044a7594ea1ed2272c84b109e22fc49b87b50f6217bc27256ebb0da17ccc035643874258929dcc62702e65e1a9d9c3a9296a5baa08fc173073a047c0ff884910ce4c6445181b1024210aa08fc11f023a10ac9dc81b090cb246c491892510ce03b44558864a4b317cc102486582e60e740ff98dd036120fe0b984a3ac8606c2067c3a908f601c42e88173036220ec41f8867111e49640ff8377093e128c9d980cf01a21a3c122886508c155260698dbd10625522c7ac7fb0cb163ce118933cb1e314eca4a57fd8c4a034cbfe58ef8c621842443c1e7110d4dee9bd8884b1db07dc0cd8227043d24464888724b1d7066c20894a0b1d34dec10358e787ce63961a3844cb1c70bf48475653808607629f6d3ed11f14b2eb29864a822703bc08992cb044954ee0f380d30a6e54eac70cdbd1089637e47488f8b1bb046c21558db81fa5772437c19b10dd5f0635697c0ae3f16fc25681e0a44b094c127838ca1731a34b8f480b90da4a2c936866110153a7e91290b905263a7a912c255053e3a7a430c1e701e248921d3c3a70d9e1dac43058d98c5e118c28158d7883a042c3f9860b0c1e14bc2dd8224b1ab1fd4b9358d3aa0e0c6cae9531ba6361922be4c751074a5f22958d2730de24ac417558d182e6186cbbb58cf8ac24c0c2b158cd82de1c2ac65c35d23894bee373968301624beac64c25304a20f5ac63c56d06b5496e92d93b2b18b243c6318c29066a2ab2c61c74d0ea23032c60c8b7104601da942c499250928263208a08a5d3067497458bdb17a40c2c5fc2f7217d61ee334987ab17b415c1798f0a89571d4456340638956018c245522183324882bb4c6410fbe5da203fc76b00fd44d60b791349ddf034c77746bd8bba08d4b9444a78d7a129c36f57b18e96517c476c8ed2f6162ee0748633241562e615f928cb16f059c1fb835aa74718849d158b5844e508a979c02f2d664bcc90458b385760982c58c3cb06b55a0e34a82ff2d0562be3818c88b15b095c750584d8c566132c55c5a900b95bf63cd81f107de5bf2ab3c1732acd21ae0b9886aa91b523434253a18a964e82437c22b0bba62ac4375825b04a4e32c55c05d043d62a619293909da7172c769971c811306740449244aaaf555c3f958a787524da2960c3ed0fae4b0224ec5c908f61272c52d32711bd583e31493272f7155360d39322aa2b14d4b07951511cd4c8e10f932304492cce227954c95670fe41754a81af1a163498284ff0bae11ca529ca53150201d40378ab294a7294c59958a389ae125c22e45478a22151ac50c14901d1627e1b18367208121e600b800f0149028600b800f014120b6079882d10f162762ac85db0ca5626e11a9688a68f17449a358998bbe15fc013808909695f0e08780712f853b860b79676843b066c0f08ee1026e07cc10e5635846e5a226dec8c324d6079c6de54c58c4a1c2cb84816f08ae53140ff55b98aa256e2a94c1dd2a52076284bd0972c6a4212c4bd89706d20d8c8d95897a0220d7480458959f920d8c842405980b201eac48c69f0eb9621e265852eb10305940fe535d833e08cc9ae587f8c4a189c68d48618b962182bf3c86711d2192a250c5cb09415e961179256aca7594c09356b7af4a5f9ab3fc68d09320004b3f845c85bb5adc16e40bda4724c9202ec1e103ba017402080bcb0fb15bc2b48188b0c7101422654858f965212c30c681002a0d6c0c4950f072156ee0cd82292b755d6e2ec817f2eb5617e0cd95bca8ff188c069947f2b15615634684bd08ba22c44345853858e07440505843a76e05ec46c884f03fd6106a4c95568213042417540538bae014ac11c84f126e1c226dcc6f905d536de6db8db90c21145e4618ecd0a2d605e2e983a90f096026422892b264a517c674c16f19d157de2ec862f2bee4c1abfbc7f92c2d5fd61e5974f06b60074ba440a780c20ab405357f3a1a643dc14690b6afcf40c481a82a320755f4e7e8836721f5) (q (ReplayFast.packedGroup 6 0x1adc21482f71f6e00bc41086b70d6a4112410c42905ee0bc401788211cde41744108e6f08520bdc7db802f104239bc7c888fd861640b2410c27f1f261a4c21482f7005e49b482f88fd120222c4410845d09a64184740805500f2043c83282a901d23c12832c0e91e0d418613f842905e200bc818904732320ab408796bd1d09417e13f86930da141768188f0b208e0124155857b20b341b43bf9076a08b40b4186903e9f6f0aec15490491e0e1dfc024857b20a53a067db8e81055239fa7dbc2b3057a40b27c9c6932d1939be13f8f0908520bdc178802f1cde3e4c15e8f051f223e5601f81412a493e4e8188f0b1f2a010c7c94e6f9cfe3a1472f8e6f009202d2784c6b709321a4c741d68d097910a682f905b1e1241743498429005e40bc37f96b31f6e0b0415d82c31d066444830906530e2416495a4fb7a0ce1a4c246927904c2013402186a31f6e3a0c83081cf115e21b4822505f805e40bc37f905f2d6662e4c8e9066a0b323f47db804920b1417e017902f0dfe6444c3880490af6419caaa86a33239073e01d81ce9e1300bca29902e885310a4017902f1e120afc83082bb0dfe416cb59877f20cd416645895389e1310a4017902f1e1262e48304f09805e40bc261905f1d0600bc817927720ba3edc12f8f092e8622bc436929b20ce58b4822c36720b20dec25e9044ac6f18bcb05562d9f6e0db482d4429805e40bc37f991130e2012493c802f205e1bfcc889871009215ec833869120be3a0c21484fb0d461abc830905d2a724be448092b5325554e6018849908be42e42b884d3031200741884429805e40bc37f991130e2012482f8e831f6e419482e9295085213f4a9f5065805a09fc017902f0dfe6444c3880490af6419c348906525f222dc4808823256a416c0d7993d0932418495fc6a32aa94ad613f82ab0586411483086b7248b12643685065805a00bc81786ff322261c4024857b20ce1a440e78499256a418282fc02f205e010c16290610af6419c6d182c132553e4e09595249b47010c93c409d90f2038a017c2fb05ea0bfc82b8f09005e3a0c0a0809d0db710e4163834a8cc30a1c35b805b2d1d0f763dd87c92a71027612a992f0dfe0274135c3692c59027617d82f520ae0bfc784802f1d06050401f8da30dfe64a407480e3003a06240c0862f0bb2482c04e84f525e21eec1f2844120d1027617a82ff1e1200bc741803f05f6415c0a086ff01c603a431784c90a0663642c1887932620b2cc9d402f85ea0bfc78482fb20ae1a5437f825500d600bc04e992304d664bc14d99371f6e011c330905f092e0f7407480e3003a13241b581890a0616048334661808e0524071801d031206042ec951c84df0ad436d426b85f60bd482b86ff0872095404e992305fe3c2413582c9069609bc0a4849720bd09be01786950696043c097814907ba3e4c82f82853146135c8229283061a23342a3906484d71bfc12a809d324600bc17a82ff1e120bec82b86952c6e0a7c24c826b32620f7433084d304dd198624c829f005e1a5422e92f91216240436886610e9a1c121eec10f025e05247c9905f00aa5a04c51426b85f60bd482b843932660f9204ec2f505fe3c2403582fb20ae1bfc1358fb70096368cc94809d32620dac1b2905b20b210e40b383e507b6062431887a30afa1f3490592dd01d5027602592bf0b06027427e84ef031206140cc8165248a184421c87bb07c909ae17a82ff1e120bec82b8da30dfe64a41b1836f326e416483384390d5609ac02583e507b658ac1e692fc84d71eec1e783dc816b02d4135593784aa64dac9ec07b0002015408795251f2564ee3bf9636b273134cc50593786d264bac99c7c120d1648ec919036b25f40d417a905aaf3b1f0482156b3a5361644356857b2aaa09fc0148051008664ccc88992f31720aa415d9937325a429cbce90510d6e015c03d881b10da5acac9bc2f71f6e4174830905b208a1264ba181af00ae64d645b882300f564ce13f8ef130e23c5c7888e5f31720aa415d86931e2a3c1c78784990d6e015c0d7807b1046238c3685931a0ce0bd485659299b420bd46e05923a1360bd482e562dac5a3eda84fc573213d58de83082f5214d09be137963705ea03a478b99291e395cfe16381cb076958de0748f0884df09bcb9f82f32c6d09be137975f32464fccc97ce8f05ee3a0ac91c26f2ebe1aa474a99291d253a560218e94ae7f40bc17b992284df09bcb9f82f705e6648e81e99292085645e55d80d714cd5cfe137902f2c6f0bfc831992920d154161e680dc84df5d7cb1b973f0d5209bca7d99232a0a427484c98b30efe4222a82d75f2c6e09bca829917325d5cfe15f973eb25f3f24c94c7c30e2d645e354806b322e62cc0ec9091035e2942c8ac86d0979294652880d501ae2912528ca5101a22b82b1bd75f04de58dc03598b9322a1abca829929057610e41da93d10bbe64bc17b8fb720ce418482e857309ba1264678592fa15a426cc968fc50ae633c406a8ac6b22b62e4c599928ac6f1d7c3e0963684df5d7cc8a99232c6e1f04137592da14e126484d5915aebe6454a82d92d009a13ec35186a924f20aeca82592d809a0bdc83384fb0d4649e483082bb32556456baf89c50c6264541379636b253541417b992920cd64ae3bf905aaa0b42b4a8290a6b22b64544e25927a162647e855877f2125) (ReplayFast.packedGroup 6 0x413c14e902c98570ffc2264b87869a223c1ba4b199d763a9c1408e9a96230ba41eb490b8cea1de41ad839092030104a6048fd806242e244fc23329f921e604c824090ef100c1ca4861a25e0a648914647841a239c2cb8646905f01040c34471809e11c2416c0e918f22e1c58c8a9302e656fa392c021004a07f4a5346db96223a32357c62d2b1a14461188bda892b0f6462f438587060e1499f426f8322174c0dc8839107649ac43394e11a0658949c68c8d19221894b0b85d518f608e4b26826e892308c47544429a536582c93c43c9845a096a15ec6252a7509be6378b89152a321403888608143079c248402f805e14e463a402f98d614d4632400b878e0f249774001805e10a417882bd2062000448083e4800300bc21482bd05e240c4480802f08520bdc15e8f05001640dc050992f05e240c40258d9b1b321b9c05a826d07b63e44087814102920edc3d18e7f20720154288903f092a000413387c52085099e02592fc80033e441db8055016607e41728877101e207c133902d04de01e4000802d035606047da4495851e1252288c0b30a2220b4172426f891a126c81d86a104dd0af6050800b08520bdc178945320de3c4484480490af64274b6b877f21310736024857b12150286005842905ee0bc401780a1039a3c449189276839b555412f86af2465028605090311e0a40dc15e81cd207213d407441cd857a073436d8e7e894f0e142df41cd8d12126c0e68f91094e0c2c8168725062640fa392c6b51d05129e14988fc839b01ac07780b300aa04640e642bd8d12043c0a0812f029239fc7c89039016601540e6c1cd207e144490c82bd01e5073673f8f910936073424ac30d2059073635b82930da25a2c93640a181423c1481d81cd206d113e35c851101e61c9415ec89f105d09b602580e907b60f9407184fd0f46482a0e6d0311b3636640af82c908721a84025845107b60f943d1962b2f961b6491084a682bf0b2421c83b481430734837977f1e15002e21482f705e200bc050826d0016057c0e68f0b257e41ca0e6c2bb3172097c78a415f80621a4c37390311e0a40ec21c82c902be40e4c5188af25160d2c0978f9101664ae4172415f82920d2a005c26d014210a417b82f1005e0af48188f05325e40ec0058fb5035e057c81682b506163e441ee9039029207321eec05500621a4c24b98a3023263020afcfb5035e0bdc78282f1206200c43498057051e057c81c8497326a628a0afcfb51b3636640a4835f2066057c187c36d2081057e34f80e90e7a13ac27b875d0f760f743088011079a49fa005c02f057a10a417b8f0505e240c41368047016a3e4402a800b1b3600c434984570dce0c3c0d581890ae217640af88af116e4a2c411844f0c624bc43dd9007021e052403b84972071113e7c880b31cde0f8a0afc0310d26628c23099392071002e0188693089e092400e815f01c604bc0a48f91207202cc02a800b31450c3e0238031089e09240c2930d030215c4269801d02be118407188b7025e3e440599526857b09b403580a108520bdc17882bd20e63c5484680490af642a418784fb0cda097c154849506c241fa24ac1672f7a06041e18c2b2f8d0c3e024857b215242341b68fc2857b10a417b86ff257e62e4c38426d814210a417b82f104da0af47428e5f2dae3a3215ec2c527e641ca136c02f1cfe00bc050903b08520bc481882f71e0a0b2c0a081cd92020d2a050c45708520bdc37382f1005e02842468499092a0734187826d057a097c93c80431cbd0af615d82c11d0909b68188f051cfe0af4163809d807e02720e6cf191b32366c8188f051cfe40e415e804701d2038ca9284f7002e007405688791f22028c13f8e8100b6073435b826d10d24a7c17283b71f260f741f14f93a5e2062278cc04d0b223c647858e8520e2050c07480e309ee005c00e80a3031207349784f198b2201349f98e5f1d160af4485c0e901c613dc00e88e183120604382c5d925e10c3e017830f325e1c14017842905e240c422b979d0ebe410cb74844110090c3e050849908520bc437f96b3061e646c18793f30efe3a1a391c58d0c5e03a2187d07727e63a4215ec14102923a2a050c42905ee0bc401782bd014240c412f8f0a81430af4050825f061d116e0a08061286a02940cf9352861f10a415e80a10d26113c17b86e704921bfcb59927927e63c6c0268e5f1de2073c457886d097a3c1c1868f190d6a1d1c33340a188520bdc0178f05014240b422d8723061a40fc18784d7314240e2187c693061e1172391c0311cfe0504074445b805e10a417b8f05014240b434984d3061a40fc187845d08b600a4018803b0ae239fc7da81412c46038a382c77f20810c3e35a86e7115e4be4470890b0e461c1482187cf0f5e0c3a737c3b705c924062209042814300bc0508e7f10430a4c78440a181421adc017842905ee3c1434981411f2a3e4407484d300b61174457886d24f9028635b802f08520bdc78282bd0d2600a4018803b1cfe3ed40a080e901c65494269801d01423e440e5992f052239ba15ec69308520bdc017827f104200a4018803b12023a0435b82bd1e0a39fc7da814101d2038ca9284d3003a3e44737d26d10d222c422d857103110af648082bb057a15ec743877f1d21240617890311d0a15ec1609058904310a417b82f1005e208435b905d1042))) (q (ReplayFast.packedGroup 6 0x60c310817508b215dc9119399141e125c24c895b0aae40729eec451002a00940c096e8a7b327bcc008a40a79b44547c582f322e91c963ce872488b3189422c8576a7330ea4038941ea7170bbc78e536b85ea383a75fc62f1d7d4d7e50d93538ad6114c2ec8a08a6a318c42c353478bbe28229a1c22f30dd4cb6b7485912e114c26322823ea5fb177450444238f66355c21152d988a2005422a80210c56154c0718504a5a30c9411252b983d6186ca2092b581a24f627ffc1f12f2d3aae7558fff06c20d94be950c58ab647ea615c34718553d067a090d5218a0bbc793529f86d241ea936c60f0f9949262029650a4731d149445233a5b24e12918c7a3243124362e3890ca43b05bc2ec8586a433190c0fb94a6a27f005401281892ced44be3148ebea1f705bc0f5861b26bd3aae7ff8eab06be0d8c87d5123845a63f27a8c643034e5d1a301c6070c0616fa2e4c5c928213d067a082f905e644fa7a0cf5105da3d0285ccad1183203c469850a39e4a3cfc17a8f6ea13b081409281e529912036406889ca1330abc26145898c361622459c3a51165422612b90d2a0ff4b440ff506587460e9458650618c624bc282fc62b0ca539be0c88e6ea0b30f6438b504f81ae034455f50378c5a194a7dbc7771005113e372844e9b531a2c24c81ce992f09a40b9951699031cf493f9799004a4872408c3cb2e911ae67a78f2505da3cfa123c2470d72204263ed673201931ee11680fd31b657041a38327065e31b60fa94549523046c0ff42dd8d6e0b72357cfb731e5193e20998d484df2a549ee8b88819f324c067826e8a2312ec25b84670afd09be9fd8c94819f324c81b83a5019e318c1ff87fb170a1abc3b590371b5218b41378271075a424c1c6957d0a221754afa874502e65e9a137cc630ff609bc11c84958dbe2344855426f983a318c3fd87cf01525024749851104de1252067c0cf0d5e325c81b40cfa06e105cc86864f019e2a42327c39907520eac6318c1d0ff608c4b1740cfa06e1abc6d480cf18c61fec11886c72f860eb484940cfb21a2e14357876b206e36a43278c7b0f4646b49c881f718da03bc316863d00e231f4640847b019e50540c281b11b2a20e430888c32a15033e316863d0ae215a495686110abe134c27480cf0e8a1f3263ec5310a764ab482e8c7c8c9f40dcc538c5f321a2e1435790371b5218b48d693911d52041c327865118da1dac0388c810a764174002949119111abe5c2876b206e413c63187fb0d5e4e6424a504fa09e0fb45ed9037314e317c24686c7045e40dc82783e70bb636a4316863d0f4646b49c881f702064164548505d82e61884be4505987521dac432981700fe1d1464485692bea4c0c30886fb07ad413e81b904582e6358a81bcda9162d3b1e141918a9b532e2c5c28c631b520fb41cf88811ac6548c6748c889b7b1e6cc344da9970a2e2c1cd8bdb0762105c91289d310dd358e3b5839f07a9325e5ed8b8518da079c5b64c8b87563b4263dd8a718bd31e60b988ba98df106c0d3986b26450d563b9835507212f766379764939b034cbb2923903fd272e1d7951c905b1ddc6d448078336089c98b46c7905a31b46458b85284e201c0748b8b0e2e1b1c54889cb18f631e4bfb971b18e5272e0698f1d1e2e1fe4bd58c968d8f201c5489427100e03a45c586c717ba0fec6de8d63139a272cb6a4d638c4a034c2608d630c72324c62f878f03d655bcac54dbda84e2e2c5ee819b1b7a034c78e8c812e4a17fc219821e9b7b509c63b46c7a84e2e2c2ee81e7075e067cb3b81e102de01ac6de8c810a9e5c9464985f90bf6184c3c7942d2a361d9c38e86c70fa536f663b85372a91322e636882d1b7a2e1464594271d8e2a440748c770f9e034c3ff8f1c9d8f1f3c9f3862d0ffe196a6dec82d18c63254b70981e900f612ca1385dd0ab2196c9e6809b088e078440381d899174f5c1cd473587d61cd2416c82d18d9320e39898fe95270ea49a8482d905a2e12487c34b121e3c2a416c5db105a318c58b8a9319120f942e983a9267232549b48c5f1d522f6ca5481e707da1d14c66985095272c5ca13938318ed20b66368b850bb64cf46498627162e509c63b882d262232543b58a930a9e56e4b928663152217ec644941701a6546c9b8871d29852a4e9888c950bb64cf4649878f0c72509c63b871719021304937942718ee17fc0f281f724ae317c0748a9101a64d0c9b58d632f0e62ba416cb85162e176c99e9427105a2a4c5ef8bdd0ff2320a549c5db267a509c0f38a931916320c3fc871718f65eac54a85593096428c646817529121d2c7e284d91d8e42b2645ca930bb64cf4a138c8b0ff21c5c63d97ab18e9322ea13810f01d22a4cb0b8f1d01a6520c6394a938bb64cf4649482d8bb64cf44168bdb294a2a4cc258d031915320e32d8a90905b176c99e9427105a2f7608780e917ba5b9c5ea87172e463c5a416c10f0bb64cf4a1381e7294a31e4416816f030a4e2c3148663108a5c942988dbd19053f0e0c28fc89f6f16acade4f9583ce63849c54f938ba24cb278cc41b2f253aee078853b08f60644924934688e311c4a4981d89d4f18acb1a4e83a9ba539a740d6090af539be2e8807129a932163b087cc98eb043c98447b783ce1eda547c013199e5ee2546d55f151e14fc5464c6fa47256d20f1c1e307ad31ae1fc844c98cb) (q (ReplayFast.packedGroup 6 0x82c50a80150042006c913970513ae283c072810d01e23bba3adc13b13dd15deb8285770475116609d803b041619149848459100626949a988811445116622c807d27b6290222cc13b007627bc9f289a482770f6403e403b88b2278401d813b100225ec4db84550ad61d6c9ac8863141a4e0c50d475b900200ec4ce813b12f626dc00a8681004a19bc519894b14361d6c0c1874b02ea4dc446c92411032246c9d989eb1d520e9421d900e929726dc9e189b7100200ec519899d027625ec00a802500362554be8818112c605cc3a689ff014601c473d4801936e07dc09d89fb092220044a2c5d512a1200651e89ef134a288c549897e8b9314ec4ad413b936e01f498989b700fa4c5401d89b700fa11542b58227133a255409d8a3326b2218c5068a1b01a6610a09dc03b136e267403e83fb13d604ec51a84510f5e2004be8839f2e3629ec3a68a1b0b82479c0e3858a827726dc03e803b082a502c515403b936e116401d813b07f6278209dca15128a116409d89db12d6262430d8585137e0eb44b589db0a722624a2088eb1172005400d9123068609c44a580a305ae01c436685c882770f6409d455d88863aa209dc55d0276270c4cc93b914491576754822d128a19142288015004a218cbe881810b1a18bc4fc855d088619bc00a826512e747f4810836f221925164a2807d12c60f64b86494580fa25144b1c8630bae25462288015004a0604be8858a928b25144e198d1133125260b99776928b01f409dc4550ad604ec9ac898112c625dc326c5cb1ced04ee4b189770b9628544a28972807726dc01d807d88b2278201dd2430076218c03e89f3272a27da03ed243007601f44d4813b135223e447888ab13060ea4c848424827723e447588e510c6290c2e5864303361764ba38767268101f601d88630c8a01f42eb813b1d7e3aa411390a882771144229864d1d5204ec9c8464d8c8a1f4203ec645248600ec4318801142a4f0c03e864d0fa3090c754464d8b96285429e864d11ce230c4318645002a008475f80e50aba10349c891e91f0603bc28b87d11292034c9c78a109293263cb89899090c718c4918407d83ee191422a856b1292253c47c88e71186104408980ef2e2625449ac8ebf2a9900ee01d92190f1a48c49c789a68077490c2e58a15007601f45138a132f0a23a492093b7135101f601d8a150ed6005401280210036278c4e7807d073e218a4e7c9e32af6282c29a89cf27224f0c0779809158d278e2e589e3131a279c4a2d5792f0900ee309924303ee285422a856b09a64d6401d8945134f269cabd8a24928b1e3cb86887e80771a04337875b0c8a20044fb8945144e290c7a889a925b2066c858803b044e258296cc9f7144e290c4d48a931305281e50389fca487490c944c6450629490e3d4921908aa15ac9ac863124862644abd8a0aa4874e4450a85cb2f0a239c46185350f5203bcae3871d299504ee09d8133096942a62b08577048527264e490a8a4470ecc44f4b3397164f724fdc63d08aa15ac31689fa8aeb026c923447d87da52ea089d8fb2bb900ee2e1853d0c9623c445588e91aae490447388c30aea490c3d987b1007617cc2f787930f221a4caad81132cf2145423e8b32a1f705bc9b74e4b825a4e426d9d44711d1191e9e1823e8b27186c0f3853d01e2164c42b864693a705bc4e647258472585a22cc459134915de2ef845108a612cc25a809f2e1d116622c8a150aee1c944db81a72b7a26544ad93a113a51e561148409034e63dcc7f832504451c9630d85cb08a21154a019667148223a44338d57269228f43ca94212b1636ccb8687b5019243ec5074577945611644d28577171628f48978e4b144515de4d28459076e25fc2bb8a3d27ba1c945118a4120bb1dac82e4577934a1144ab88a232dd25c240b787450aed1c96316863d26221c92725cee12f6136ce6ab88670c3607ac3ca958b2a2a1ed426e8e4b088636ca87dc62f29fd407620496509393281436789c89ea3289c3a58a42940f1d2c50349d793ae256a4cac53d12b5250e2ef97291329116622c89ef12863d444d2970511f223a4433901d2826186c0f588f911d2219c101816f12fe177c04d980b13294076511861b03d623e44748867040605bc76984510bae161c2c585fd0c621d14a1090fa9ea311644a189d7ae0a28aa4a3c4c11419250e22c89ef142a251c4eb8a2b134a18840f585670c6e15ac22985db1ea225fc5048a41203a1e6c4a1971c9ea363e4c5389b714821ddc7a849d7934a288c4a389d714561144b74970902de1d142bb8a3ca03b28ac96c8a0e93af11644f780150bae11443188587004a0604c0093d51481251e22c8451128e269447c861b11d2219c96f816f13ae288c2eb935093af186c47c88e910ce4b7c0b78d57144607ac22885d70702162c3a2945f12ba56d4508494793de116450a89a50c2a15ac22988f91da661cc47488672826275c4a3934712c1275e29e93a12446275c80e839aa44715ac2298a43268e260287dd7dd148515de3139325109e24dc9444459942a11642bb92230c622814515853921f625fc2c489a4a1f711442ec89a521f6161a911ca23134a11640f5961126fd407626689668aef116450a8a05145628f429c87950c325804bab88e888b327bc9ec97cd0ad6114c50292fd134a07ac2e78015004a25fc1d493dd1446) (ReplayFast.packedGroup 6 0x20420e7c697039d029e02180a693f31ce4c4849f38c3661fa4ccc7ab133127ae3d7981e93cf5c1c01d46fb818a1bea4f1d41b00751e2e2e7878a84fb489413e448382c6120a4f0c5d330a1276e2e28cf693af103cc1a45998c6e1662257c2cd095d273e317953e939318fc9c449bf8b9e42524d4c5d329c5269e2d897028107020c74449998ee628a24cac779177d1df61cf877c932318bc916498f8c525fc24c4c04d030125063e9894131b924ce31289330be217bcc4495b49267189406984e3298e22fc2f989330f69260e0f39864930309ec1ca497f8336599407a4743807e549234dc7ab0e8501ee0d7807a848b4a6cc8340db8d3657441224007a402445414f8ee88007001c00196a5241100d601a92752d0500d601a84db022a036a4bdc3cd02d649fa379d5050de525de5a2971b15d1258e17d82fd1e090a26c80828912c640b2144c28b05122c624b8c36306ce445a237c62f08dd1cb639691aa92c70a54824494ba1f2218617e8f24820f218408397f305120a4486d48619296218414a829d2249252e85b90b3054642ea083c281050e3b1a00dc2512ba62574b6e801b020e492a23bc6430c2216c410f432f8c660f8a10dc5a929e9025e04b827f12b649cc128864312c615a423b8439085a25746dc82eb18f619f437b832f07c6634c318861100a65ccc10d88ad2eb602a223bc477012e09fc4ad8eab1296618c4b7c7c107c5258e23b809704fe256c4b18eab12de618c217838c92df10cc3e0895d2f3e0baa4b1c477012e09fc4ad843d0872258c4b7989f12d525be7e7896f06de43c24b7d183225a0a04877496bac763f6a29ac5351581258e216895d2baa0baa4b0d61516952576128800f004202fc925447784a211dc17584050cf6574c1ad4477802e003c010847692b7098493c866b129f003c175494b885e0886ae98886834b46f480f835f23ad025e20281a5060a02fcae981072dba0bac33586730cf608841d6894b2fea025a4a5c40504420eb41c64097859e0b4404b86d6928f3bec78083611df1200634a96848443069405f82eb0de2101418282212ba6251c60e866b04c2585c33d866b0ec231143a8880120820bec8564947887a1fec4a54221834a08844a3494b8cf619ac1ad826104b23aaa4a3cc1d01fa042c5428c4b2d36251a110c1a5017e0bac378867b0cd61014ae981072dba36e40cd96510bfe5d6c11085a9129610f41ca494b990a0f8a4a2d19f1f060bf48fd4221875e07720d2c4052ba649cc3218221044617fc304860f03ea61e490d85bb034a47b433586730a5e5b74197834708820d0c966894501d2012c01f85030ac61b64aed494796e6312c58492b91841251693985bb0a5e119c2b08a8516e6312c61c969b27fd119e284856308ce142a4a1cf8323f60bfc886489fa3f21dfc8ec488986c64a7a443c1a7160920067dc903106c60dbc83590771d5249fa3adc66d285d15de398819b083a042cc6b82250b7251ea0bac5c3108101f60c48027033a48ea033c731295500ee0338a3d134a15dc01d807d00ce05d44f78645110e0c5452045c986664fb22bbc03b00ce26940ba81e70aee17243ad89f3130206441d4894526ca28923adc03b134a05d42bb875b25b625ba3adc067303d1726c0f89ea8aef00ec03389a502ea15dc4f58a330b9228d4340c3ed2eb115de01d8067134a05d44f78a3d225e1774b8693d5111229020bac03b134a019c50a81750d0215dc3ad880091170ebc0cf85d9113d1d6e11997d103ce114444588f911d2219c3ad957b144a3afc2ec858b1926284446ec16f2c311d6e0f3823311165f4447c88e910ce1144abd938f0f1e4efc3ad8a2691175f4431b8a33146a189c3c7971b0e9a286c3848dc51d7e24ac4a388dc9003019cbe885770d0205d44d2803b04162854010801b021a222c519895501e21d344008fb2911723e4473888b12864e544ae494383ce23e447385cb220e4d6cabd938f14223afc512488b948625849ad938e8aef1a042bb823300ce5f4403e935312861ddcb8697cd27d227223adc5d9256d15de4d2875b00fa1ea4340803b142a55ec2bb9353158d15de30d85768eb7019c0ba86810eb62692400c74d2fa2110c7cd475b94665c6c9af4681934a019c01d8a3d25b625fa0bac0670d0219bc3ae817488fb173c23e417580ce28f401d89a502ea1d6cb8284512e1244fc3a5895b111625fa0bac4512e1200ec4d28067227e1144b848015004a060c4008971140e27f40ba888b1f8e08e44a7480188a25c24b86875b147a00542289709004a060cbe6897f032205d4a2e90190932408a3adc4512e12288a23ec53b29b511663168659206e177411d413b873e280a033c07d0f4600ec50a813b08b211f49a48a2b13de2694033861b12b615de3bb92d688fb116409d803b142a1d6c20f8081145629044ad899508f9116609d807d08b215dc1ec89ee8aef01f401d820b142a008400d8a4107da5764086895b01e2102c7cc445982764d5c03e413b80fa00ec09d84590aee4f6c10587f5133a08fc2e4d3531102286a2bbc75b08b204ec03e803b04162854010801b145629044fd83ed03ca20043288577140a2db44bf8235021a17244ad80f108163eba400c07d08b228ac4d289fb03ca1d6c520862d0f5e00ec50a8801140a2db44bf989b0b92256c419c833019d20064d28a2b0076)))) (q (q (ReplayFast.packedGroup 6 0x1ea42fe8531036632bc67892ad0ca617042ed83df0472162429d8d0a99e31e7469f4caf8a6214643ef879d0bfa196469f41b38a321f7c3ce81b310ab1cc46964853874a57fa0d9c5310f3a1ea42fe8659255a194c2d385c107be14c40f581730f3a182c98882390b1234bc29480ef182e0644106885310aa219c98c81ff023a06ca2c4c1eb26fe2b1a28cc56b0a321622642c61b2ac916263f4879d0f52162465f83a52c4916263ce860f031a06441128c168a3314643ce8acf01de186c3ce87a90c1e32fc675938d03d6211493583c93062305a28cc0ef0e621c743ce85190a7a34ba28cc5cd02e61e743d494410b12239c4758caf11864c6428c859d074a06d2639c7772ab131be2eb92a69207186c4814c6984565a22625c41f18dd30d63a69377126a24c407688e5296d2efe0bb8ae68a0b183c282954c94a7175495349fb833e5ef40e3839093c31764953482f8c4e07acc74945e8deb627411d46d182e627822b5c7a90f3a1bd2282c41b034e08ac3bb8391305a0e5a26cc60f04b512ee1a68396888b15bcc63431d882e21ba168c4112a11076e6c98e530ae6391a0c1c5af0b620c6418e8394826b0b440838c1c810b318c2218dee80f716bc2d88392807b00f46e88085058a00f46e88085008601ec6fc86050ad217e470281831c0211146b784bb1c12076c41782c11b1a5eb42b98e070a16137461a828d0269076e01e8dd10976076c70444bb8ada15a4b2d4445807a374404280430af63824702825f05821dfc6fe433f89ba281209ac3671be60dec6fd4085807a374409a8dfd010a0afe161928c810b3814042803d1ba235442d685a328a6380425c8499067e1d8cbdf8e09057e363219fce011ade01ec6fc86050bf2381c28582fd1aa90afe6a8803d1ba204d46fe94531c02126403d8df9054a15a42b98da9185e22bc1558c84810b01ec6fc8d51054a00f46e881351bfa0124042825f18f609942bd9453055636343438e091c0237cc6d486b726621b4209ac03d1ba202446c681351ade01242bd836d1c1104d609a8d51007a37441cc80911b1a06bc2d185b103be01ec6fc85690b5a046c15f94fb252612ec2aa8a56857f01ec6fc8d51023604d4702803d1ba202446c681af0542380450284dd1c0e0db43b18e08826b00f46e880911b1a04d4157803d251a374209ac399026a0d7c6fd41358ada15bc2d785b12aba0d6a048c5690ade023a03dc03d1ba204d494d80911aa200f46e881350b223634016827f05520aec15f8df31bfa381402b86b70306380424c807b067e206a0c1c03d28a6374209ac03d1ba2382409a818305760afc0edcc4b1bf9060e01e84c31ba104d601e8dd1026a37f40c18e050d4662ca0c1cd8d007a374409a8dfd057649dc7008573012235442d685b10b461b3424c84b90306076c22284d904be35ba26cc56918d218142fc80c909b233c428281510695136606b8ba2830716b42d180910d9a12e46a88e01093218142b485f914a636840a281511ade380c28284d919e104d60488d8d007a37442d885a30732077c09a82bf189504d60488d51035e00f46e8856924ee38042b98b44812300f49f98dd0808b1a3c14386b70da100f678f83e5007a38340c187af019e01146b780910bf2168c0a481450ca9024678f8bbf03063a241a540858ad2371201ec03d1d122efa01ece0d1ea200f460e80451ade3b1c5df404585fe1f0c703403d807a09fc7068f1f0306182430386050ad615bc2d786df2f96200c1a583091be60a146a88085026a05040489476807b3d4470687c31c0e2efc01e8dfd0c0a15a42fc8e05050e0a7c6f98d51105e36344fd803f008a35bc700850b05fe15cc26e8c7293f700f46fe806113f6060a417c5690ade072c41749fb93f636827a8cf1f100a3832503c499140d3c7e0c1803d1bfa11146d04bbf9c1200f46fe818308722efc1f24ef988220f5a777c14504853216c8a8df2830715a40c18c851c11060e6fc818305f235bc763c36f18f636320c1cdf903063074744c03d1bfa15a41b78d8d076206120c1c03d1bfa0a0414b8df31aa20dec6fd83671b42060c6c64dc5891a126424d8e012a22380a67bc055022e01e2642cbbf0ebd312e3bf8e04977f1f04706403d86d20dac6c68e091896381414e8c7b1ade15bc9678bbf1c0200f46a84c7b808e61f201ec7631c0e312c702849905fe00f23b1c7c70ec5312e2b688751c192efe2b4856f008206220c1c5690ade01040e2818296db168cbc845478232151a02dc11500b5151e26b854696330bc427d8ef4958361d4b7782ef22bd2a4ec3a918c9487290c17c82fd05de432a521ca3d1e560bb47a34a3d85e20bec78f4a3585f20bf46f34a29a52a5f049784a2786d6632a3b1c6a50ec528962a28cf494370f0c7554a15942a3dfc8f884db23e9285650a91fb09b23e2a50ac4d709ba3e0a509c8e526324b0a466cf6b119a3dba484c4590481233626b8f68901f33242a08aac8ec31a7c3b0444f901e242201ec4dd00790b8637496b525420b8202dc05b089d151e4fe8497250623342a3444f815e113a508c773250d283eb9a8f528d731ae450790d305de430a507c2f905e644f2505d9213179117e24c845e940f00c4c2a4a05806259fa06dc54328fd00f601e80da9407067cc7b49ff8baa583a4fec693314527ee0a59852934f15bc4d34811ae9e) (q (ReplayFast.packedGroup 6 0x183c12d87a92592101c3d2843b2f311e9e30792c9080e1c960d3822482eb4b243fc8c7325921fe40ba84070c06084c0d9856b03d6189c01d84490f4e05bc0c28725255a080c427893724725c24c2384690abd1e9e3d392c90ff2180c10981b30f4a1e743a685fd14a61d7c5a2817320551e9e10986350ad511263d287a72566579a0bac603199e4b242038213036615ac12987a50f3a183c3c685fd0eee149491284490b5606341cc92a72b2205d44d992db12f105d6b12817512e9225e44b83c098df47442219086980f0ee4b194c0383d6189cc17945e965b559c60848418baa57ca31ac1eb2b85180e0d982130ad64b243018b2d0bfa13643c686350b8217644208d32971b43f41af90f0965b101c3c6938f0bfa13640f587a50f3a2cb44f095c31a652d06be79420965b1e943d497bd038e1c6a571c27707292a860bd8173165927ee007949e93235dc4bdd485b833e215e99f839690ab0c8c1cb47dd8f3a20122edd43b0d0915ae2b587a90bb6326a251c0710945176e0d987a90fba176c65c47dd8f52084c0d985fd262213645f292db1649084e3d482131721146620185191db518d63d287a90806067c1d7871b2f7a0772109c1b3042656ac5de42138c6a1fe42fe96350fba06cc3d48adb26222b5476d84030eee1d343d2879d0c82215411c8a4510ae1d7ca99875d0d561a942ea8a53255a14c4109892b26f2188c570964d1805084e109873115c5215ea39843b07465e641388ad690ab18d43fc81b30e9a1e74bfb95a88fbb180c31a87dd26222ef23f4c3ad2aa11f763ee860317791f861d6979a8fbb1e743ee875f0c6a06cc1d2874d0ff251ca3eec7dd16c51f7e21d91d08fbb0e942e985fd0f3a1e94529816f0f524e1441c926b0fba5b245c847dd87ce17f43ce87a514a605bc1d286350ba64e1441c819103661d343fc92ad0a621c943d493810ece1fc43ee8a5f04261cc45c647dd8c6a0f9c2fe879d0f4a294c0b781b30e9a0e942e993851076223c1ba83b90bfa1e743d28a5302de5fdc3fc819127021d9c3f887a908765e6418c91628c6b15ac5ce458982ee2e62224c1a704b6100c3bb85890722112476d46038366176e3a6983e88fb0eb4c2d43c9874a05dc3a8900e83671e745e0860f079206cc80e92c883670f243ce847d0ad606cc2ed8ceb03ce1e943ce87a90bfa3b6c3ee87e10ff2067c1d783912f7a2784ae18d348bb71e742fe8bf5182613663fc963488fb15ac3ce847d17ea101c3ce847d0ad62fd426c83c88a0b1a8434f92f089b31e742e587a917ce07ac3d285fd0eee067c1d783912f7a2784657447d87921e943ce87a90bfa11f42038777033e0ebc1c897bd13c21e742e5966711d2219c0f393a31a7111f63ce856b07921e942fe957319c2613c4f043c989b20f2423e83a50f3a1ea430d817304d218d4474819110ce4e345f344d98f3a4b2469f81b30bb50f2623e81b30ad61e943ce87a90bfa0f243018c9d19ce07ac26c841b0ba64dfc6708a532f7a1412301c1b30c1e102676d844304b50f260b987a50f3a1ea430785fd0c3657244339241271a327420483a5272e32d413488eb2632214c0d8818d0eee096c1e48edb08922a841c880712f7a31bc65245db8ff23b6a23ec79d169d06ce3ce81b308fa2d3a2ccc731168116260d392d1072d147621d91b28a270da4872447d8fd24b2423e87df0a2614661d78a03061a1132289c79d1a7e08cc3f4860f2ca21c743ce87a90a26146428e817b181a164cae2451d8f3a14742c488bb181916263ce87a90a3a172c2c49641197d162645d98c28a3b212446993971a7114665508ac70b861622289c7e70fd21e943ce87a90bfa27ec4f0447d8f3a1ea41ef87df0bfa58d43ce8b4f03671e743d48cbf0f3a14642b5847d19ce06cc0f581730fce1f7c38e860b0ba60e949bf8d350a3a2b2c2cc8c13270a20e441d95591186219c696938d03fe178c4f980c90a26264423d8d068b331e74565860f2b81147623e879d0a32215423e879d0a3207ac2e9937f1a6a0e940d9817303561fa438e860f0f1a166442b8d1b182614742d585d7044a341c077807131ba4f1c0d8451d8fce1fa438e87a50f3a182c30385fd0c824a9c2ed8dcb08da142c06495eb03fe06044228163242e230c2df80ef292d11f60d587e70fbe15ac3d2879d0bfa190423e85d5255a294c2ed86691b96216c28e964d08da300a28ec1730fce1e746788625271a212498c851d0ba60e9466d93852622301a28ec51d0c0606344294cf18e62344242dc5fd08fa17540d5879d0f4a294c2ed8dcb0cd21f7cb0b81b30fce1c742b5878d0c82143c678833d0b32300c66a93110472216a601c5d50c16181c2fe92270a1657ac0c0801902c6550a42dcc0310ae2af22ccc1eb0c4a1664422938c90af06440f5885710b621142f1938c99e319a430385fd2be64bc400c816308d2550a2edc5fd0f3a58144a887e70f4a1d7498795f30d86058c301447d8f3a1ea423e85db04720f7a2edc1ab030a05cc3ce875f2f9e3f1a23ec5fd0f521e743ef81b30bb60f7c988847d0b12171c563447d83d605cc3ef879d08fa3404913854f19e234a46068f951a2934060f58d0119e3171c9bf447d83d6174423e8cafa6fe303223ec1eb02e6064423e8f931076219c9d195c48bb706ac0c281730cb20f7c21d83a5201506ce28c87df0f3a) (ReplayFast.packedGroup 6 0x5cf41409897052e1a7c899825312f61cf493f8e9d1da20e2436094a70032007400892730d0a5a1c37984cb2d8d144e04290f70f8e1eec3e4843f0862110c1ec8d770a261f7a6bbc08521ee1f1c3dd87c9087e10ec22183d91fa644347c18d772b9a3f6a7c1c6b924e63a748544e1385fa384a74ec4451f0535de221843b087e43dc3e380851fa60fbc6bb8e9d216605cc0688a49045229b2886c443087610fc87b87c7010a3f4c1f786432da235dc74e8a6d01a22d527e9d72d1e8358e41b4907f1e9d3a7621f87c708865c2a6bbc233045a0e8c89245138a263d046bb84452259021687b87c70f761f243cd843f08620f64064910d010a144c7e9927f003a00440718233047208b409f913d1d3a44940f883bd1136213442c94e115ae580c5834e9d84ae43541508e9ca27b0e8c60e408587b243dc3e487bb0f8e443421f843b0886107c8a2913d183a3ddc14a82a1010a37c49e08ea2a27b45141ec90f70f921eec3e3910d087e10ec221913d06ba0da48bd8f6b0172038c008927f201145ee16d82ed1f3145161f783d921ee1f243dd87c7221a08cc116912507422bc412b913d87b243dc3e487bb0f8e443421f843b088637bc7bb8fdb222a37c41af82f12c4e433c896c97b2f6d44961d28aeea21b10fc21d844321fa441c60e98971c7a464471f829724fe482c7688011027e038a883d07f232143de21d84432195225e0f5836b06da3f347eb81ff05e2225c42250b7a16e43dc4a590d2a1ff0bf487c50f786de3fc417c972ca1e70dbc7f882ed1fc9436e1b48ffb05f20bec1768f01204e19747f550cbaeaa426684c90b786d60db47ed5099a0220dbc87e50878f3661a45ab507d8cd619b4a1f82eaa04747bc3ef8361236d378e843918692d310fc21d843108860f6481187c712d2378c9dd8b79253642a27afd3bb25353b6e1af8f5e9bc70f644b48b79086210ec21f84432c8a41f41d0833515b608cc52f49858a26261486a8de321fe0bf484c8edb24e602e485d8610930b0d748bd82fb236925a6218843b20461f1c80a843f08864eec94d8985216e25a480050bbac8e08b4c40496992d242ca85bd29b216d3f461d08fd0a16f0fbc85490b387460e945aa822915ad42a6b22907fa3c60bec87e4985a046110c218843b087e40549dd929b071a48944c28c1d2c8a41fc3ef851d21fa0fbc6038297312e2d5c13c83171da20104926509985e2575a84ac6ad2aa940068c391cf05f643ca289cfd30a2640027e9c35d06be3f4a843d19506c245ea4b4c79b03e20fbca4e8f7b127a0b6c4b4507f87464eec60e507da7762da281bd64522c60bb417882ef21fa478caf18f74a04710ec2219023236610ec218844328e60d9c1b29011204243f2811c43108760e3422190232382472c1b5836d201242648785023887610c4221835d06c20d7c815911720434eec26142af855e4a3280ec2ed05e2592417783b92c9540661388da2a02b4d245e1500ba776256a7e7ca27235e0d948f04fafa4e611144bd873d1f5d3ece12a915f06d20d747b5882923613ebe30885b50fc13e667c983691fc23e5617a8ff89f275bcc89e4f8392f618427b5cfe91fc20bec7e54ed59fe240341788fe49c8718d47b58229087e10ec218844307b23e0c3a88e4316c639163cd83ef202a61a41af87de9c8707140b78233171610c422188fb1e4e2e0c53283ef1c8a390c8f78ed50f921eec3e385910236591c76d4f83a32e46441f78f771e4e05bc5964f6b8c6a2ba42b881850876110c7b54f779ffa59141b4836d21c249c48d54f6b82ee3d461d290109e4f2e2c1148b6094df1d442e28f27276e59049208a6f15393c9e06898429e3f0e940b985d320fd3c4e0748ec680bf017c92a4edb9eee0bec7934ec7866258e417d82f91f153a2e4fd96632b613a267448443088241d2744d0af087e46a23bac3fd0db205843ba95209c1b0f44977472f8e5e1dd4c064c658806280a148c29118ca4122148c291211a0a0c81d4291850e0a4481a42ddab264a84b53400380060b72704d03921160d7483e4e0797a22c3496d8c549c0b08cc04681d89c0706749de47018e020a6c15090da8e03462c14b90f68d231a443804e018c5e54c22a6c4c50a9937f61d9963103b137ee30d986530ce60240f280ef28d137e60ef81d9033609026f9c23930dd374631398209b8b1ea41eb4da1948643748a282f31ead3636b0492789adf1ae4b0e8a92925b187c3c783a90ed624b2460c0d3109a2304a5895b49aab3d9487882f322ad354630d940d241d34b61ae8361222d34a61e28d15a4365eda688d91130e100d617f80349a0305940c441e18b7a16a40a8814f03c133c685182f705fe430a673d20b062132d62d79840994b329465a918306ba437a65ac36b06c24342657cf4d06c23d62652d18f21a60d948bc4c738c625f6a56fc1f107d22b7a596c75111f529d60d384172a1125d631394788fcf5c249fc870a8d2710f421d9078806f1a4c01b845c8f4f41c4745811b1e251e9633496ae85c30a4c3d240b181620a1417982e08a1318cc28447a580560cea301c0011e2e418c179903c8ad718bc9b044e38076578439944078c365f9c0ff42138be217cc53a84e28367180c0ba84070ad6084c0d9878d0e9a21fc5a592db16591026af98184880f101c30784092591182e30585fd2cd5101e3d383250fce))) (q (ReplayFast.packedGroup 6 0x5ac54ac4c729712a261d28e3d0711240e1c483d9045208c44818c3b1645240e221843b045a0e241ec8903151205bc71e90cb06d20d7c79790f11523413c93f4a898c36561c0ff4903845208b41c483d901a230ec5264389887e10ec22183d90f5e033c62e861b071208a41168b0f151205cc13485cd11d20e94433919115224c6a1c4c7af019e0f6462e861b17a60e2445d890302e62c3a481c3d904021ebc0678c5d17a6186c1c488bb02de10ec221909903ce08143188085046617645448a990702161c62b8457120615143f488eb0d9a51321c4c7af019e561c62e420187b2107c3d78201019e55f462e8c5b2ae608a45e9420187b230cc100817b16422e2c114823319622f841c48ac684030f6454a8185171608a41198a6f19622f8456385cb01a20802619c43f0876110c0d58173186509be21f843b07b21f2c3e387bd1d56111485d82f905da09bc32e8d6125612a56221843b087e2f7a137cfe506d63faa042c3d9010a09bc5b48c1d152a2c0461dc3a51c7930ce0c28bdf9ffa432c7ed87c717a30bec8144a95971608a41198c1f178e29f41c4c61b03ce03441c44861a24a3772289c43f08860f648598ec71bde37c4854426f810a10ec22183d904de095c62f426f874643f20dec43f0876434c6eb823307b2413c0de961b21123f3493f836d21bd06f61ec823301d20cbc114843f087617641e087bb0f3e3294bde9304810b02149a48c53037a09bc042901503d6144c1198a95066a2184ae18ac690c3095c1198229087618c42ec930507461eec3e38ddf21f20f044304a95810a55d236ed5a10db9144e0de8085202a4d2421d84430f5e144c0678c9116364264c684513a02a4d2421d825716a205cc7e841bd84de021480a9349087610c422183d9037a00742b7816702ca2f441d18c33030a18c42898239045a2f7c12b901d1bbe49ec8614513888610ec9a4808504de06f45e88c330032413cb2a85131a9e35d454a4c33846607148278e610a252f460de8085202a4d24619817d20ca2f42619c1eb2b8631225e8cc1d037a15bc1378085202a4d2421d863102fa2c345e8904f187630ca5e8c239045a313c8008bd0837b09bc042901526923e0c0de8233047208b40c0804717be353c5868c4f27362f42800c1912c49353e0c2843b087e144c6a783a30c6215a421d825705fa41fc87c41bd9f0609bc0429015269210ec22181bd187639865688d7582363a8c14a8ed098772a1c0688c1c98673c946ba907f05f63dba0dec085269210ec13781bd1f06314c289c5131e4a0a5c7334513852a0a8473041bd810a10fc9a4843b07b203a463d8047065e038c0c48181003e00842ec81c5037a314c6a798bb0f764bc4236940f06465684083426f810a405421f93490876110c1ec826f065e30ec2899001150e0344789904f21ee05bc02381ff2a4a06044338b8b045223a46278bd1120630cc917969b094143de844835b24fe1d043e68a81189205ec7e690bb9fe20dac7fd5089a11242ec7f8836322f142ee1b4835d1fdd422686996751f99413e00e801101c5400621f843b07b2110c289843f0876095c1d190d28a273074870964523223ddc4148512987708cc11c822d18762f7e8008bde987742248278b0d189e0644832962484df09bc1198c3b045a2f7c844caff17a20e848444c3b84de08e41198c3b2002035c8278f1f1619413e12b906521a540066488b1b183a34760c8967c98772cf461d8d1d0322590a137c0e91e26413c1374f139e423d3c1ae836b06d23d347ac88291ded37863e58c7b108526168a482f31eb5253e8d487a185fe3d6a1e0d0070baa176411e4389ab0e0812042c79b087e0f64042816f07121e843e3882912d2253c4c2835d23620b6c1e04985887e10ec2219106878307ac1e0889b109a07fc17c82ff2301253e1ec80850f4220a43e387bb0f920e2421f843b0862110c4a796391bde37c4878920b180e42ecbdb494fa00237844c247a1887e110c4a790e1010a0e2422187a10c661f2c318818504663c4a7e7c00f2c451e864a78085071238f421f844307b243dc3e6879f0f425ef47e7836121d646c417e82df1e453f3eb1f82df2c79253e04283891c7a10fc221836b1cba3f3c4a782fb05f245148968c7b1afd451631987cb2c7e3e2489ec0b90621253e7e7843f08760f646528e1b2f7a059c33d912d0f9618c4b1f894f031144b6221912d0f993f3e21f843b07b21e7c7e797bd05f63292896c43f07b21ef495888432b4d43de1c48e3d08860f648928df121ed44966f58445221b0d846ec50f78f7a0e24042843f08860f64958884321673cbc87082ef219d210e3de83d9108541fe3de907e9f9f0f643cf87bd2f7a3f3a6ffc43b2166110c1ec87cd20fe35d432e8dfea16731ec6b9507f887e10ec1ec92b10d72210e4218ce721764bba71ec43f0876110c1ec8e3d21fa464471f82ed20fe458c854c7cb0f7a4ac21c4c085087e10ec2218c1d071242a4a3990fd23220d9414b91b31da2059c7c150a99a5a144c87090f10542059c7518f83838a35de02081808a270dac14a91aa87133074042843f087610c422183d90f921eec414964507121f7c14a9100871320a460e913d1c7a43f471f851d052e301c7689273038a0104b318610810b10fc21d843108860f6487b87c90f7602142898c1d227a38f487e91911c7e) (q (ReplayFast.packedGroup 6 0x16a497848cf87b200d41f786e70fc208e41f7803528a610ec21883d9119e2be456a861b09c6584c72183a311d22bdc57788670c624eec96f92711945233e1d284e3887610fc3ef824d0862110c9dd8271112e0c9c194812d0266040442192ab0d521bac35d84e2912f41f4948484395822a4a3f0c3d9006a10ec373843f047a291c08683a50fbf587412f895b091d1b9ea298b8b045208cc52d8a6f0dce2b1a3edcff11fde3bdc1b090951ff51e7e2c897bf0a3b378c178851c8df33fcc77e82f12bc6404a373c6310a47176428fce8125e114768da91cf06c247aa289c2ef05ee378c3e39192891f2b046b7410d87b200d4218843b277649c413889a7049a10fc221863d0c5a08e4118810d32262c141ad87cd0b5619b433a867b2562194c19483270a3e138a086d3bb04e2006400e81a310220e5419483270b52043428f8652810f49c47af400984e20b3c043813f007e00221eec2ed05e244521ddc2ed05f23d2a1abc98521c109be6d0816b82d60bfcc5f416b9e420bd479d4087859e0c9c09f8742810b5bd41ab4035810a09fc21f843b08860f6401a816b010e0eec137916321fa51cc3e3927f23c64bec7ba96bb027e413a137c48f06d205ac042843f087609bc1ec816b088a00d4042843f269210ec21884432196365c1ee448f87760f640b58445006a021421f93490862110c6f8911707bb1f243dd873d1d3a09c43f0832706521de429186f30e650eee0b58085087e10ec221909904df059c100cf832d75021e01a843f0876021c100826f07761ae470a90d31bc243ca1ddc26f040210fc221836b21c109be10080870f7a1f1c3e583d902d6111421f843b231e437c70e912d21b5080604387c7006a10fc21d83d904020bb413791611c16436c6f088ce84df080417c82ed010e1ef43e387cb06de0dac6ff826e8403021c3e3843b0886080486584431be23782100c035087e110c85941bd9e5a0bbc866408787b205ac2228253006a021421f843b0886021c52181bd06ae0804171836d2c7e1f243dd873d24fe25ec00e8011004a413c075813f059e0b6413b869f0d0a131c3088de905e2374a100c82904010d5e86182f121f10b8e7b582f11fad0806bde81670e82586c31887cc837b0bb4b7a82fb06d63ecc8b9408782d600d421f843b07b2021cb7a8f9906d620a4b1f408782d60d3401a8087040210fc21d843107b2435486990dd217e0bdc1dd8f13037a0d5c17187bb0f3e58fcbde889686af05ac1a68035010e080421f86330f924c3444b963e85c710fc6eb90dd07b205ac222808708861f34414927f12f63f34827826702e604fc096814721ae3a5c7cf83dd21b105ae1718035040210fc21d843108860e240b591b11c6238cc6aa87cb10850b8e01a8201010a09fc21f843b0862110c20f87af2c8a05ac878851d22ae0dac8e587c706ae1b9c34a82e282d7301c8808c0706ba1f7a056c0ad02d635aa1e0c2fb2ce65e5463e4389b12e2e347ed4357a3c60d748e3420f85f63d841ae8f6e82d705ac17d8e2b06ba38da0b5ce1506ba3842056d6d1015a37a417e8dd6815b0d7417f8e2a806b05ac0438201010a09fc21f843b0862110c1ec93bb0fd209c422282cf041e0e2428983c10c5a18cc3e58631030a123c33d835705be0bac44390b7015a02fc11e963d029a436c8eb91e11ee600d47d6448f830a09c416793bb06b6007400882eb01d6123c37b90b72c825164b1e813321b62b1c0688f728a271e7ca1f8db887831f3495886f12d4204221c4c3d90f921eec7d7420f810a10ec218844307b2107cabe8631041e1be43788faf0f99083e83e825105d632044fd90ca82d70f649398085087610c422193bb04e2067c22297c5072a00740b3816b0b6a36e4b7f90ca810f0804042843f087610c422183d9202a25a41a68389045208cc0cf83c1041e3c9c04397c5003a059c82797b51511021e52d819f04e20b3c58283270652027c0e28087003a04345ad851f0a8a59b2107c201202a25a41a6879b010a10fc21881f107de0ef444d889910b224f4108820f01de167ca2d87da87832d5c1f7908687132ba41d28e3d170908061ec8201071208cc1e08ada87130f641008b79071230ec56d43c187b2080461d8b7887130f641008b7912d210fc2218e3d07120da41b690e10a262a4488b438984020f645bc8085087e10ec2218bdf038a5aea100c3d90712240c1e08201142208ccac488bb03fe03445384a1187b2240c1e082010c360e24b098e3d11d20e9443388bb15e508061e0861b12060e2421f843b08860f640b78173040208cc57981e72c2638f48658f7711d21f1c763886725ed0806100816f0782191448183890c6210fc21d844307b208f42ec93050f761f1c5088a899c7a3b1c7bb4a1182de4c1482790072bd649fc07190892ce602e417882fb1ba50f061c482010c6210fc21d844307b228440b7817307822c8c11985d9153a082498285870f761f1c7e9904f01d2401c93f838109ea18fc6508fd50a7632aa1e0c17302de240c1c482010c6210fc21d844307b218f45c582390e1629343dd87c701a20f047a04a1192060e241008631010a10fc21d843107b22a24508863d171608e42ea8a4d01a24eecafa87bb0f8e20a41e0972c942318c42b489dd13be2c8c2ec819f27761fa41388505059e0e54582809f038a62942da87791422) (ReplayFast.packedGroup 6 0x21445e683a304ae1f7c44d4859874a16ee000908e8ac7541c9254477806a10cc220843d0f860f64ae9926f110e448cb9081f5062e123cab58d1080371fec00d8bbc88cf3e4c869401b888210f43dc87c308661fec3e087c5006a0f642b18859120649cc4ae82eb08ee0374c7e895d05d61bdc00d92732ba6119c18b888688cf0e944b195d30356088c2d585bb2be6621c0c284671d560f245d4856128a62b1c06a88cc92c7011c0248eaa92070e94b7a884324de448c0fa956b113702148694563888210f43fb84330ff61f0401a83d91136574c2b183a312062b5c48fc271110d240e4288b728ac72ba40cd985f249256ec085803b2bd201742ec85df0ac6299c5d28bb90a8a1d448eb489b888210f43e184330f820f6442cc8591721225e2ec808690b30ef45b14851833e4eec138851d960a0e540b3950e877b1e6c0f883ef077a226c44c8859127a5bea1dec3bf077a0d3428e47e1a4f2130c70246f99c821842247c0010942123c83a46e7807e03aa250c00120c5123e176903c890312044b1903d05f23c5a240d03110a23c2a04bc097062e5c82137c4390443088418597208413290c13741cd821600ea086c7fb2b6d021e31894531d02418201ac03528a610ec21883d9039a16444c280872f524182043c3d9006a07344c28969088616442188087204604343d780cf083e55f411482330412316c1f78bd6839b0434043803528a610ec21883d909022de40e68e431701120608687af010e033c01a9453087610c422183d9083e0734abe823309020826721817b0ea2610c47d82088903107cabe822918b639145eb41cd8c62144c2c392712f5104363d78087019e00d4a29934907b240546308c9103d6186cae188f9191a23a43188867271a4b7c90e8b1a810f021c80a803528a610fc21d83d9039a49c44c28513091e08cc240817b158e034408686f9120512061ec8035039a123c119848104522e2ca299271130a144c80a934914de32dc69b8c0f158e07ac2e584a1123e14c468b810d0a0d123e9a49015006a514c1ec81cd24e2261428986e7112e10ec21f848f0086567c5238ed4891f4d2480a803528a60f640e69271130a144c37388970876123c5238fe4891f4d2480a803528a60f640e69271130a144c3738897086210ec21f848f04e24aac19486a30d76555429186eb0fc1291e1d28b490b8a182a3f0c43f269210c4138810d064e0ca408087328c172d24abf8b288a2718c42c641cda02a00d421f9349087610c41c681cd0c16406419f97a90a261f243e390951d021b9c2914513a02a00d4a29843f269210ec2c586e70a260bbc7f78ffb06c23fc2373c17b02e62d22247d61d04be4194247433f833e0cfc0ef460b886210ec8108034867f16a41c841cd87b210c421d80352016110c19f95e3212a555427181cd0466051c0c2930d0c164eba19fc3d9086210ec01a900b071a0abc21f86e7055a0cfc0b785912f7e2a24421879f06c2454c391c2fd22750cfe21d843f006a1b9c13f94530e46138c3e388430fc205cc1af915122a63cf48a7833f1d5d138e2718fe522c20d9c8a544e389c63fac1af91548dcf4a6c261961d091e1e7c271c36d06c23f8a043c035087610c41ec808709c6043c08686e68e4710ec4b480d11e7e3bd41af8f3c8dcf1b9c271810f07b210c421d8035087e240c4b480d10e46402c5234a89a042251a523cf3d108628461b0879e9207225c4c2848110861e7c1b687e19fd21f6e7f082fd1de91e7e8a38f4905fa45ca373c4e3006a10fc21d83d905b61b9c3cf80c901a20bbc17b896924e21f6c421836d234d1f6e271810f02191e7e37384e3088610ec01a86f90f8e578c7c7836d1ee91be616d810f006a10fc21d83d90df249c4240884306da3d641788f888df310c421d8035087e1be4391d3bb04bd1be616d884306be3d841788f4c8dcf0b6c271810f006a10fc21d83d90dce25a406885130b225efc0e68843195e0bc47b083611f110736bdf9453039a55ac07480bb065e140a289c035087e10ec3ed82f10df240348028eff06c2425428946f98f8e578c4a346e7821e0f642218035087e26142408f0305de3ff2291c52305de0bdc7fc45239dee0bc477f410d806a10ec21883d92c3a567c08682710022221c582819f04791206aaa904f0901144e7fd8f0105e2578c81344e3806a10fc21d843107b2148c27185130dce49c444b916506da4562373c5132776587412f895b091e0d7c8a645138a264eec261895b1fcd144e44b89851fcd138e01a843f087610c41ec84e312061be44c2879e89c700d421f843b08620f6428992710fc205bca29843f087610c4373836d239a138c7b385730e462b1a289c2db006a10fc21d84312776144cb0e825f1db6123a4c2c4fb0cda5ef2481c2ef05ee3fccbdf91928fc30bbc8c3836d23291b9e8ca8f7905e2578c8f545238dce0f64218843b006a514c4818523046608e427183a507462b6c5798b231602079c30d93bb2b86584c9388b2111d218c443394388a470f6401a945314be1f840f395c3158e18c499685230479240e2218431087610fc114822d149a297c0b983a50fbe4044467d3bb009a4b8a373c3d9086210ec01a843f07de1b9c467822d0462240c3ef93bb04e2225c4438011209e567c4214903834e514c1d283a3148a292453793bb04e22b1c93883950c62)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4b2a39dc04d287918e65dc8639196516861f385a1040518e631c86452752191431c823f168a0614406873b0f9e103c3b7473b8c8a200c39d480d95162fba3b7c26911d64c6447488670b9a186c0b9839d1f7e07fc0da931b270a080c1fa802b031e064c4d889af03d2203239dc1731f9118e66598639168a1cec75481850ede205c22193da902f4ee469e476f9d521f3c21d86450ffa05cc7a8473b968a18e4367c2690c361b3c0b988eb2632487a367cc0d3186325a31cc3d9196517d606f93f08b430794991459581a207fa2c7d33b0b7a52fa0f7c7a903dd10d63a6958283df07dc3218415297e32d491441ed845617744e5893b008259da016c19107da1e3cb7c87490ea60e7445088a3114a39c442f926b0fae355c98c85950ede07b40f7952d2a5e4cd49c286e500aa00b4a32421daff253bc91a41378c5a63d203ac62904725fdc6f997113096315c2d08817026e343469080750e76314c1d186cf2f56476a03ac5a104725fdc09b874d0cc61544698984b1a1a14c41d78b5100ea0eb462940758b9e1b3cc2b80753052248209bc5a10472198c2a885d5043a04dcb728b3f294a2ed209bc5a10472612c2ea821d026e11ecb948b35294a2e9209bc239309617546f986632e22168410e843509821dac3c788170a62537c38e834907fe4aac09b9458886b33d42e7858f074a5b9459c421d8b4208e4c2597111be610d44f386630aa2585c2ea8819043a33d42e7858f94f62eb210ec23930961754b0b86631be615444f39711086a168440c821d19f2173c53d8bb4843b1684311823930961754b0b86631be615444f39711086a20642608839174a1d343c7863914f65294384858f166a24d42fa821d03ce2fea41cc8390b42188c3b5874d0f1e173c3678422907308e4c2585d52c2e198c6f9855113ce5c4421a85a1103230c42e78a7b16e520663b5874d0f1e14c41cc83a5074630e461f8b091862130410e819f139648ec23d8bcd16e6053c09b94df2b061c7461083ff30ed1cee11c984b2e2237cc31488170cc615442ea85690c7a5ca439d87e8902f18a42ea95350a0a1f9a3c0c3d10df6184239dd2952c122644b7497090cf61cec74545ebac1228a4bc189c48b4308e4314984b0baa5c446f997f70cc614c42a88781197e10d462b89e71a8a342c68f8d2f146e28ec31c876b0b9e11ec2608819182e2f0440b8b4f0b421c741a383f90bd61454077832d05ce033c41c86df18a2363436795409073488c1d98b21033205fc03e45eb84725c4431486630aa234bcbfb8d450a62612c6858df31a3e315c51b8a3b0c721dac2e7847b0f0232fc40c8c171782205c5a781e7118a231c43388e5137e3144590816f2c32033a2d0c4c108f6173c3b586392a1a537c46385eb11ca16844df818d2446314240cc23931b5205e0b983a50322079c9c2883910762064bd388c311b6219c4928747289236fcb0c88170f111e0611c97f72e221e044b48bc08f0318a41db823924ae1754b8897f70cc632fc4f38780886b19c4bec87e6843b25fc21a821c8f032d3c6a28d0b1472173c1d796e5043a314460b86cf0f0125a62e983a502e635148918969182d315e2ea97a31b961f9a550c62b26c11626550858915b930ee17b8ece98673fc48c7836722f1301e2e6931a97c333c48af90a305e643e25efc01d2c352f5e833904105da41da5d4cba916920bec5134ba986ba0d84b1e4abf957e46cc878836b23952e361b79182970336246ec83671bd52d366ed8d8b06ce37b25a4cf2321a20bf48754b2184660ecca804ac1a1620dbc7e44abf9a5a43f41b291e695335884b0f41bd8d7232941ae8361037923367328f331ea63d544668f0895273e241b38f609523003400b80ea951317ec2ff80c694df12641704a47948e43f487082a11d45291e5238ed1052a3b12523c29b2a89149e22984550a4e00ea373c0b90dcd00be0178c7f18e214fc6334985a61a2a024b4c3ef0141240e00f96da919b399479982931ea9007600e801101d50b8e1718fcc913715a4c774887983a41e482a806d051a4a34855406d80da41e2435c25f24f2010c0a94861a2920bec8ba47f7a19e0f74870446782f64edc91e9618810b0214233405d875e113200dc01b0fee01745e1460b891e02e4240405d8c16017400d8441087a1f0c3fb87c5006a0f6443095890c36079c45d820530da05bc06480d132221204939945312b6142ca808abe90c3182c02e801b088210f43e187f708661fec01a83d903ce570c69b85d926ea067c04389cb02fa05fc582848f0902018442cc0b92db9182e02e801b088210f43e187f70ff61f0401a83d91786182c42c8b4c8c17186c0f388590b9623e430588e910ce22ec102816f0192144ca29848080bb006c21e87f708661fec01a83d918322f0c02e8d408fbf05ec3108477a47e4eda02eca41147e33046428b510336594423b822315a201749d085450bbe343223bc19b29ad0ef68bc90e305f646ba00dc7c30ff61f0401a83d9003611dc219843d08820ef43ef4859874a3c7cc71906c8fbf32e4abd85cb2cce32cc4748867117605bc0b99375164911de23b801b088210f43dc87c308661fec3e087c5006a0f645f28c1103d6186c3ef885910d62bea42cd273136a26dc428819f179a256c1d1825721a622546ef8861066a302c3088a79018648ea3efc85915f6) (q (ReplayFast.packedGroup 6 0xc72238c5e90d221f6460593130456177499c84708fb31a4406d8cdf0bd221dc69d990f158e0fb40f387d91a2618940698427066e32223ecc3ed0ed6484c4508ecd2e9a03bc07887d91a4d21de66f990f158e21dc65981e727f61334c078c450e625f3c1cf83391a4e231445088a524d62394a5a954690ef0fa49fd97591a711a4606d8cdf0bd234cc348861b11f2134c47388e911e2230c45e883710ee302c4898d3b1da632cc40398eb158e03bc085854301a604946938561246a01acb8997f908ae33fc23c96f0922717a406d8d330d2221dc605819b19be23e447888ab11d2219c9fb8ac70a8637ec64448779a6623e4474886703ce61b4644481b881602641a293e9076209c42d493bb059e1cecc054809afda1f7478c4753882a044a2f4c80903da2d142f48753103634ecc538cb307521ebcb498ac702e6609c067481b901217a49fa8752901307b45a285e90ea6202460546f58dea5632404c3a9101232cc0c883a928c2539469d4817821657bc915475383da34cc5a280db0ea632cc3bd93a918151dee1d495ce8ea71d4c699471b821635e22f4c1ed13d634e226cc325076a0e52238c0db07bd07b666f80db9772036c1ec81ed0bd2036c1fd84d91a2618942388ac701a65d944748867274a302a238c5e904661dec06d84d90bd208cc1fb875f0d360ebc9ae8471244a067c3d494ab0eee21dc36287310e524fa401d86850fc21b7c82c86b083db17a40f68b8b1a6507b60f6871b0ef71dec3fe84d91a2617a406d913f2cee17744e5804103120d4c0fc987d033e18f41d783f7071a0c8c40b8ac70e2e244c63a4817875e0fdcb3b875f0d3648949ae86bd08e21b7c38b84c30d62493c58886848ef7036c2f483f7075e1364689844d068e26ba38dc1ed0bd213646898237046634d43fe8ac701a624820f6c0db26fa34ca06dc0db0bd22e2c699877b1965036e2f4871b01b6288c50f81ec81b7036c699477b8ef6205a06dccb31a7217a438d819b09b2344c2e580db10351dee38d985f0bd11c6e38d85e90ef62e2c6598c0b280634ca3bdc71b181632cc69c876b2f9e560a38dc991126634e46598b411a651abe1d7871a8bd32ee43bd86af092217a23bdc6af07b2249a357c9770ef617a43fd823109b2344c35789afa68a2b1a3bdc97719662d143bd8991a69234ea4bbcd3912ee32cc2f484d91a26643456380d32f9e300a4bbcb4512ee1dec65949778bd224ce0ba8d3a9243344c38b80e9315e3e2a489d8af1a7117a62f48bb88d9f5db42b045e98d9e0f642f446cf8d9e17a426c8d131d5208b4563891316862d1cbb288e910ce56d42f9938e922713642f486cf1a263aa41168ac7122605cc4e649138bd21b3c8d684d91d5208b45638d131a6a349429b89330e06321a367c6cf12ee2d1a40ccd5710ce5baa367c6cf1686302496d8d348e9306cca3145e9996634cc3a98bb889b313642f4881909b20f642f4892112261364315977509221d222f4c4d907b22484489942709b217a4b3d85dd2cee0ebc1fb89cb0082062400c8353277602922f4cbb90bd234e24b4c62713061d34c114913924208c46058bb9083e08dcabe8239158e034478f8b448bd34b6c5a244d999661364490862b0bd259ec2ee8237158e195450f8a231a76152c693876b122607b460545e992422ee45a284d91a7617a43fd94a51a7117a649085e9168a509c67f95b7158e5f0c1d6893b874a424a494c0d11e3917a649082310bd22d143bdd781181517a669d84d9924218ac98887f909b224a4913862b0cae1964adb85c10a62152c5638b45181633fc69381911cde3ffc75d877b0bd124a631584d9262200d45dc8927968a302c96d8d389243134c3488d3282eb05d4bd0481bab7a2b1a3b7c3af080248940f6474996be2bdc60794a518191a465dc85178a2e1dbc3a4892119be206c30d93f7158e13342bb86910c9623c445588c50672311240dccdf0c36206a492d5d32a0e088a490c5170e92337c605861b1251236e0d997dc90373b4c69d47498a2e56ac3a493491a711d2628b876f0e92617c40bcac70c3623e447488670e7e3222406c7fd08991dbe28b8753990a2d123a4cd3b2806302a39fc1eb30c91c8607789268a2f2ee428b8cb28c7300d422645178c72205c4068c0b235a201c5638691272203bc3228d130e420c54205819f0356145c6934721a35a00ec9c880ef100e07dc20586450f461c84c6483b1099a4fa413893bb100616bc3bc873f06a64d649088a75098e4ebc049868524ca1a7c16a47218c360e6cc62876e8e3f09c4bae8345277602641a994f9263e602a07bc0df099207ec07b946e8a2f28745108d3b0a2e34e2348c53d1a4d199e04982ce8a2f14f497a88e70a2e1c8438f88f1106e23a46ab886711861e3c30d93eb0f6a1d243a986910cce6194068881b0be207fc84e92cb292a14540bc833500b1231e2f89864918b0e7c215483985ea46a2406c8170c72344c1f28cdf101a13341cd85c91889203666f840b10720ec49f493bb04e25d7440685b90ef20d4c5638099068a602c9318189009e50c241cc39b0b924f9462448178c72205c40cc3fb1815205e40b880d158d205e1ec83af07ee067c3228233068e4d743af844d0ffa603c501847d06321f8436f96b7188e30743a68bd68a5f14bc01d480d91f223a4433861b03ce6194644476f81a2) (ReplayFast.packedGroup 6 0x41146548a9f07ce034c432811f034e554c40b8745298a32b208bc173073e34845688cc10c4a07ac9c6941f108a21244258867118622fc451806b01a618941cf85d5023e33a446286cd022e356410e8d3081f307bc0b985d30c520394bd2839f303e4eb403293dd0baa15a431e81f70f4603e410b904507ce63240d3943b133231c41a695f50e8a563caa9421783ee05cc1cf93ad0ad228fc6908ad101a607fc4248891263257fc0c6943b081a2664638834d18fa57d20f7c62901ca5e94032981f27ba25f40f78cf11ae907be52b8b39073e607c3d780cf066e5d4c4539391235a20d407793b5167d03e63fa81ee81cb098c10b817307520194c0f87af0baa18a4072855f043239a46008bfb01f22f34067808701ae07fc424931919d206c4366806b19fd157e0728263042e174c032981f0baa18a43fa86530aa2157c3ce97e928a21c741f3869118022fec6028be50c4a6094a86455fb03e019454793dd0c9d08662e983a9183234840f38c7481cb098c10b8065303e175420f80e5131e08ec99c8d79043239a4600890717f5128e9fa981e84c7643410b817307520194547981f0da20864c53855f04c62a7c2518ca88abf18a42b4863d0f4607dc3089391018252642ea91ad0abe1bec26892ad0cd61bbc3e085fa8da3607c9ee8cf0843305cc1d48d21187e2b4210bc21704321f3c6c64219b03e4fec5a84217b21a0194547981f27ba175431485690da21fd43ce93390ca6499c2af87e70eae1c9c3f587ef0b724d3410b821912291b461cf8065303e1ebc52b8b39166a35d40679753114246b49c888c3192e2cfa032c5d500ca1f645c38957303e4f743688e69314e41144da8da117c91b4620f85d5303e32249ee8c19147e079cbea86d1198236861f387c11a49019620f85d5303e255c64480651af329e44e38ad0970f255c20f85d5303e32246c64957873e607c9fa80652686295c0b985d326860194c0f93dd0baa18a42b4863d15a2255cc539045153e0f9c0fb89991a4a069c3a287592aa621545c3891a80cb175420f810f00ca08ecc0f93370cc618a42b4863d1af24bc4982884109ce05943dc86109b1b2bec4e38b5080cb01941a744c5898a1214a5c4d798f82607a032c1a7303e4f743d785d50c5215a431e81f70f464e44206899926b263240778d25098e1d6434288550ef20d4c2df8065321611bc067816f066e034450e884b0f8220d43298531024d35d65a898011649263e48089fe81cb175431495eb01ca27ec4c7497f844e25fa6b7c28525e51a4e21c869282d728f40b545478062151a51ec2fd14793586096952488bf1a3422f424589860912357c4030d5d24863d48920806f137401b474382561d0a086c239021927f601889fc9733036c5cc4c478bb2311a6a7c02530c1032e01580ca921f107c487445b807e116a272c62309c934f62ef971e8a4f16dc91044838f52120a082c527020934ee63d93008cc31a3c33047118d4a1c4269cc06b1d3d34ce31389829a5b020457d4857881615a4b74870b10ae11b4a9995f118cd349e29d80049a4b18a42ea863d0ad257d4420869b308e07e40d1885490af18a431e96e90e16215c236953304b2349242acc710ef22152692c1fb0992412a42bc6290baa18f42b4870b14a611bc3b9873d24a6215a4e3c3ed073e358c909944f02de22942cb870b11ca271a68bc6270e12517c5f44ce991ca565467487829a17514c9964cff84e20d1416945e987521d342f481730be625d46e8891b296933e620e844899eb51f46074cf18fea320a231c6290ad218f4913846316de154ca19920b313132d63288f290f823e0242dc5690702278439e885a84eb09c413a93272c120b3a659d3db2ed2603a651c17d279d325e07784c099134ce43fa87d9047531260bf819f082e24940cd817f02fa071cc8582791609121631f8779090914be501803b272207dc2ec8c0b279e11bc53a44c18982312222ac1392721114e22984550a5d320e20e972698ff1e743188c732fae4c12224c449269d31f63a2837498eb18949194c71a49e078c3424c67aa6e4aec5504c61a0d641dc1b2903098af315c5634c5b8e8a4ca262bcbdd0a2d17ee37e95a50bf650ac9824133826657940bf81de873b06441ce885e989314cca4a4c4782fe11ba622c4192fda489443b4c3f9a1a128e06984a2981f07dc2088c0e98735d944e68bdd186a23a40b785f308ae355cc4187b2986b034c906976498634c2c43b4c219dba5d92607d8c92a113036927948c981705f40bf950688d711ac2c545218bfe07942904c0980a212da5a3d453254511a6234858a968b4aa43894b43a1f6048a486c78f12192d0601d95e490f321e4c054b11878a0f2c1c84af78132602a51dc0d7157119363268ad2947316ac4d84a3789d603a2514c39d0855288e3199518944318cc97f4a1f883e1f423b2c54b0ec928762ca80ce9407042cc7549e7aa0e63aa4e8c1e5138b105caa64579ab3615e24d8c1f708224c8a0dfc1b3037d26be11594229323152ca1b497785920ad4499c77708365bb2493c41d1906574c01d85628fe31f0c40247dd8fe21f743f945bda97e10542de94a0924310540fb83d6922713ac27b861090ef1cc401d92b28fb3155c82f4691873a27422f4c62702e630d2238ca23143e036c66f85e90d221f646059313196611c469d93690732))) (q (ReplayFast.packedGroup 6 0x321a20ec41f0736607a012c0fd004a166c2e485bd27ee10742668a84883b10742bb88f911e220dc45588e910ce172430d819b1bf60cdcc32853d0a8a10ac0f28399044a03bc2c785df099a30b22dec5c90b7a23e447888ab11d6239447492410b96066cc0f85e1076209c420b9903072a16a43b3839f276e23143c48ac706621b34043954e8bc32a1c2f093b08b7b23e44788837115623a4433861b033637ec19b986530ce14f42a2842b03ca0f9c1cc822501de042c2c785df19f5166e07e80650bf64fdc564802501a203f42fd8065083e06ccbee86350d72610c23840958336380c923806b012a1c84091402581fa16f447c88e92482166c2f580250c9e4edc2384025804a640c56840258bd6166c20b88f911d249040cd86430c9a0ec413893bb244a2c144d38395004a07cc0b385a90ece1de435e81eb17ba3484368865318e62a5464046bd91f223ac47288e92482172c1cf93b70f0a32dc3a286528c9b641462945eb883e0f7c2cdc8f911d2490420f8a0331d617ac01d859b0736275404993b7181632322cdd8eb01de17ac501990311f223ac47288e71186172c35e8ad312be2b143269341158e166c29794711a411af62f598eb01de280c01d841711f223ac47288e91aae490447388c3320a1af41d89225012605bc60589cd0da34edc28b4093882e0ec491293e90b52280c01d81f703364f3c0ef809314e91af62e58c55188260f49a0853d29e11ae620881f70f526324501803b19061f04348ca03007663ac2ec863118164c12329d3070b16348422b8c348b7b03f42de85fb0c6b019420f81b32fba193c23886350c49193e20e819b0eee14942bb803b1892176463f462580ca32e22fdc0651a8116f62de85eb80ca107c266839b062916f60328c908b1f03445a181fe8abf1ae404292ef01d115660688a3a8a5b03a4317900689474d043a6889d0f261e443b687830f621a2447b4427838e51d21dfc5050db1091e54e8cab276a329a0fac62f260e4d84afb877310b503f6123841f00ca03f411f8d2c81fb091c032841f03ea03f42518427077e186c2e48ed316020d144e284172d4631b4a2c43bf884e091c07e81f500ca2c8c0f5879b2e3a0fac49e8899077e0b6c20b96a3280e2c1a251c1f5048e4f0c0328b15161e186c76941f58946091c032841f169617244e28417278603f430781f516a25fb4394852d1611153e2c781390b79128e1238065083e2c6c20d84a30f3a0e6ca658427138a03f439481f50a5b0bacb514427a786091e296824714ae23e447888ab162e0cdc46242478a9e019458a8a5515f2034419b81e707da109cc3385e5048d153e032841f0a9e186c47c8ed311d2219c2ac8b0f149a2744c32455980ca287a2a7c065083e090c58a8a55066e1cd47548b228a5b14b430d88f911d2219c2a7852d11f223a4433861b0ab2295c2af980f0e3a1cc459f88f315f5157e58d898315fd1566032841f04863aa45a5861b11f223a4433854f962e295c39f8b248a5b01945a544a380ca312a131c6210c4a344a123d7b3114108761238870842f17143a5857883df26bc1ef411fa78a1e12032c065023e04a64408470823f047c1cf80650439047e10b806504c6128c31681ef0252047c238989b0b8a1d44b208a708253128c31682630bba085c1cf806504565b8432a8471025215643a8967b1a1a348429686bd18a507be251862d04c6085c98981ee8947098c20f84a326260f7a251c06508e218849db95c311a617cc4989377182d098e13187af00ca11c49db88d911560e7c44a9843019e0be4462426380ca11c49db88d312622364427862102f61d440c282170ebe4efc7e39377159e08bc60b421d8ed60866a568470842f0194238862102f64edcae188d911a617cc427893126ee2872082d75b033604120f7c11f313629e2094cad114f21fd4634411f8fea3062032c065069d041620b892481f31754228803b13c641843df964c81cb4eb42a786850e560412032c0e5303e0194314811f27ce51846bc812900ca607c08f819f0baa18f42b4943b133251849d680f9138e290451f8d210d0a0af4698847f0a9e1cacc45412980ca607c08f819f0baa18f42b4943b13324eb431493e701f203943d7841f136a29e44db8c01073e1a1417480cf010e03a4ba988a310ce2874c36816f03ca5094954834b0411047e072981f00ca107c08f94610252643c6bc412981f20394c0f80650f5e17543148a79046a1af42f586df0dc22f3481d8257019d047e08f89c7023e1dac07c80e5303e1ebc5fd8c01073e173c2a08625019e0cdcba988a5114e22a4472883511821e2424c964e823f607c07c946101ca1ebc60c8d21073e079cada886711465d4c06741178f463cbc3e38f8b05ea1e047a540f9b03e03e498187c1244d03e607c89c701ca607c2ea9461022e019462387a30f5e18a42b489b5136e2fec1cf8c67180a11ec29d80cf2ea60cdc06888a3114a229c433878b106a287437091350251045e032967b1af103e6032981f28c2311cb3d80e50f461ebc2b48a41147e2b446868c1918ce34c429d883281cb4c4c032d81f083e18a407280f90dea1fd41cf80650f5e17546c68173043239a460080cf010e035c0ff884910ce4c6467488a303621b34462975300d60ccc53c8cff179903e631480e52f4a0e7c03281ef0ba603e42518117314e) (q (ReplayFast.packedGroup 6 0x173c49f41e985a607a21fac02519910f560128aac86e741742384371804a326a1a7c331087e5c5a0f4c34f03d10d4618a8d3e869f0c54649431d8b8e39da18ac74d02e625d448d883b296d07a60f482d384da323a168d25b30ad09b63d780ce84971dac01289ed13de0c741cc94ac848f0094676410584562e2c01289ed13de041210cc025166107a60128c6303d22c545ec821187f60f8a0f4cc9303d22f6c0128c6303e74c4c03941e9804a318c58d8af10462101436395d30b9e24fc60e8ea9032d06d62ec819f13c24c143b9873d0721065e20283ad123d06560128ce4820b105c0cd92370209064e4768d16831f570c06d4133804a2fca039c237075e067c200876f225e353a032c74d0c4e4d52012c02500e61dec0128073083e01940d5820b047e02040998f1f031b0344564413380ca323a08ac77915c501ce0c68073004a3214012818d11f223c445588eb11d2223c433861b075256144e193b10bd205cc08a9777118a063c0c9847107ce301caca81ff03d21d1c19882a50056065417c837104960d444468813137204cc4d5419599263074099c2710265063620f83db004a06ac032841f27523042099c5d311224c64aca81b503621b340c6806b05a6095404383710b5212ea091c7592fad045647c88e910ce186c997802481fb18bc28540b1834207cc991407391f223a4433861b004a0ea40d58065083e56149d88173031a1682019c3450481009603980fd033e00cc47c88f1115623ac47288e92482172c1cf93b1276e0f9c012981d2ac60fb40b780b108e217649a586310e8a161c3c284510ece149463f8cc08163107c03983de804b00cc9d883e711f223a492093b7073e01cc07e819f11d623946ab886711ce3b3430d85cb004a019420f84710bb20454b8e94ed25be02c40b786312696161c3a284510f0a1d9c2928c7f183104560128be48163236c60d407380e603f40cf803311f223ac47285cb004a019420f839f27622204ab183e707da05bc05884710bb218c49a580cd0b0e1d1422887850ece149463f8033083e0e6c2e48c52819b0ec42ec887926e902c603980332ac605bc44081e701fa11c42ec80cd07622bdc05840cd80e6019420f880527b600cc9d883ed18a6172464a40b18066009407e8065083e09049ba8c56812b432cafe838881270ec4205871e80e701cc07e819f006623e4474924110ce186c9d893b707ce024cc07877708e214942b485d9133218c450486c310ee1cc43ac93ad20c21484245846d002e32ca049c03311f223c445588c511d249049db839f00e623ac47288670b96009407e8065083e200c23885d90126554c3a2934b010e05bc0ff8bdb0b920be45e683b121f9024e0128c1880e7019420f831500660e7c01283b70b9601cc53d8c1680e700cc9d8839f11f223ac47288e91aae172c0128c1b137626f41fa84a3271d00ce1cf80fd00e6024c04a83ed03ce1dac0328e71084a5d441ea97fb0bca1e643cb88a11146165c0ca819702de1d143eb974d10ce1da435a82050d1600cc057934b1102285c50c9464812b0fb434081e700ca28b45188881289e358cbfd8d350b2e05bc3a285d9019a4c1c68d407380e6025404985fb022a03f420f808102521e74bf6873100761ddc0cf84190a4a19042b485d918fe28240be817f038e0714099882d072a09e499f8027275a5d0462281570eae02c208ac065159102c62529060812b019420f88db0bf501ce039806501fa024c0f3809503661334bf698130c4a0fa405892c4812b27ac032841f1932350c65e88811a6e176403288811a6e18c41cf81e710be1094c0185970b3a228445188a50e8a49ac43388b920c24c1410895b508ae05bc69081ff26060454088849f1a1101ce0128065083e043c12080fd00e61e8c0878065083e025432084cd27b6604c1cd834b01a2369448787c10f8a591c13690771f72144c837857308e102c6078925c812b019404a833719210256032839f021e107c401909320f20ec41a5409380ca00946084073883e0c544f58d42804b03f40128073069e10440fb981f0f466324049880711f223ac47285cb0ed60e7caa98745295a1a445634093b03e02543e78065083e0e7c049409591f223c44559373118901ce01280fd073e1f3c032841f00e60f941ed8093882e0ec491293bb04e2066c98b8a0331d6024c1a987a300760714605961b181e013433383050626200c8b191e5226643f47ba80b11da101ce3b593693206105c0cd806500e6277460f89df295a091c6248cb080e71dac1689903082e01940fb8a0331d6607c07787a3319201cc5418c3d295a0cdcba98c43114e14bc41a93b5186d01ce3d18a030076640c0cd8065066610ac45288e500e652b44df8ac7156a328c3188b6f181d01ce199842b114e20d4451888f10ce07dc20b87a3319263ac0778a030076066c98b80d103fe048c0b78073012a075410c81f7082e1e8cc648a030076066c321856918e61a444cc86310e8a215412b834d06e5025621588a310ce03440ff816f114e20d40cd80650b1e02542ec94ad19f90b461cf806526d20b4462e424780ca52b46588a9d067210ac45188a5114e219c4728835137e32841c08ca72b6a079411280ef0216091a168c417033601940fb9317140663ac01d841d076209c404993bb244a07141a98c0b05a2013416a86cd125e) (ReplayFast.packedGroup 6 0x4dc1d780350036165c821836b212504de072818d00c104160728ac901f204340728061182208a493781e5020a036c31080d108ed041611483af080248940cf82230bb207340c94065821a03e4072807300c204dc03280e90ab204140ca8acb0b1e10cc1f1843d08823c3cbaf83a307964eec62641958f1e079c4b48ab92b46119c49a80db109a0ebc46e9374820b039408680f9020a0844609410580e61e3c072806513e601842ac80e9026e043407c821114ee0ebc5ff874d0e06568c08289350746213446b8bcb276e4f5c06d8bf926ea15040b78544820b3dcc3888f6e80cb04dc08680f901ca01cc0308105159601943a683e7110a24ac49a89311d9a235c44894a3276e1c7406d8195086a0ebc9ba816f05222a0c9dd827106865fba148c25707460dda0cac10d01f20394082807315961d34442893511ae4edc06d85d912aa254c0c98a76820b04dc08680f901ca01cc03080d1032a084460981e72b86036c1d784a30bb218bc0f987fd020a410c84983cf06ba4212103c257066a40c20cac061026e043403989690c4e018407c80e500e606541e380da832b0ebc06885d91d7e4dd40b78195075e01943a683e7105e48940c98be2832b0fec608413781ca06544f9806100e603e4086813703ce1564102884f126e081c56582138e9a2212103c0e500e601844b48d3e832b01cc07280f9021a04dc0f381951596570c1d780db0c5e10720cac06101f203440ca984301b50656030807301ca03e408681370c5e06541d784a307ee06d40e281f3040e31341a196ba840f095c1d183352a9507ce2ec94531d021c120cac06112d201ca0c7c779130104de1148c10821b03945a541059b9e401c78e40f9832a0396039806101ca03e43fd8b8b026e036c0c2817b006a3f2207cc0f9021a0a440c7823700ea5c6468580e90e2e04120c7c2372cf6063c06d875f2f9e05ec2458577159d063e68582370bba18ac32a8531309a59ec0c78acf1a5e03440789677139605bc03581ff279204920c7c237284e59ec313878f12d22adc3b5874d0b9e29ec21197730d9a1fa2086c1e7031e01d45a7896914ad03e608680f8826f00d4b88410d8ff62e2c0f980db030a05ec01a933d0b56043409b95bd15f504de52880e91e0504363fd8b8b03e600d499e85ab0b5218b4ac6813701b604342a58afb14ae2cd459f876b295a1d4416883991612101495241f397161754c798afa81f303e410381f3182d081e103848b01b5081e2488717225e166c03a80e9046e198c2988d0b2e32189c3b78c0101ae1c0c10382131e56586421e83691edd124611b9427225e342c248859b8ede305a248c6270f1e1dbc5fd85cf0ed61d3421186cd0fd21b82131cb4f0e062ce210cc35d1e990416220848081f32bec24883e281cb018408283e503ce03e4072826308e20864c87819d03ce11de0bd8476843300942338b2a81cb0394c87821889cb3cac1b28f6081cb086407284638baa4cdc0ce80e91a160f6c3e087c31e0a3c6c301836507963c32072c025155a06741ed87a301d2342c2ea862d004a27bc4f68cd3057a067c4cc8ca319b24d9c07292672ffe1a143f382e90e56132c97586fc81cb27b44f787c10e16071c0bf8cb501ca203a07cc129004a03e4b3d8b3081f30f9410c8d0b0baa082c31e802507b61e8c296846301f22ab2231c7c70f865c24279845881f303442ea84e50f4603e40f3863d004a118c66c80f10a76166c422884b198620d425f812711360f44521459b81e203440f3986503fe178c0b78cc30e1620c43e08ec7024d1396316964d0f862642125c1672c350416039810504310676012819c820b0414238802504962fca0cec0d101ae2a9a082c19d2fc600940828bf2833b08ac099407380c201cc2728d408333037c91d8199033a17d22cbc6310036373c78e90b10f76401a272c24709ca2d422c7c10f01a25832272cb8b09ca1d7c06d823703ce05ec3a8857708ce2b44b3d8d208aef043c0688fc71e36413cb0d44e580ea08dc5c585dd09ca2b446a28d33040e3484699884f126e211431386630a6201d4c26820b1a6242e43a693330f65139603a80d115a1081e38184e483d30f2c9dd407380c201cc6a041938452066c995407383d2091c2bb80db040e2e2c0c980731835064e5c5875102f601cc0c9420782f6188459493b703d65ec446c846716a6213c59e8207021a034452c4577848e2d4460c8b8b225e1dba2a2c2132c3107a612381e907f630620f4c49115fd01860f48061191e4b6c067452f8322079c37180a10bca5002030c061191d10d63b58acb086a2a72290cd07137e3132251c1e709460fbc6de834d07fe4eec3fe85208947128c54e452180ca47441d18c4c894732ec313878f0e9a1ecc20e89350c5e2134ada8ca684db0ffc0da406184da018224fd90f1559118e4f68cc908c605f41c0406183d20f9464a849f03d20184148c88101b5018664982370c5201d42ee863d03d21b1c246967702de272c1d7819f0c4e15a40f38203109e24dc44287450e0a514c03095a124d101863f48c1d2d7e0184148449f87ca079c649896512ce189c3c780650e9a1ecc1f78935161e213446b93b701b6175403a8a4b2b6a080c589816f070211bc42b448b82f6188410b43c782f6085a1c8c3c7079a0e4220ec62700ca1d341f38885036a24d40b78ee285a7)))) (q (q (ReplayFast.packedGroup 6 0x61bc04081850a6a1c9c20f969307b51c9e5af87512b591c8611786d08e3f0ea4371c02517864da45c846518d7a1ee43e0862b0c7a1944a1386e30cc61c2c420970902ca139c44d46e3804a0b8c5dc87511d21194635e87f50a6a1ee43e0862b0ca21c7c37185690e1621040b28aa1004a107c1ea8ba505c6349c5da471fa6061b8e0c286e28deb0094535936914bd1b8e1d485d3004a107c1ea8bc317721dac3a88177023e407c0908e7a8da314d4363c025178639a45b146bd804a2f0232bc76b00c22b7432b8b968d7324340308b9e8d230fbc54b468b8f1e1dacbf593408ccf009456a892d16bd195e3a689a90c4656622e2c6231a2515e62e2874b0c3e15e2329c0250d02296a327c3a9004a2f145b2819129c9189645a86248c9b399c61d8eb08c6b63340d846258c3e3af2310c5d3075206449d545fb80023a3a2f5c61f0e9617149cf45e991060d02253c383094d178621a8ac88b934c342c5445f8062117a2e3d217047d16762ce899a8a6759c46828d190a6634aa2dec4711771168682781fc8b3b00944f4459b8a361bea2cbc5b103bd163e006801701c5156617a85588aef01248278181139d157e05c956a8ab3202c42e880087ab0f54533455182e62cea015c057005515162fe94cc8a6b0094574452f975a334c9d88d188a43066c11244a3985200945b943c799ca00945de41d3815e04441e341c183a607042df44918c5e1412245d47d0449073e94181ce88ef494c1c944739d762d8a03cc7650b4e5932015c02b00f1118e24c846281b300ac08880d881e7015408c80f281b35aa441380d888cf0744121446380621a3467b95cb2d55107620e8543144910d629a8aba88471aa474a441daece2aea1e3c68909ba4a121b9c6a708e50d3e06a8bac869b1dac08f42e394ce2e940388ae8805b00b4384939d2df10b4e311870881bb0374308421387d629c2108cb85175a1c0c5e040f99a7e03e464741e585fa3ee20c9c0d101ae2af209bc66d0cf61c4a099c95d2f69045e1718f6b05da3e52086c0011f8904160cd941c81f31c0c68c40a19b961c4a032c62f2bd5018603281ab00c205cc05080f9003600d47e180a101f200d4030801b00ca585c08283ad085a05cc0d5869302663f24ae984c32086095c17c8f1f1795041649d806481f302840328173035603e421d843d020a585c7e1410580c20f8c05080f908763aa421e83ad00ca05cc0d581331f920d4c261908520860d9412b811681f301841f180a100ca06ac086810501b6061407c8173035606147a840f987ee11042218ea902e60c747de8c130742079c3db8c4d27460d844228fbb04e249ac07c4117989a2f2c62781e7022d04160308065035605cc05083e30ad204140c983f7069e04da0c9c3a500c904de8089191032643f4261898906a64eea082c065074a0284221806107c63aa403280a1021a5c5c09b83e31d5252946098f1f01ae0be417e8d1b206a0414847410d821a036c0d581850ebe0f22086c3a5021907361e59644832b372c5a2410d9a1615a41f1817303560434b0b901121fa10fc0c99190821b342c03a85690c7a0f8c220810d079e0f341e5855e832738fc17d82f905da478c7ba9163261a0f4c706418d85fa3c3a09bcc1525b6350a099cfc90d2626240c09043008e0be478e4117a6f6245a086c3e30c521754ac88d0b0ad2043422186630a6218f4b8b903505da0bec17c905b23aa3c3c1e983d125de1c5a086c6290baa564468580750c7a195c95690fd087e14c48c4903705f20f4c2968f748143019403080a107b606ac01293a917e208fc78f808101a22aaa076cf0305fa3ff2050c0a1074a03b207cd7df290d03b61b983db01da0f94316863d0f4600942b485d51a1603e4c4e9337255a499c3ec8551028e1f9c581811681f30f6c0769693004a03e478f8bf281f30f943e0862d07b606ac420802301da5a4c9ee802501ae03e46928cd281f305cc01283e70a5e2fca076c3a501da05cc0d581330a5e0f9c1b9823b07ca0f6c2ea93dd2c2e118c3e09307199e3492076c3e507b60e941b981f70f461034c6481a70c5a486431e8173035615a42ea8999113603e43a2875910aa0d341ba8893111e03b448d94b681f317540fb840d31924864afa8d2507ae46b437d40a187ca0f6c0b981ab004a27d44fb85d3074a03e4558969317ee340c78f80a119c6035c1f385d519ae34943e087d881f30e9401289f713ea18b431e81730356034478f81ff30862fdc4248ce3081a07dc0d388e5263215a42ea8999296e06c43a280712bea33349d6885481cb0be487f408d9b4649e402681d880e72d1c93c406580ca03e408683af00c201cc1f1801b046630aa039c0f907b203e4032980707ee03940398061021a0ebc09b81e7031a02343f096e51642176439d97a8831b27cc0c680db02f6085c2338d1a831b4d740cf83af046617649ba922302de1dac0c696191092213c4728937042614820c6cd1b19e60b4c61b408d80e6039407c8065021a06343fe80db02f618843af935d075e08cc8658abf06a60624046804f13961704ab48d070ed6601493089da831b0fdc1d79225033e08cc75f80f7247504de9ae8c1317f2173cab4893f01b6222c5e54105ac3a5efcacf975d08dd0196082806501f204dc0c980db0c6206320c9c1e70fbd063608681f3021a176403080f900ca) (q (ReplayFast.packedGroup 6 0x112117c6230d1501c611793fb045e017c0388ea704634f6c1ef422f835a017c0388ea7173a08bc9fd805f0c5601c4c4d8c6916c60af45e1422f8c56017c0388c691d4e0f7c9ed81b796c62f0c3408bc080e306dc02f80712b6e08bc11c8557255a08c4012847111022bd203fc39f07da605403f423195d206de02f80712b6e08e40db83db00be19149ed8060836f017c03895b704720f6c02f80710aae4ab43ec85a92b6e08bc11c9227046207b45ac8b9502ee1d441d2863b032206dc3b59884846320f4363402d846207b423882d11776264c4cb802c84630c7430f874b04620644459423196b2199c5b341ef8d7a33aa03ccbf5004a2d92038c05f03de01c4b2685a92ab201c40f7862b00be152c32c92ad01b600d403c871d0c8a0c540308aeb04622bb218ac0350ebe061406d843b079108c63c78625294501c60f7817500e206b6322806080e32ba40f7862b00be489c0d687af07b200d406793370b562e945da8a67074a3aec0388b63080a574c10f81970c1e5cbc5b980a90dbe5d14c5641ad83de0c540d68a67176a4c4411841ad83de0c545e08a6700be06b45da823196c60e9475d41ad8462585c06d8bb50c6e11ec3a5861f0ace174c5e1876b0af217ac0d6870883df18ac02f81ef0672152cb2686591212169c38d43398672009459883d500be489c19c83f5074a01c40128c6301a220fa19ccb9d15d2017c19c922714ce0ea45d2847317690ce65748a6700be0d340f785d506721e74933803b134233e219cc3a9244e4ab45d285d10baa15a43d7871f26b2033c273833720c21d1419c434d95d2299c0f783150f5e033c19b93f5075217445dc875106730d34390431580be0c520f7c1ef07bd0c569138ba483df07bc02f93da83df07bc171c64505a701845ce41ef8c56017c0f7854b2c9a19642d3871b047507be012872103de124c37141ef804a2f040f7802515d2017cb0b823b244e174c3b5802507aa2ed45d293410d164e4448c85e301de230cc7841ef804a2f0429a8025125a2ee20dcc61f0b8906b60d68814814f0b0405383928363354c196411f8c9e2baa031c02515ca0e7c2f5405f80c6009402f81b100d60b4c57483a90ba606e417181ef17821f043fa8bc3170a1dacb4983d5066e5d4c08f88a50ea24c6431a8bb88373018c01282d315d2174c1d481b100d62d8c0c881b92632229421283ed17861fd44f58bc085a7018c01282d316c64c4c171c063004a07bc5e087f50ca10b4e031802503de2f043fa8bc300be643c15ec6b5170907be4f5806283830ce42668b7280c7017c031864519d60b8c5ce406380be2e7402f831500be1ebc3ff81ef00c6017c5ce40638f5e017c0d8864500c20f7c0d98bf325b62cc42ee849f2e36337c2b4862900c6334c15e8cd90eee067c4eb82d3038a1952031c5690bba27bc0e08663309a018a0e0c6290bba4c9c31e81c5038215a4afb93610d061dc497492ba8383071431e85692bee5ba433a87712e2a0702031c72f00c62822169c63d2dd227fc25492d485a32fbc0128b5e85232a5c0128a5e81e329cc0128a5a81472fac0128b5a80bf1fec3fc843d036219140308bc11786017c03a80db0ebe17ac39483a301322dca02fc7f90c8a01843fd8bc10e9a2f0c3b5843d0882110c21981b101462ba41d289a900be246c5d68d5705a5028e5338bc10e9a1e3c4d289a110de2d8c0518bad0c461ecc49589311d9a2244a4e8b9120b259dc5c280e9042205bc06a8f89052216445b981e90411028e4d089a510de2d8c2ee874d0ed61e3ca13984d174a2ed407882d112822dcc38e80a310a11c2e7708578814709c4bf793ba80bf509c480805f01b61d7c3a7405fa84e18ac2ea846f0e165ba4529984d014654ccb8a873900bd1dee3af872885c71fd403041b18ef606c45ce82e3074a1dec322806105c60e640d88b313032067cc2d4781af1e4eea181c30327751dee3fc844105c61dec3c0864500c2342c1d2839907465aec56b478381720cb23c0c77b0baa110c4e5477b8ff61fe422182e30732191406d875f00c22f045e18729119615e23b9cbc316c62e44bc08ae88edb627c841836f20651d9e7429073053e40c216ac30b05a906562b481948d231a44539473587de31ba171c1b105c61cd45ce4765acc6534239ac2e30c8a01843fa83e4862b0c5459842e38c8a110c21e87f90ff60184171807501b61d7c39a81850e9f1d1c2f5874d15da624c807474787922baa171c6450ff201843fd843d08862f045e1878f0bd61dac3a680db0baa272c57489a91236355c3d98623175a509c1718e868e77643c5ac4563aba6158a39ac5dd139506c64f581b08e53061457483c917711c9e5d68ae927062ee21cec0251346267c574802d16c5084e1f68212805b0fb401685e707391c860128bc283631af40d887210fea177411594f707324c543714721804a2d8c0d8841f321e1af43fa80251786033c35ac3ed004a107c4d1899f07aa1dac1cf83372ea624e492f8e71258222843a3874f0f321ad450088f701e22442328cbc330022e420d8c6510e4214d435e87c10f8a1fd40128bc3175a1dac38f80cf2b3a2ee42ea870b108257d40b781a11d5217542b481f7004a26944d083a9083e18f411783d52ea622944cc840d263221540d893ad05c51c8635e87f50da1194635e87c10fea1944012841f0e42) (ReplayFast.packedGroup 6 0x192c474886711ce230c118805931d6318c0778cd91992231cb3c44718f9e088c01289ed024910361188059140608c423987a303ee088c02c86430c3600940fa889b100e12fc5528aa92cd2239c46194d331d50dc6403894c8463042c111837083eb11c40fa8ac7095623fa0fac80700b10496085822300b2190c0128231024a327c67781f730b223a4433847b0ad217649c793bf08d21e34206816f03ea348223dc223004a0494677971b19c50496118822300b2066c321802508f6176424e81f731d6280c077803b18164e5466d88f90a7a239c47488f1118622f441b849f19960e0466a80d328e25ff4092847908ae01ac96a84b913f2162a24fc569098259e466a84bf0c5e57dc3d58610893b088c0858025272a327223dc223004a4e54abd8ce08463042c1118059004a08c4239c059044600942388807272a2aba238c22302160164c81829088d3186c61c42318462327a101d4051989042e0f5822300b2066c321861b004a27b44f78473155a2f7447c84692b56334c47488eb08e233ac623862f10ce23942b485d9040605bc983838118e6161c3a28cc908ae615c61493ef301601ac24e8cd927fa1312055c6432e8e042cc8582250c1202aa239d90300b1118e20285628033003400c807c873b39b47ba82a71f0d088e02c8229080248dc0cd82232eb611aa111c2290336100411195d3075e48940854059873a191402c8463004a090c6428ea919350e760128b3100b30e741ec805887430e840378e7480b3118c02c8c85153e09a4474886702e616546428c5e880f485c1ad439d80b209a40b9839d11d2219c2318acf0b2a324a1ced3b900b105e62b4856a80b311ec02c81278aba4f6a02ccb5108f64e4407783b7041611cc8d6876b11f22c5c59f853d11e220dc474886711ce230c30d802501a261940938407024a0e742f8833502f20fc4c788515113a207c02c4493ab562d3a23dcb2508e6186c47c88e910ce1cfc58b447388c6295a235d57b01b511a60bd8d5088c7118c89180252786321464d4463804a448c598445b84d223a44338c85122e32fa22ccf871eea1dfc7c7421384261a4205bc0b70b410eee17e83ba80e300940384285850a1562212c2a508c50fd601687f085a3036c168437389fe0dca03ec07d03010a1e1988ba880070a1c00141e38f5a078a1e4c36b21e50eee58c8a3c87530acc22d410b821600eca834273868a09ca1cec8e711d23b3443392590fa90e3e0688c0286af2d9c0128bf6869b13f4133433994165ed4240431d8882282a18ad6391d8e1e8474442e39d8e253cb1c42bd86ae0eec859423b9e960bfc867423787fe067c114823684732fc40128b60846f4924111844d06164894c558394846b14d459840bd817a60ea118c807156108be7fc91990ae6469a10bc25304a224844ec421184162c720f7c4412d6d07b688782ed234506e631392b530b106b617c904082eb175c235411fa0d2110482b4105887e110485840cfb0f64b4a03fc001215d01e6177917480c7175c234405f9eea464417e91e2805b017c0ba802c80bf018c016805f046101d63e391a880e30cdc5334063a7f600b2022c40b07ad00b63228061005a01c402f8045006a585c06d8b8b17861dac5d6959d15d10116016804500e2017c03180752e32298c535992514d22914311876b0e120e3c4d44063805a0114038805f01b6018c5e18239023e2f02031ca6b14d21c2c4868a44805b0114038805f035a01fc016862d31361b445ce402d80be01c402281ad00fe01e40169617046a2f0c0388645073a195a016c75f0372018c016874d16ce643c0f740638c8a1cec082402d805a196c04081ec805b08d4016806280f301e4067407f94c6296c5358a6107da1dac329839f14d218b422c853100fe1bd47388425158e1e8c2f985e50bde228cbfd88bd0e8a5c2426f87cc835b0114c8683d4823f107c5cc874b03721e3c38485eb12560e6476698e72935041656e8ba10d722e6203cca69321e01e2067c11f173d01160d68071008a017c0829617042e00d421d9719021e03a41088717019e478c06a83a515b1085e0228105042e017cb0b843f08765c64087807115c20e948c8874d23ce03a46858b7d0e223b1a10bc05f2c2e00d45e041b79f92427c8584105808a06dc11b80db17161d7c3a88104836f06b40db41ef830a2bb4c49902a836f01c4393410580be42c2067c71704223e2a022c2e30e42011408281b70f5e017cb0b822b019d06de02281b7020907b60128b5b0b9e1a2a0dbc05f2c2e08ac01281b6820b00945e1804500be04149b687af019f043c06780250d6a2d8a082c025008a01c40f68bb90c3a011401285dd03de1d2c10b85eb11ea05bc1cc810516c507b601285dd175e344c0dc874b042e17ac47a816f073204145ae404585c614d438f804516620114038864503da195c0308ba083db0114087807100be18f43228061131a262c5cb8b9f0c5a1e8c9c18c6301d207b406a8d81255a585c2ea9267010e08ec79781f72722069c20689991136166c42a8f4b2bea0bd43888f8a808b009403880450a6a174c5e18025045e2eb2022c39f004a043c038805f0c7a0f9407480cf0c5a1e8c19b842b114e20d45d680d51b023dd47ad8f1d076a0b1c15882bb04764e4413f8e6d1e7207dc0779499024e3e341648f2f00ae1504b4f8f872d16))) (q (ReplayFast.packedGroup 6 0x17dc2fe862f0a5a10742b2843f128915ae2ec87af0c8a1ff4039809d0c5611c61d7951d04060b2cc8f409d80e60ebc0cf83f7022a0d543d786450ffa176404e8271068618a493194532ee207142c5409d875e067c1fb83550bb215a40ee951d1b9e080c85882b327e657ec2c0838d0c3e0f3cb23407383721ebc32287fd075e18642b5874508e215e43d78b730bb201cc21f83af0c4a02745234625875e17640cf8315057a416458883d10c5e16d40ca456b94ce15ac4748d570bd5188e0cf81dd2a3a18942c796be8373176431196e50372509404f93d70ac205bc3d786450ffa10fc313874526061c5c074831528a613ec35194ea8c4f25d4c6f41b9833e188c23e87af0c8a1ff42ec86232dca0ebc0dc87450c4e07cc5a3862f04ca10742b286a3113d189e31187af0c8a1ff405e83f7075e067c08a86290c4d18ae1d783f7033e0454314c3430fd20024bf083148c4f1ebc32287fd017a0d0c1014623875e067c3d780bd07ee0d542ec864500c61ff431182332a3a080c0a08625811a11c430f95fb2161188e3d780bd00c6187230fd043215e0bfc78e461d8e9a06e2238d093011a0dac82141b990fe17cc3c781b915a1018e1d783f7244a067c1aa85d90ad219040d9877708ae4d4c3578c6508e2603c416852d0e620c6499f860f2606018c38b84c30411183ebc795fb041117c6c2283928bdf05fcc0845eba7d62f0a2f2cb852ed64fac5d845e380c22b9a28ec19f0a3a0e322eecb07183e5e045e545d58c3625245a845d380c22ef22e8c0bd0aad173e31787048b9b2b6c56a891d15d904060808b408b8b186cb6f43a182ee0e82037c06f19151686ad797652d2a2e945d6853d2aee2ed22cfc2232029166e2ec92772c125e0c3824599875652d49f04595817a2f021bbce5b1c9a15cc6ca406b82e6189c3a685d3074a214ca0f83770b3e01ac12a94450f0d15e65e18b63123a2e422b5d5af1749159e5248a8714da5e0453e455d94d21574535456188861d222a5c54b126512a652f84a914d51576532936314891566c1d85cd15d1155ead58b908a9762a4c07429ba222477414d8ee48a832a745668a552f0229da29ac3a3108d14c61468bbc8a2b12443ba44fda0aa410c141909289cf2da45bb912315ae5e045aa44e195162f1a26fcb0d28062bba262c3af160113069a48060897f2c9468e8be48957016403044a9948a5e0452d449fab562b6c9b18b92893b02f45c895ab1781124e3ad8760852f1d9c14b8e7f054a40ea23dc0db08f611ac5e58d03160d11ee56b8b772ac22dc223cceeb1db215cc73e4473a69a52f222dcde51b1215cc6f54351a6c62b5a0f5c55b0a6607aa14bc76705320a5c746428d976a2d8c4798a6683eb2d2c1a88bbc836b1b7c3ba8669036907ae850904d051a41c20dac775258e018a085c3a323b902f602c810b182e11ac2b4810b03ea186c48e845b0bb211cc0f580bd11f2239c46181b5080606cc50494ab08f21c7468f94f317ba1cc456141b583d606d469144739a8a115e20181b308ae52aa22dc10b15162d3a0faccbf021756ac02c8be52b5611ac22d85d9017a15a4c2c88e7118632a408581b308062824a5584790e3a53cc22b873103e9115e63287770c82067c9ae8486821702f422d8ca908d61764085939508d22a8a085c10b30b107d62348a9a836b2f7456940bd88e6124c0fa81e708ae11ec0d9847303ea02f4235862f0c361ddc20192d70fe612741d7984f036912763988b1e88f711ec239849383ea23e4474886707fe11ac3178c79164e0ebcc4681b488f711cc9ca8cc088e711cc23d846b0bb206cc320862f0ad20ebc0cf877708061abc63294ab036a20a498184878e624cfa23dc4732b5607d405e81b30c3632143bb840329564b5c2cc4473ab5611cc0fa426da0660d7c81a41f588d618bc02c81f517ce23e49dc874d272a23a4579897509262fa20fac0592b5611ac317861b03ea176447c88e911d6219c47292df02de0e049838bfd0e8a615c5e783b304d911cea018d44821723a4433823308f611aa05ec10b017a11cc2438a9e892705bc1d784030369121e23582330b96599c474886708f70ebcc47410b821602f623584730bb2172c30d847b2806599c05e88e910ce121c11983af174e4dd2243c62f15a6100c1d78ba7036911ee02c8c1708d611cc2ec85cb017911ce23d847308b511ee0858473990a124a238c18f1191116e0f3845a817b21ec62d80bc88b7116c59244579b6609a21b8d5811635091e27894848463036c02c817b2ae6630c47d42178c8a1ff2101c3f700b907d602c8c8515f905e61b58fb482172f9402cc059040617640bc822301a608c40858025042e07d44318c6311f223a4433859502de31fa101c223004a3f620fac0d30462088c944417981a601641188223316a0f52069c0d30446091a092c179090e4ff2069c1f500b2080c2ef823103ee190c09284710f46226c25f83710c62186cbb2854301a623a445e84e108ae274c2c3437180b2080c0fa84710c622dbc11888630f46066c1118025181e05f41c08cd2824b07d402c820304621f3c111802506e204943188b6f10c6328c1b889e683eb01641188a0303ea11cc08787cf0446191401285611006318c07480d12642334a239c4d32af6145a101c23100b2280c101440d82f64f7a101c40d0446043c01282030c36) (q (ReplayFast.packedGroup 6 0xe8c0da85d70dbe234484641b58f5e02f4001802900ce30740d18347048a603cb5b81b50a2a120c0c0930d0082054c1928288805306e421d81b90ac200a20eec7170c5e0772014c1b90f5e02f41fb83b7034615c430c841f0c8a1ff421f81ff0b5216ac2e08b1130763dec47488671aae2064100945324f20984b0e825f00521a1c4218269113a4a0c23091411efd09a61f883f311760db49f54201857a032409f8205148e079c5e641ff848a1ebc32287fd0372000c0d181ff0e2e0c5409f8a47272a381a0ffc2450f5e000c4a886450ffa02f41fb92250372068c31781dd062a032409f80e101be291c9298355254e05bc0ff886711d209a458441dd92a204dcc3d95fb1b9657d4af98685249e07e437883d683730774349843d0f5e02f430c81950b82175cc1d86df11d242ac43386e103ce081417e96cf037242ba0cacdcf048a410c17c82fb05da3c74857906920b214041e8819483bb1ebc05e83f7034618640ee86410e92603c10085c10a1a60ec18c832511d200044338d570f6a17cc10280c9063a368c2208152840309143d780bd068e02861fb820103d6123c82c85010dd602820f5c3cb272507763d780bd07ee068c32287fd31c906e6b0e9042834707ac0dc8777080618640d994ab03ba1ebc05e8295075a5d7413a945300061ebc14a81a3037109d600181eb0f5e02f40dc8403052a0eb491281b329561d243bb864108825d741418645047a1ebc4a8852d08d210743178391070227ec13a439187223a0a20ecbd525b62c4a1c8c6450d7649a436b95350922162c546856512021e9a14ac1eb0006191411e8c1d170a0a0c14a82451b464a342eb88d10db50a560f581b90e92000c3d780bd050610f420181b329561d24322823d183a1104b5b965d036a1b7c981816f11f2273447488d517a90a0e9dc8a4a83d706e43bb84030006191411e87af052a07ac1d6828328a6114c2d597a90a1a5e3c15483e316220d4c22b428383d60eb40d987490eee19042b487af05060b2e2d5829b87220f8a141c1b30f5e07be16583e283d7100c0d994ab0e921ddc32281ef088e0a0ca2984c3048a49e4b0e929b251a16342eb80491a2218bc5b98319063e5dbc0f5428396e6081c53341ef880606cc3a486410f5e0a6c14185d70dbe07bc5b9428385060f8a14ac1b90eee100c0018645047a1ebc05e8295075a1074a2984530b565ea428683532f1e0aa45888457931257e4baf4453a8a6068e1d6840308fa4eec0d1978f1312162a20ec295075a1ebc05e81b90366000c322823d2eba0b2a1c8c44116220e44247975f25de282a165c6410a5a0d0c100429583721d2421e81b9080606cc0018645047a0a5414dd4ab0eee514c12284c325361634286862f06320c24baf429580061ebc05e81b9080606cca5587490c82191411e82830b821434c1d831911d200046ab828d8e9a1ec2141c52d088208062408a0b20b20f4431781948373000c322823d0372019c5c4936315b1019e3d786450ffa02f41fb80670f5e19143fe8dcf0ad2307424a85d7048a410c1d190930d2610e414c8887305642ac25684a683731ebc32287fd000608f430e849f07ee019c3d786450ffa06e42eb82452086095c5b941b98dbe5d148554067875a58ba001c5690f5e19142ec8067000608cc9ae96e50dbe234422b87fd2155000e0338003036606e43a441dd96ae297496b873116fd06e62ec81b9040209140ee4201833e11f20eecc650ad21ddc320819f075e307418484431a7a5ada0dcc403295631942b485d90eee19040cf84868007019c00193951711000e00185d9033e0ebc3d78645017a0fdc1aa81b903e6514cbb88b4704ca1a8c122862f013e53aa0dcc1b90686000c0dc809f075e5aea0dcc3af0f5e02f403380030c8a1ff460e8089087e1ebc32287fd148e0714c2c88e91aae42644428c9481130ebc1fb9225194617640cf856903ba02241018dcf2126410c27e817f28760a74185830d060242ac22983bf0db2124401380e91511000e3d786450ffa019c0cf83af170a02f400183f706aa176432281f32ee22d1c13286a30c5e2a342b291d923f21dfc8fe400380ce19143d787fd03720d0c2ec80670f5e19143fe81b900060ebc0cf83f706aa0a0c65187af0c8a1ff410090ca8507191490a81c52bee2a342b2966c80070fdc1db83af2a3a080c82182cb056642ac1c690550d1e0f2c0019068837317641d786df048a3074468911123ba0a6c1418295226e4694c22843f26e9019e3d783e30f5e19142b480670bb208cc22b87fd068e080a039c6df16e6445c8f3829d2405019e0dc85d9033e15a4033807308061ddc0d9942d29561c7414640738f5e19143fe80670bb201cca12809f02fe0f8c04e81f328a60994351862f29d502761d7819f27ae10c41aa843f013e0b6431286d501d21d7498140738f5e1d342ec824507c60ebc0cf806707ee0d54651922500e61ebc32287fd013a4c0c88b8abf087e1c5c1e59736813b10fc1d7819f07ee0d543ae86ab2a664b1c12c97d1244a328c2ec862501d2163c6238549004e3584399878280e71ebc32287fd0bb20774044808d02fe1ebc849904300e60dac8584073afa257ec013807f0172187a033c5d9033e15a4039864108061ddc63281b300ce4cfa039c7af07c601cc3d786450ffa176404e874508e215ac0f98b472b3e) (ReplayFast.packedGroup 6 0x144c06d847b0c2a0e842e64105805200249a4806f006a0234044c035011230745c48b7916ae0fbca2183a308ea5bf4a5a80cf86ca40d2044c0350036424c821825706ba2da45bb96fd16a901be23580290c6210a401a934900120224067806f07fe0412037c61b00dd041601a801b31c9033e23586310852186c01a80cf00df30741d188f900de40d4474836f28d612fa067c035003659bc82189fb04ae52bc494856681130ffc014803508d617649ba817d033e18c4004851d12160efc2358631085200d40448c1d2d6e0cc4220971721560a74821408988d618c421480350036424c226904306020dac03f87c70209019e004859480531274004c0090eee5de421e800900064d2464980890c8a00a403380092692000c06740679116019a014c00300124d24649802900c6033e1188bc0805300243bb97790882110c00193491926603c01481948143142446f400987b20022037c8f911d623940c94009801201bc1d6800301420fdc0f7975d04d102f60f28ef0801302240378349075a000c64983f7042e0024226406f81120d1c00180a1017a06540678da3251a10ec03740cf8c8a1ff40018c930876068a05ec0030112601c0508c930c8a1ff40ca81ef017a4a6c6d192792c3a4a34261825f048a10a41ce81750b5216ac2e086130c5e033c5888649108623a4433810b07562baa085c0d70aa222ea05ec3f7089a489405e8a4703ba04fc2d485ab16220af2050c089068e0282067c6df179e1b8408540a18112085c0504089800619140449349192606e406783ad03de0d0c1d68127047a1ea4c0787772ef24d241fb81ed00d607a468886a9257907be11880db030a1d7c3a341ed875a1ddc3208569059607ba067c089024e19140dc823d00064d243bb9779032a10f49a48c93301e1ddcbbc844100530fdc0f580cf2c3a00a2067c48f019e5ada0cac19516e906e600180892692324c054c4cd18ca0ebcc079349061a02a2044c3d90112000c5e0419580b22f3c5458b0a8327172caa985d48113000c1ec8c9301120eb4349819518a1022600183d900b21914044823d08d6064c2208343192631440d182452c3a16a42d58b1100fd068e12b904283270f6402c8645011208f41fb880c813b17642f7408987b219143fe800319260fdc1d7819f06aa11ac2ec808903460274a2981b52ee217dc2fe862f0b1614b40c9956d08b1027604e862a8347022421f800319260fdc1d7819f06aa11ac2ec82450c4a03a4afb81c5148e3142044c2030686080c23585d9075e54749f9800319260fdc0cf83550c4602246284195866a2b3a050c2330405000e05087af000608c45c240a18006036c2e187af046202843a581a281431ebc00181950ebe08c49ed80a1087a1ca2050c7af07c6065405082330a320ebc9ae819f0eee000c06d87af04621d7c3a58b110882206c04686df2e8a07b48b740738f5e0f8c050935d075e000c06d87af04620fdc3af874b04661ebc32287fd089a0d240468072814302840ca81270f5e1742050c7af000608c40508b84834721ec5c840a180061ebc11880a1075a1dec0ca819f08fa02820cac00301b61ebc11881a28143000c06d87af046202840dc81a28143000c06d87af0462065490788e91aae02842208748832b1ebc0ca83e283472414050419587ee000c06d87af0462191490788e91aae0284c0780a9047a07ac00097cf0f6102a6c07874903661ddc3208c650632067c221808d0536282c63d973081431d542f5406f887a1a4c74982a5215501ae2bb80e8801300240f482bc80cb0bdc8a4402984be3442001c00304462e1494080031d5215840018ea900ca0eb421f975d0f5e000c111864507f61ff42ac88e91aae100403283ad244a077401481b50c5e1d342f240658f5e0f8c001812700063aa421d87af0006088c322980707f615743fe80650bae2dcc054806f03fd0196200922507f63aa412281dd087e00a67549391300e0c5407480651ac1000e0148b850052155c001802901420eb40dc87af0c8a1ff430c806b03fe06542eb85851749065621d81950d2502863d783e30346028400187af0c8a019ebae820100cd0286014855707ee00a40d18003014217042eb850d307623a46ab82750e92603c192831905060cc42259717074a2ba2141c283088621ac24742838dfe0a3213ac6df0f5e19143fe806b03fe0eacba291dc83ff14d457640a18f5e09140d181ff0e920d1cc078641088602820ffc7af00060fdc91281dd048a00a40d186450ffa01ac1a380bd889a0c5409f8a4680d70d445bb4029800602f40d1802906920eb430c88f911d223ac4478d5711ca4c643a687b30be601ac58b40bd834600a43d780bd000607fc1d687af2eba08061d683f708860804134d4530f02233c2c5420187ee0eb491281dd0692002418a41ff80520eb43d780bd2eba1ebc05e80290346000c322806787ee0eb491281dd069211343fe980f00ce514c0da862f03fe42542e441ff9a220f2c18f838d055a054a0dad4530a3d019e1fb83ad03d2123a014c1b5087606d40148067037310f43a441b5805230741d181b50372175c36f88d1088647720dcc1b50f5e02f41fb9225000600a40d1824503ba158460e83a30f5e19143fe90fd23c610fc8c88a4705020a6409f814d226647747ba91d90d821b7c36c84db08ca31da0dac029183a))))) (q (q (q (ReplayFast.packedGroup 6 0xec425185d918fe1764318800707620efc2cd81cb038e0a5c040834a81134d2402c93f5078d00169a980070eee067cb95802f004a1e749a480050c6215a42ec8a090c8231fc09184192fda4fec398882d02fa1c141ca871d19ca4cfcb8a832500b215fc25280c7011100be3ce8007000a18c42b485d914124d4c3bb8641033e00bcb9580a10c8a31fc09184192fda1cc4416817d0e0a0e5438e933f2e2a0c94055857f094a14c4063d74102ad00be9a480a1005e2e72050d34927f60f1a017d349005e4f6c05081c70f824d2a017c79d26a6067c014802f07620e649a480050ad217645049353083219143ce8b731722172c0638b6303e22b7cbfd87690c2e1d14ba293030a5d031e322897f07aa3084c0d852f115204949708bb50a7a5a52017d349000a4d4c3bb819f07ce1494017934b038e02845c883e9124e2d8a050c3b116e618c42cd8ea9170a2d8c199825701020d2c818402f8eee0f9c292802e813b18c43ac850508da1ac204dc9f513d2262c4ec8059280626b2044c3c707aa2fcc2c98cd880db01644c540298d0619c4a8f400d804a2682003c0050c6201b4003809d0142031c1d886750cf209ec2b485d9033e50ec33496b10696026c00680290111031e04e840b018d028604e819f075e0fdc0c7409d80da067c1ed83af013a05f41ff890a813b0ebc0cf9375086e063a003c0a1013a001c1a5806c81430274003806d0ef219d4002819f0bb20ebc07b84370142272c2f8952881ef0ebc063c19f031d028621b98b72a51027603687790cea067c1d88277022a0e4c04e8437316e4dd204ec02d0cea0ec43bc819f04ee0e4c9f497bd02060452034cea906b5001e0368345000d00a60a2814127a1001e318819f0cf219dc03686750cd200142b48347000e1f049a5870502fa4fe41ed827b00d2072c0a640078dbe18c40cf806d0ef200142ec8569000e1b1436185bf005200349a587c701ed00a60cf85d911be00360a688ef1b9d001e063800726961f1c00285d90c62237c33c867700da1224093813501be1324284400789461de4a25802d0c62166c0cf86790cee01b42b4800502fa031c2d984890d92009c0a6973f01421eec3e385832416380404e800d000e00a417b823a814305f40cf87790cd200142ec86310e0a02849fc414d8ef219d41ca839307865ef209ac02719460f6a093c14f02a24f2a07bc6011b9e05440a28508814319e433b86310ad216fc244802709920284a4292bb07b502863e687a307b501b62ec8569033e18c405083af0762166c07b95a1064601b49a581cb115a128a036c19f0ad2176407b87c101420ebcad083230c620ec42cd84a3115a074403640f78c6202841d8859b0d661ebc09387c10f8e03dc09a86bb1cae38846f88df71cb21a5437282fb05021c1c227928e826b395c7108df11bee394434482fb1ade35740e88dce81ef1b1436080f6824f18c405083b10b364d2c47781cb024e1f0c6e741278d6609ec6cd8d9f1a9a372472086991add028613d802d0bb2067c3bc8675000a0e541c983c32f7a4d2c0ef93750f8e10c409386430c025b0412085d90c62026c0a680a0824f1de40cf83950cea0e4c1e197bd26961eec3e085d90c62161c2b48673000a50ecad08e9d11be13bc3188569112e34a415e81348207105c06640f78b66031e3bc86ca813b17642b4819f090a1bec3bc86790cee50ec2df861111be12240619386805f1e74091400d98c60e6c60e8b8316fa2e245bd86170a7e0e9a002c17f0c62067c04e83af07b600341d885d9264e004c00240299cda3cbc14f8f86801b05fc9a587450c62067c04e83b1075e0e642ec96092bd62dbc62387c10f8e00a431f86410c7a0e6c0178b7d17122e0c30b876b2b2d001631885d90b0e012c5b78c4708a24d2c3e387c118e6102c4cc87a3112e00b40cf85690dba003430683d1079a265434286fd0e56156c2998385000a250c69c8c1c801b18c45b78c47001e00342ec858708a231cc4cc87a3033e15a444d80c70d0a31c4265837f2a85031e339848509a102262ec858708a2328c0cf8569020201a446f81a92576009c17380c7099e18042ed40698202102c0cf80f7004e5b0c13c8069091230342dc83cd072d01beac4986c80cf5b4c6f840299be25b346c1400982f23ef2001c00300ce00a41d7839900124d24037810300b2186c04495cf190a2f4a081cb8500df002401483af075a4d240378b730206002401483af075a4d2403791230d260cd45334103801200a41d783ad26921dcc037c01b08d618c4214843b00b2410c12b806f190a1382037c05909be1312014c029006a00a403781050205042e9c5906882130ffc093410587fe0d0c09341038052040c9a48009170a2f6c64a940318bd040e0858229045a0414014806f0802069c08a92250446190c00489a51722299c3cd827106860e543b585a10b5e239c76687d30e3a51641948109042a040c9398db90cd6226ca5c8726821701bc004810a824f006c226410b8802574c0cb41058b3e00a2037c06f2246088c0148b85134a299c2d088eb020a2ba400d8236820b4c64472912314ce26945b98401244a06ac509859903162e943a2816f006a48dc2b180530e5102261b88af080df00a49a48009006a01bc0828089185610cc00d8c1d07462e245bc873516ad0226322808924ee4a6c6d184c30952) (q (ReplayFast.packedGroup 6 0x8c411b84430902040c082805d0452080c122820f079608c411b8443261a3ed41af9032848b041402e8229040608c411b8443047b123c081423782060b8c986838907961fdc1b4811684070414081843b087a01fc02e8103020a08a421e82e3261a10ec1e58202846308a402e81050206021410790fd088640d2116d6f5041f0f2c1074229868e0414074814e84470f2c301421783b20ea428e405d8206088c10b81ef00ba04141f1801d00360d6c93f87410f9a18c45ef8229022e0dbcb1f4223842e07bc02e810502060f8c00e801b06b649fc3a087cd0c622f7c11182298872432a111c7f7020508661b6963e842f07bc02e82df0cf60074c58421586d60dbc80641ef820a053a0bcc179020502b60568fca83bb077486640ad9fae0bdc779405d820a040c02e80ad02f305e410441dda2260bdc79641959ba637a41788dd6815b041402e80ad2cb2040c8d880852dee0d843fb896f2c7d02b608184390876123a02ec05d015a06540f781dc8407589c82181ff86c62f447fe41ef887610e408281031c820f8c05c82df24e603a400e81ef224607f20f7c89b2ba90776056843903fd0656056843b087204140ee8102815b040c08280ad041e0c1c182843f24e600b40f740ad815a0c1c182843f24e60d1c0ca40ad815a0f8c061c103003618e2056c05d24e604140818433085a10bc21883e30f921eec1078215015a030c00e80b9080a07f46cc86f88187040c5a482031fb502b6081842d085e083c939913d015a08040614215a4e637546eb90890187184406184053101083e10a913d041e085c17f82191e9d085e8c0835d2319083e17c820e842b0f04844420386be252a100cdd5146a35a20ffc105020610ec24041f185f20bfc8d38365230106f60de84e506ca0bec7a641bd9f120bec7ac41ab88822afa0cac02d2eda1b3c0ca903880bb49cc082802d02060f8c00d803500ba18c43e68db9017e06ac21c830703dd01760de913d020a040c1f1801b006a07c402e842d01cb329414383bd01ca3dcc1b28f2483e306f47e783e305d61bdc01a9273005a10e418281ef868e5db436781951c1107b6874910b06c243d202ec05d030906f61f18103003604147558439037a095c7ed89712c4d06f61f18eab087200d4081801b037a18c43e681dd8c1636e20dec3e31d564d2421c80350206006c01683ad035636e43e685ff075e49bc23d41ab8c16040a082c015001a00b4081871720b2006c3de87cb0f8e00d400181050de25984c3c92732f6a1c549a48b6d001e41f4933846301b63f3c75583ad075e07740bb81ed1b162e0495841058e2e00d408187c7003604141d781a9157e1c5c01a8105075e06a43e38103003656cc82c81aa83535efcb29959e820b040c38b801b0e9204140d480030206416401681bd03db095c0f4c5dd189d077601685e2837b06f421c81052c3a1c5c01a81030f8e1f2c505898517be2094bc480da837b041438b803502061f1c00d87a503734b4cc9341abaf7a432a082c3ad0e2e00d408281028353000c38b90592b664d2401a8103003600b40308b8f0802574c1ad9096834706f454c40d181a2645a0cbc34312b50346068834e832b06542f085370a7a34620cacd2b086a150c687418ba2320bf4798409ba2823d0a036d1272332281c8d04029a2c6478c17b8f7480470bcc87e400d803e0034011802912da0e944c580592b9e26b2014c01f001a008c036800d003e26b40c589f10046262cabd88f913ca23a443381930e8a00a404d4193b11a4d2a04dc00d003e008c32289f50136262c47c88eb11ca172caa98399081648920c5c01f001a008c0c5939513e9062e4c5957b005227920bad06920860bcc78e414d833e0e5a093d043210a0d9485840f78f862afa011c02d004501d64b8896a8047167400fc0150cfe008c03a843d0026007c3388683086609f203ac127085a10e407b83d90206094412682bd1ef63a94481814d02ea43848a4836505ea01d48d5417584a209348b3802d049a008c00f83dd05da0ee43de84f11bde37c44ee89870c2201640fe414d84a2093412990f122ae0bb48c2412781ee00d41ec81030046007c1278127089a10044d381fd0299049e00a86830cfe008c009801f0ce2049a0a6c251049a007c19c96d9091e091c4814127885e09f207bc0f7244a0ebc21d802d07c6000c7548979133628bc96d89b281af067c4164019a322458c17891e2802f005400b801880770b5cab682ce802b049c0018015024e064c51540218482180a00ac1270042000c08180150cfa19bc38c9657005a28cc4ce8a0d0e06035c7c58441087a0f8c0ba8f571ede5f4413283cb050d00860c5803b08a2005433e80210cde18bc0a680e30e2615320a6c18b0cfa19bc317814c829f040c0a78441087e187a0c9cb33031700b409389a508d628aa0bfc4dd1a2505f608b91b106ce58fa0a7c103029e12020bac67d0cde595c38c817482f310fc30141758206005433782650411053e2218314829b1c4ca9e4135a1a2437c1b38fcc824f269401289ee824b131c9548502824762548214103805a2e140128c630006323a07bc3f907c5031e1fe83e2815752cc28840a185ce33d2044c8a11152230c9709696805300143bb819f0a4a103c1ef4005a6a6067c3ce8029000902066688025175500169a9802f000a00949a4808917e6) (ReplayFast.packedGroup 6 0x25c12f823c812f02e489194af012d03b6076803508720f642178220811b10e401a810300360f6493b929b032e58749468da30986023428984e303fe036c17b894702f605dc1ce8ad681db0f6408180ed24ee5874130927909864a6c4ad85130cda004406d835b03fa08bc116820315260d9c177879e81db0f6401a80ed02061204202813281db00d407640a183e206f200ac01501410c7600a8462863700542394315802a11da187c0150915024e00a809285cf005460642e3802a31c216dc0150edd0b3e00a85f48597005422442ad802a288a14fc0150a4d0a7600a985c85070054929423b802a4aea07ac01501e908ce00a86d283330054a07414f802a4d32063c015242101f600a8684804f0054013403ba79a506417a823a803f007c1d9809906922c84138803a80e758fc04283612361007e1d7801f0466040c1a3810880c71f1c0a7401f80c6017400a801f0fc208cc0818199068e002c240406380c601cc235806080e7018c03e8b75005a01cc5b84063868e08cc06387e10016018c63240c7818e113203ec34700f9041e2a2972e80fb0ebc1ff827f0fc20a0c08380c3001608cc226806387c600b408187fd0006603c031807d06321d7cb1f428384fe4d7436f4279850609e214dc181030a013c830429997da00945ae42978c06040a14ac87319c90026004829506d20c3a14ad09106de40d2136c295111209b214acfbb1f7a0d747da400980123f1a146c02d004a0a046138c25081a308a140c02d004a0a0461340f981f238fa144c00b07c90a0601285172ae62f220fcc1eb1bba38e41b28e2283d707ac8868dea83d70d741b58e2c83c738fc6f8835d1c6503e66f8836b1cb901f601698048017002c01683e30ffa01f435487130dd6603a03ec00b01f201f4221831d020503e607c83e28307060c7b983651eb9060e1ae836b1ec503e6005802d0ffa603c005843303d501f6005843300ba00b428084f100fa61e432e83d301f21ff432095210306184207cc5af0b6a4bba03ed5e30016110c134807d291e03e408181e3206241b41e483691ff5078e08181e305da07e41e4916083f30bb41b483c91fd5078e08190351f6a0db45eb40f9801600b407c81b30ff903e600a83e318f6011caf1805d0a02002c2218269001a0a040f1407d826e57ec00a86ed00ba14040058443026e09a4af1807d07c6003414080f9008e31ec0f1d64725de005c95d40f9abc613fc07c80db024a4bbc1e68eaa824b385ca148d8e80fb0f8caf1805d09fe002c22182690206078c140807d0ad200f463d80db05da116a03ec0150dda017428084ff09f20034092920b079a07e4144804700fa591a144d5e31d550a06b6c810283c704dcafd400b826e57ec02e828100160f8c0f18abf21960f341e783cb18f6383c97741e387c60a041348103057a06c61e58abe80170174140810304d20b6c15e84ff09e213e428083e30506011c63d82890b9e4bc4b3181810b4a169c2d481670016078cbbc844d1ac214a40d84289ac360614827823318d50a0e08182db057a2a0406d872d05da445c88285731fb50a06134813700ba040ca2992972bc65efc07c827d81b61cb413c82ef1f1e3dfc2b98f0284f345dc7f6857322d5042e085907884ef00f470f82ef1b0109a62208263805a000c3a485d2841f445c1798f8e823f110421f833102063c7482182f3023d06de7c3911105e645c207cc62f2bf61632076ca0b0205037622280dc81d7210c13a82f105ee32ba02ec0eb005a017407c4079878a000202ec0eb020601e402e80ed048a01341ec9749000106360c6906c81db083c02e810328a603b413180db003601e40db420f841e03aa131c0ed01d60174a29802d0a2603e2123c367212107f60fe879f013615cc3ed41fd85e20bdc50740ed80ba4a6c1a1801500f201742c8857b001e4a6c00680111bfa040c07580ed04c61eec3e4801b04d2010c84a802d04ee49cc17582470dee1134202831b03fa054c36789611b6d09de03c8103000203aa129c25304ea0d7c1dd8fe084eb1c8c79e42538a460bc417b835f1e9903b603c805d01d609a494d90950b2215ec02182750206094c1a180ed035e093a13ac10300360f8a134c0eb005a0f6407c42538206424c21c907905fa3c72127ce6d05fa3b12123c3ad253509167e7889713f508c61188842846f210c116835f040507fe0ff8237235e0d9c8f0423783fe0db41af91c4846308b41b091a71f120bbc8b9422da3023d84177915281d701e408290af087a423c081801b07c6110403c805d020a03ac84a85911a223f141e5835f210103ae081801b07c6110403c8105215a0db41b08fc5210203ac1e58d1084530c5c0a940eb80ba0134ab684c30206006c219843d088201e4a29802d01d258a4a4580eb261a0264b8084d50ab60cb439887fc83df40a41af91c680f30174082843b006a110c1148e8923c60f8c03c90290b2255b40f7407982060db41af9207238e42541e580791f1508a601a820f805a03e20e6c10305ee0bf40e691488407148c7f441ffa04e40141b0900c83df481c3bf920080bb0414016805d07b208a40f781ff01f3000c07c41ff8206080c0ff843d045907fe17191a905da45d41e5913d03fe589a101d0f9087a44520f7c20304520414081839903de03a4119848f227a1b9c0ec42038452017408281030406))) (q (ReplayFast.packedGroup 6 0x27ec05c93030b9e0dcc8d840d18732040c05a8b4901ee0a22057c28f060242d200bc39903d63aac08180170306037c06880df073207ac7558103002e07d405a8149073202bc0d583e4815f134c74c8fa10732060c08880af005a18cc196832f07b60d2c86083d3078a0f44180830704fe272408990b521da633c0788203042e03620a4c39903d63aac0818017016a068c5a4987909d2521414440df873207ac7558103002e07d405a80df1692054c0a4828788862afa0a4c39901ee0f9206fc1512065005e00682870292051c00b80df227a4c348d8834f803e34ea06fc14901be13dc27584f9059e46c40b2861106930f4c6dc4287a95e03a47e789fb09ea173a0fac39903ea258c098952483eb0e641a48ca5020607d405f8287062e5ed41e2838c8693040c18281f5873207d409e834912c654921a4c399065e43021a3c43f206507d61cc81a32362258c27c948a816b040c1ae836b073207ac0fa8963016a329417d82ed238a4554a2b98790cba0f4c97740b586ba0dac05a843f210502d61b5835d07323aac0fa8963016a3ea40f583e507b61e8c1998a2705ea0ce48aa87c501720f4489e830704ce03b430884eb239246ec765854723790ce63e693af066b18c45ef433387320cba0fac35d06d60e640c181f505fe460c19791c486470c8c1b5835d1c5d0c8e6f683611bb5060e0c18322865f03dc1f2832d887e0cb41b5835d21050cb621f832d06c240ca196c43f20810be671d83651bbd07d617c8182831306240b981f4865300b4012802f16c22b5475982d086473c8c1b08f2c85473a841518e9a863b07141214295852a29b209ac135063a3fbc1b28ffa863b0d8c5c642eb8f8e1f0c03a42dba19e3fb41b7917680d30de4ae98068843f0df44bd8379043d0b4e8708ffd06de46aa146c28d052d0b2e3b68fdf1f8d0a5e5aa802f16d50a560178a7e83f311140fc40cfa122033c83d428189560a0213dce331be20d9472e4279859604ea137d0a521160dac81c426d805a5b12060c0c12bd909ae0e38126845b1ddc1cb407580ea43c411691ca847b0a943804235a55e04ea117cac1208508b61b79008845700945334221829e603210bd5730a2d08460168295005e02a45fd8539180908360168bff005e3342103cd991b0a0d8c6d541fd868607f2101c02d14ee00bc55541fd868a040c00083db07960c1c2af802d301e200c09141f596c604ce0178b9c80e345748ed82f71ed900be038802f2faa0622017c071076e107c1ef813300e20fa4012839f1dbe04ec0178bb883e3366c6d382f91acd07a61b6810c837b4b249574191b01e1ddc0de8dc480e304cc09d819103d201c49ed841f005a2014081800503e222a4970920f0b7907c601293a716e5064603884cd00e20ec40f4820b083e00340168803073e424c04982408233483c76b93a680e300b40548189083e00b410881030322107c0388a290c422284454926b25c2577cb4a85e7041a04641ea41e9804a2e420e0c02d138906f60cf96b883771e7c8d382f71eb106e689d822d05ee3d320cccf651e060d9c7c741939ffa46141b391aa8313034c11a413b819a034e0018132819b04ec5ce80610276033467593950311033609d8b9d019a2cc403080d315162fca066c13b173a01840c4813b0ed6064c3a28b9d0c8a034c2e58bf32cce55ec47488eb19be219c472878530326234066419382762e740cc861b01a62fccb09957b11d2337c433819283330b4c09dc18903320f5409d802507d60fb45c893c316c504ee099813b031106661cf813303120664a6c97530205066601283ed16c61684a408102832f2ee40128cde83131c846764133805a02a6054813303e902a60998d3f0e9a02a465c83c7003e2b240998d3f02060e3c5de417ba95e31ec7e7862f241502a61e38103003e02a42e94133878e13045de41098fba200a083c107021200b40998c1100062fca099c05900c201643ca83c68213041c5ce8b6300060b6c5de4107804a041c5e18b630212107c08fc02d1009042601287f5177a107c1cf802f1772640c1ea920f11e222ac01281c10855041e083802516c60094c0093151721041e3e78025083e2d8c115880281db05040dd40b788be025ec8a88ae80c749dcb0e825f020d012e03180350206006c1ec804b003e025c3a4800302060184821825709cd012e1ec803500c6025c081801b0e92000c025802d011a0ebc2a0820703d1025e081961d04be256c688408d806a04240814063816e023404b84390206006c0318abe816f02dc39e8675011a025c21c842f006a040c00d83d901da147418081b9052d03b605b873d0cf6023404b8439006a0f6400489fb05d6047a05bc08d012e10e401a83d902060d6cbde816900121f1c3dd87c90c0649cc74e85b52e75023604b83d904c249e42f6808c812f0d1c12f8439006a0f648278097008e002493f826c813b000481e4097801a413c2c780270176012c1ec80b700ba0cbc12f8439006a025c3de87c709fe2db483081890011025e006904f0b1e009c1ec885900ba0cbc12f8439085e00d4081801b012e27ec2dd800104d640f204bc25f001a085c28e961b04f60c342ec809d03321f34ad2875700f9012e01a840507b209bc09983d9006a03b404b912301d20cbc006831d008e012c12f810300361f1c540827901b504ce1ec803501da) (q (ReplayFast.packedGroup 6 0xc03dc02d0f9e0184532405180a2027a02fc3450485014602f842300f65874354826500a210fc3b1856901164a4c1fa837680f75efc02fc5690ade023c03d805f028615a404592930ada15bc2d785b1020604dcc5882e7007a0e5417b82a91af6357c94d85731afd01ee02f81430ad2022c949856f0b5e16c404881db24fe4a74b71405f828601ec71a8e2900be0d842c88e5280f7061c03d82a9060200f408184c325360bdc11b407b828601ea0c3cc7b009215a40459293026e15ec0ed4137828600b412f93f303fa04dc21f8eee8287050c15d825e82870aec2b4808b25261824302856d0b6217e4b0e850b02064a6c9f9843909864a340a1824d03d60bdc01e97f5078a0c140c3822509ba344c14c820d005e55cc5cb41eb8c12181c30285f91af608dc0f58d7d06f607b2126c56901164a4c72381af1ab6076c727837b093237d41498c2e8287130c2b6856f06b6256c0d7823705ee00f2045d4530115027e2b485bc8117027c0a180910116010c081857b2b3e03640a4c149058a09346af836d1afd0abebf688028117168c2d684b9096a024404f808b055d0b9e1e18444855f1a8c2d785b104ca4a3415784af00ba5b8c1ed42c58292364c1b68e52849b1bfc17e81491b1e0db470d42379abe35fc1b38d70835f364c72983671c51061e7248d9106ce389a0a1c5ad0b464fccc5c84b8813f16b42d1809f257e12e204fc08b0b5a168c16284b3028603a2045c24d0ad215bc2d685a3035e15542a98103046e0124af1909504be555435184b901164fcc04f8027030e02e401e82e701b6090c10342e783b60bc40924237820606bc2a9824d0c0a15b42d685f90b46142cacf97bf2c3a010c25c98b9095e08cc386800b252e201413b41af8b5a168c25a82c5096501462b4825d00a201340d780db046e15a49f141af809a014402482e71aca352c6da81af05760aac1618da51b3a36ec196c11b14dd0c7620a813a835f15a46a58daf1b0a06bc1ed8589004a00bc7548ad485cf0244b9c4207840e578c17342079b3231ec1ed83e5040e36141e5836f0002371c3e38dc085cf157c0008dc085cb37bc6f8861085471dfc88842a1a1c6376c00b428f9e363c141b28f0c85130eb40254287a69204ea139c6a52bf654ac977978a84a7126447e8031326908f62b7816509d908de6da8d850ae6371a10ed02d051e39fa104c1b32fd9080e10e927c8347068c1514191881e064200ac251002907de349971683470cc411e40fb81f609ca055c2090205006e00d81028027003c0098011015504565d9853b17450336905956a81871ba405982e4810f46fc76491b92302470c2128fa680bf38a41af8d9280a7030c02f8399212a4a6c2bd859100a65e3c3af825907ca0f8c043871108de0fdcbd4408787ca0e64007823715664eea029c0c300be0e6484a85910f8e014c0fb823680a71f243e087bb0f8e030c02f83990af64a6c01685910d5a093439e927112f60f0c9328569010e014c2d285ab16da045403e82e7099614cc86240c380be42542c886ad0dfe080c12981a324e20e1c1c580c307ca1f04a5e80cc8187080c0d186ad0dfe017c2c8909504a60e1c1cc80c32f1d080e02f81f78af6003c408839925364eec1e283ff07b5068e37f805f073242542c886ad04a61cf493883c30a1a183c0439264823b3d941af8f0280bf060c02f83e481ab12f443888e30d6e1a34922406d9d82466489391a100da0354537405f8f82047484a857b00864a6c02f82ab058607dc8d48203212a15ec021929b023a017c15582c30f8207dca2991a503464672127cff51fba20847fb4203a12a15ec021929b023a017c15582c30f823b140fbc1f7049e3ba20fbd45303ee3e2c08d9139240229bc8fa41f785fa3e1c7bf82fd03eb208479c41ed904235b20f5cd471a9218420d5c8b108bd068e410912a83173d2c1788f8a8307017c21d9095087a04740abcf1d215e0bf483c405f8306017c2219095023a055a0c1d2ed00bd055e0c6908e80bf425408e805e829335cc7098e34826f168c2cb4121a3be10947d5411d8f8e04dcbb8409b85e2062c04d8f451042398a07bc2411a21037e0fb83da81b30b046d140d1866a339a05fc17b01d102be555805914c1005e05a83991d56040c00b80af017e036409f9032817f052405f80af002e040c05a802d07323aac0f581a3169203441e2838d20660c5c2e38f8281a361e406883e0817f0e6405a8017017e3aaa068d273290902fe0e29032815f02d41a380b5002e02bc0a59032815f005c05a83991d5640cc02dc02d0639005e05a80bf068e02bc05f8399016a005c0f68e9902063aac1f283db0f460344199817b21d643040c1830506020c1c7d090b500b643b2068c39901d2060c08e819d073e2982057c0bf016a0d1c05f80b5020602bc19990c1028a40ca057c0bf016a3a641a280af094502fe1cc80b5002e07b474c810321de3aac0f58ca50542048406880bf12c603dc87591b1227a05241f283db0f460f141e8834d21ca439c21080df13f9052605a903307320a1a07bc0f7069e4c3207bc2a109a613fc87386970062125c22e88b7104633dc7d08d61206502fe1cc81ed1d32329409082a103462d240ab8317017e0c7c85a97b521da015cb4f83c510da439443e84210681037e97c85e881a30e640818eab01a20366a5780e91f9e) (ReplayFast.packedGroup 6 0x1a8c11f81f5306e00240c286a10d3a083c08183e507b6000483083c5060e16a4084413d856a1b7a07ec13d319e159428d80fc841f42b41b5903c839b034c0fa86a30d3e00b411f983704de08440e6880283eb00b4069823f0d3e1a8c336866b001a08cc40283b5275a061400441ed83da40d482d8f97211e41241428e8683db07b41b590671f363a44856828520a507b67c8902d043a0b7481741a5873206941b683612005062e1988ec70426062c7c5805328a63e3c10781ed1efe099433686a32fea3e1c7b283611eea036415581f51cd9084e19882fd05de45d4029920704260134ba7808e84270bf4a2991f50662014c90382ef22ea099493c866d0d465fd490091c706c2478c06c82ab1dd20cb489c41ed809a07b2107d279098607b6ba78198815302a41ea8531004a33644798bf283a70bc486441cd836660ca0d8c3e50886098c1f24037836a0f941f1843b088606c401b418386d60d84150403787ca110c21d81b5030600dcb1f808506d61fda0dac03703060f940f681d3036a110c21d805303990836106836d06be460a106cffb06c23fba105c1bb06da08162918fe0839b0f8c06d81cd240d06d60f6945303060f9402e8545088610c40da85a90fda04ea0f6c3e5088601741f1820503d9036e3a880da836b18bc0da420582765f3cbbc862f0b5206d20f6d55507ca097c221803700a61a8c1f1843b0306053c10281ed240d08162af8319027e0b5a0f6c05323560bc48bb41d3806e060c1f281d30886062c7ad41db908608c465782f1142209d20e9c3e5088610ec01b805307c60f2c7c78f7506c23d920cec19d1ec60d7c7b9419d86da0d9c7ae4187830e0d9c1278e72830f45f48908eb9104245fa04dd1a71ff20d9c8c04097a8a6014c04b809b0a460bc45498f7d1f120db442180d91cd60dec79b828b01aa0afc7c2409b80a6025ca298f470f3e3bd41b3836d1e7a210c06c8187251a0dec04d418785860aac04d409785de0bf404b418387ca060621d800a82e71844172836f1b29027e04f808a82e300b41f2823f000a03dc0948b9c81ef00b45f88b592af60b4204bd173012e3fa4261956d22da5d2ca29916901b203dc75a4097a8a645a41b6836722be454c06c8eb501ee4a348b6837b1b52025c88e40f784fe0b0c155916d01aa447204ecf4905ea3e22010c3e507b61e8c016864101ee0d2c15d8171004202fc0b9824103fa0274856417387b6104c016875306261ddc3ee402181ee0d2c15d802d0042037c1d8818082e303dc1f287c102e103de1f283db01ee1f049ed40f78c820f941ed87a3005a03dc0b98241091e081cc5d956a82e70f941ed87a301ee03a49d7820b01be041c0c040f787b600b407b80df030205cc9ed4181805a090c12d4173805a03dc1058106813b000404e860306de02fc7e2417186960ec4016824300fd038e1a280e282cb0a0c11640b786561f94193401d803a1eec3e08234808b0a2400e4007800e3f3c0b281c7262a011400e81030b221f043e3817118f6011c5ef94af1a0201fc26987c10f8e0f6408187bb078a05cc1838301068a519c24980b705020a5a0b9c1731226056c18f9467027505ce72b8e2105f637c20b8c7c10f8e187c0814007801a00743e087590eae05940e381030f8e001c03e82e900fd059600e81030b221f043e387c907b200b400681850ad21d643ab83b5081609c40b292e502e2037c4e2417184da187a0b2c16502c6059c1cb89950b6a0b8a022c01d0f7600340e58d77030a058c0b387590eae0114174899500f905360588180803b09641cc8321003a0f94081843b0872060c240401d829a4b94827814d008e598c972825906421d7c2c085692a660cf4081859107ca007421e843b087215341f283e30642123c72083d3029e518c928414faefa04ea0a6c3af07c901160b2804482871e8c71b8e3521f21f043e291e1042a0d948d783cb02ce0f345f0826701a2586c2e792e4826f083c8bb40f1a4521fb4375814e8197010c60440b784ae02da063c25105d20882061c3cb07b502de88890bd05263a8a057c0dd1a29027e0cc82f7240e023e8e383672051022e8ab8fed06ce45da03dca931dfd01de0a683b480e34b243f74055805a03a41f283db048228dc9ac400380062ac40128a6a806f10fc1f2401197c201c4421801127e61932008c07b0116210c5f080310932023c00882f7006e446c45b82a91046130c7f2830b1f4a044402a81d302e601da008cf351e7e0aa494d84c304c249e47b98efb0cda00441b38da906163d74457830d1dda0d6c9458f71076e030a047c07b1042022e5f0808b05ee514c8ad408b97c2514c7b4407b90862f848af8f6f04924fcca29864d23a61264346807b23c24a6c2c8827f055240348988057097a21a406588b102e2117a03dd45323a61d1403d84c304c249e480681ff0cda00446d4835b115e0edc436928b097a44c4185830d1f56030c8ef407b855244c43a880b6800701ec045808f000600b41218ea901e200bc5278a8b14c1023e045807b0456023c04f80590c360034016800301e2090455781e72ae6040c5638007112e266447c88e910ce22ec102816f019206749a580c70f82187a04fc07b0f5e000c1f2408f845601ec0018a608117022c148808b011e00b4c0080ae811f022c109808f300229ca047c79b00f600bc2e28a608117)))) (q (q (ReplayFast.packedGroup 6 0x40cc15882c70e6e40b473f86b700ae0c141838f91207e04443728959040503563e1848102be00143e087c50f721f0c018813302aa514c261827f02c24a6478a8f1b1e1a3c441b0818d01b20aac72f80d51e0d0586000803082bf00143e087c50f721f0c018813302aa057c00084c304fe514c17e929920d641dc839906f06c2063406c82ab1d0a0354823415f8f8612020aac15509020bf4000929903ca41dc1b3906a82ab050c00092991e363c341b38ef082873cb46b5820102d63bcc1b380af1e4504ce00d803105f60bd412a87c30f721f0401681330942318418382ae82670f6c1e584a082370c04114410d879a0f6a073c0e7021a47141b19026821b0dbc1b2900481cf444c7eb836721d502d63e187c11caa006c1ed8143016a060c88940c3acc61c1468040318062006c3e187b90f8a1f048568dc31b8240f41b783651f8a420406186032416092c03d831107b615f496e40c38036030a03dc24b0e0a4b9a018c7c30f721f143e0800528a601ec13f90a7215a370c6e0909b0266423c15d82c105563a3c828810d009200c408780e709a6281a086ce8f1e2e043408d4133a15a514c1b683611f8a4204026816711c1046e24c802b0ea206ac40e40318062126419d407b80361f0c002811b00f6429a08dc25f1b46043c1a5810da0ea3c5c08d8e8e80f705dc12f8da309861f0c3e0800500f60f2c086837b0265043600881e9215901ee0bb825f1b46130ca29801b0f861f0403d815502be07fc537905107064c5c086809b012e0a9418b886b052904363e1905106021f0c3e0816109861f0c086417780360f6a0b0d0ad06ce42020afd1f3202e0d9c8dc41559dce39e41b38ec88267000430185fb214e3c5c8289453325a0b82097c02f15aa05dc16840af879649cc057412980960f8a083c14500fd03ee18d813a816f078c72b8df107964daa04ec1dd013a0bcc17f917280fb04040aa400fa1ae440c17890c6801305dc0cb40058206034c01688050f8a200c0d996b107ea041c004800f000a00341ed83cb079a0f0c0108129301e1aec0b086f305920ae403e80b701f602ac1ac82cf293104a61ed83cb00420f0c01685af0ada1f740b082c9076202ac247823f025a07b2037c21703ce01ba02cc02d025d002608380090e7a21d2004c0d3005a20143dc80d3000a00b409480d3001e0164083802d03420024401813302be616a004c0052c0e00220b4c643033900260078059020e5ef400480d3000a00b412086d70d762024401413382d2177c0fa405980b204cc0d0c00f03f2041c0698005005a200c36c81610dbe1d6c35f88092f7a4d1c0e641338f72034c002802d02531a6c622880280b301643e287c3020e003c069802d0252040c1e583c306a6050c0428be1056a05147db96e30a1a06840fe412981a60f6a02cc107001e034c09480590412082c09984ab03990826104820b8132270202cc129020e003c069802d099a04cc1cf8209039a0164597420982ce35dc4e04129820e034c002877d033e04a40b086df0eb6603cbde8574820f08243e0802d01a6041c40140c79862031a00ad8ed01620052104c0d3023d05a62ef85d70309035e06b808482bf05a40af819f053507d601682430011069e0068963053d06860cf8408833b00b41208dc91b360dac6d8415f834e067c0e6413d8342066c2044133873e0e9456e412f97422e64bb08b9a8253034c0168802820f00343dc800526160a72007c10301a6001415f98b907ca55b4132955500a61f0c00780fd102202a60ff80a905fa083461940fd80a6210c04b820a81af086408b40a9833a251a034c32301ad00160698004803f007c0c24005800a03f4350869f00d2009405480cf825203da034c6a302661a7c0028eab01fa19b42558933083606cca55832503d9001607e813300d21a7c34e86a30cda00b40028107047e04bc00bc0cf030641041ae8323002d041e0d384ab299e1ddc09e400581fa00b44018805000a04a408340fd81fa2e74017813300d21a8434f869d0d4619b40168803100a3edc0af818520c216ac09e94cf16c5057e0d9869f0d4619b475581cd034e616c0af41eda722101a0e6c02d047e00220afc54b034e532c20d835b09b2485a09ed7bd25ce2c4405541338d9a0e6421e8133125e03f4099843d07321b341da82b9125e00b421e8fb710060e643a898391236248c44792e104121f949078b9b0ae200b49078329177e069c25d8374826710f403486a10d3e1a74351866d005a200c40281090f8a0ed415c8419032e1634978821b025f5ef41e592e7015504260168803100a00140cb40fd8266041a06bc2f91c4902a6016858d0a2618bc02e880480d31a7c07e86a101a600b440287c50e0a200c0d981090d3a1a8c7db819f01ae0b24c1b812f00d20c241164069836652ac38e866d005a60cc09e93d300d202a209ec1b3166e0f6c9c88171004a00bc5b1412f805a034c40181b31f6e19b40e3830900ee5ef412582230205035e0d980d68213034c0168419100503f607e80d302121df4069802d12ee200a084c15f01fa034c350869f0d3a1a8c016810307ca0f6c0848eab030a28e4830410987b600b41e5939117c204bc3e840fd81a61a8434f869d0d4619b4016823f03ea60dc0048185039a042406781672f7a4b9c1e58d77076e2f8407e813d03d9042601680d30d3e) (q (ReplayFast.packedGroup 6 0x6e000822e802f00041a598c505a500562ff926c80271f2c954401193f6173c7e7400f87965ed2000c0d30001002607a80091f8e0d7c841400986c20db47dd400584be425415d81fd03fd0006000811e80070094067400182060054008800100361f0c3dc87c50f8200141ed8017001202ac019800302fa011c1368d612721000e3e087c50f721f0c00d8011002a00140008017001200ccb1f80ab07b604341e1803d022e0dbc02c934b004e07441b780ab005a003c2b9800304820b440a3802f096e2e6466e8cc7042e14fc06a9108800707541cc802d0a42089c0779525004201540748003002612ac9b08b99176e04545d980892ea5016600a80110f86002400080ab00360f6c016823f1c96090a01ec1c725cd00ceb1f80ab01ae01cc042810d00f60dac013c19504cd002600d8015002200043e187b90f8a1f040029453001201340618033007a01640e3802680b30f6c4c481671df100f6016826d047e009e44b8159004e08c2019c0090f821f14a29801b07b6013412280c3098600143e180010022005400b87b9005a52bc188807b1ac2051c09f93610a060f5c01e84b70c0209b411f82d7034e072499f87e302750026a2980050f821f143e1801b0002004400a80170f72003401685130012097c0248d61007a090411f813f053e00cc0ef801b2eba0f6a02bc3c32d4500f602483db001a190c06f920b063a0c3a019c01b005a00041d8823e8013514c098809701fa03641bd8033119a0bdc8a0911922863f8475684dd0526015c0048252806701b47ab401780660954048803d012e005c70c403d8122168c1ed802d04be01246b0939104822bdc11f4033807a02acb1f8c7b022e0dbc6f382f11ba90056008801b0f861f0401983db0796005463d80910142080200ac01b000200cc1ed83c5079600443e187b90f8a1f040028059002a130c034c05f038e4eea00ac3db07a20f141e5802d00be07140e380e500d2258c16c8ca501a2038cb23826705f6068c25b80150e0a0a3202fc02d047e02c404c89b080b3006c000803307b60f2c00887c30f8a1f04002802d00b202d413681c700de26c202cc3db078a0f2ca2984c3009a017c0e28427062e0c640438079038e0d8402c4079a34e47fc8f98fb11dce1094902405980b2474a02fc02d029a08fa02cd1db231a07142138ecf062e0c64090403380360f6c019929904aa00443e187c50f82001402f8059002e06ba02cc0330f821f0c008929900be02a41e883c500361ee43e2800d00b2190430880c5018e01e4155825d02c901e60c883b480b300cc3e087c300224a6402f80a928a6144c000801b000a0f441e2929928a60e6406c8061095601640e082270a42000c18b83370136061c8d1919b1d8620848944061805a018402c802f04720d5cbb082d080bf0f441e287c10066514c28980010036003401680b904be01242af8d61061e206c11f40338022006c3e187b90f8a1f04006800507b60f2c1e8813501ce0bec17e8b81169a03740a140118002006c1ed803308aa00143e087c30036000402f803300f21f143dc808300224fcc06f83db005a090c1a58897055210440cd83d702b214340ef40118022037c1ed802d013a0dac0c1836d078602b40b38f83012604e41138225013316ac14d409386960b5408940838c860f6c0168145069602fc0418a1b02261d0c16a408380a2033203cc01b0066037c1ed87b9005a0f1418283072aae200a037c5ab0279017e02f803380de000400d802d0065017e000801b0f8600b402f822707b663ac40183050041017e0378001003600b402f406f8002006c1a5813902ee4e4403c4061804a018403780f680f3000400d802d047e04244018171004a00bc14b8119047100c615d84c2804f03ac00881db06c20bf40dd4001803600041ed40178c0a15a410094530a1602440a480d903d60bf4092817f1c2d0006041801700621f0c3e287c1001a040403c8001079602642409453098613ec026824518b2009c0b18093030a4bc49d685a9014e046c10d409381321f0c00b808302021204261800d012502663e087b90f8600c4041810100020f2c09987c5013204d417e81428133044408080830062006c3e094530a26026405e8589004a04ba04cc0310106040403c8001002e02640a99513063e548409d40998132368a03cc079006104c604b81bb03720d9c1024111b1b6005a080c16100360f1401683072fca200a051c0a3005e2e52071cc7b008e244c27a80c281ab135c0e984b08107006c1ed87c50f7200c409980d500021f0c3e0800d000a0f440418d991b36037613386b1018e04ea041c03100020f443e287b90266035400b801b0f861f04006800528a6555412f96290cd219ac2a680dd18f6038c04182cf02c600c400083c50f720404bf6813a82030c64116873281c7244c320813a81bb012412f80b901c658a4a2983d1078a0374088810102b6244c6e38dab06ce3612088cdad1b0e0d9c6e44101858240641c640f5a0f6091c7de40dd801a0f1407a83d10e8604c408084b702da06241088fc0802f00c43e0801701ba000405c94af2ad60b2a06ec017026600c43dc87c501ab000494c83cb05be366c93980dc802f00c400d80d5002e000494c834b05760c0a00bc01b01aa0d2c09980310f721f143e08005000240ec6cc8d9b20823c1434480af002e) (ReplayFast.packedGroup 6 0x41ed83e501d21e8c0bd801f21960754c058016803f0074b4880e907b60f943d1817b005a090406f8019003e00cc1a583b1003a00640088001005a37e41c485a907865f1c1859390803b007401a81b0803b413c00c8011003a586c2ec89ca8033006482792e5003a0064081904f25ca10fc21d803500724254af1806b01b601ba01cc001012a00ca00ec103000e000403f95e32cde10e402d4019800e000401682430032007408195e300fd00760008dcf000e08bc091897b0206007c03f401993f652ba008c103003200e4008801d00020154021803302820f6c1f280ed01d202dc0fd87a3017662ec319817b05ca0da46ca4043803200e40218141027e016a021c0190072004400e804307ca00fc3e3816880870064008801d0002010a02ac0190072004400e8007000238fc8b190fd05ea0bb48f19191028200fc021d2eb219500fe1f287bd017d006601c801d000e000408193f32bc6006401c81032bc64fcc84a806f06da015401f80392bc64fcc84a8011003a00047fe80432c89015601c81032bc64fcc84a806f06da0d8400880012052471c021c3e502ce644c19c403f8072040caf193f3212a01bc1b683610022001c00082f11fda455c1f281592ec604ea01cc04300aa00740008f751e5e0da41ae8f031eca059c7c18f1c8023007402a80070002040c0088f7500723cbc0bc836b06ba3e3c6aa87c72bf900e60218011820600fc01c909527e6578ca29806f00e255ac0748011139e036a038c0390206578c0008007027e01fa037c007000245dc90382f1235500e601c80070002040c036c033007b10fc03f4039803a041428084ff00720004865807b157d00e600e87c70015007601e9849003a040c21c843b00b500ce00380010fee00cc430401d807a00e400e8001309201b409f812280db00f401c81410256001c1bc97ae80b7001c000906900de410a01cc03d30920074003800100e201b48348fc9208600e41da827f058e0adc166907920aa42ac176805a80df0bb483c406d807a01c40369849003a0004037821f024501be1d881c303ae00f40389849007e00740009043024637346e7837b06fe4c7482a85bf014a1234256847f21565a743308f9c80db01b40378071805a119a037c001003a00f4c24822e80db00f4c24801d027e006a01ec06f007a0ed402a800103a23c7202dc6b72d5a51b2020c007000201b201ec007000200f200ec0070002072c00e806f076a00f6081843901b20af200ec1cb25ce01c41da82c100b6010400e803c8083072c020876480b704fc02d40718732001c000810308760364834977b03ed01be0038001058e0b04036c2bd0205015602a810280cb001c000813680ab000402a8007019200ec15e806d00de0b1c03892eb00ca432c179805b208501c600080c900aa001c15e806d007601bc15982c7085e10fc00583d90f8e432c55f81670a3a35da037c269069501b602a80c9000e000408182bd029605d2032c0070002433c8bb82db06d65cfc8b1405f8002480c1b6902480874fcc0214055a7e60324021c0430206012eacf802e808b00048fb836d203500ce00380010fee0f7441c402f800e00040c591a900ca3d6a010c08b03320bbc0c9401f8f8e1d8c1394007800e040a007c0011cba0b941b78d96800f003c1e2800700020c1c914813a801f0f6c00383430251001e0038001037a04ea003c001004261e4082802f01721974af184f10a0213fc007834916da007c3b186110066161c00381e280670084017987901720d2432e800f003e0f643af401f820a13c42808b6d09fe578c9788055003e52ba017c02f011a0084005802f804210ec01797bf00660eb47e7804b001e1d7c06d8c61035a0a3a019c021005e5efc21d81f1004204143178569005e5efc21d80330de200040578d15000e049a017c3ad005d00ce1e987bd07c500be09483cb0042587421d80328043008409483ad004202341f140218042014c1e58001005e10ec0228122805f0f641e2800103621132010c3d9036200bc01040559d5610ec165402f805e017c18f805480bf00040a74055805e015421d843900da21ac02f406d805e0eb402a405f820600042af815680ab00bc08183d9078a000402a81b50899015601783cb087e00240178343098500be1e98001005e017c02a97bf275e0f9202ac3e500da017c02a802f0206514c1e983d107960f140068001275e144c35480f100120e640e0806080db017c02a802f0206514c1e983c5001a00042e7866507ca4ebc35481a901e20e64030405f805e598402a83cb00be002402f802f07960f14810405f80be00bc081805500da00c4000821320f101b6017810301b201541e583c50002084c0c9830105760ed4a89807680d300049ed405f805e58a40008f1d00ab00bc1e583c500aa130c03483e480b3344c0168b2d0101015602f805900aa00bc081945307a20f2c1e28001006e5984289821303264fcc18283070a4201c40308399067d017e02f802d0c8d017e016824280b30f9401783d3078a003400093af0d5209e202ac02f07a60f2c00083e500aa4ebcaf1819880ab00bc1e580012c52066201ec001005a08fc093402f80020f2c03a83c507ca00bc02f8126805f00041e5802f00e900861e5802080670004091402f84d62afa013c001005a090411740258002023a010c001024d))) (q (ReplayFast.packedGroup 5 0x124a458001003600541ed8007011645dc7f683c306da1c949ed80608057006c0058007000200aa019c01b00422a4400b83e507b61e8c003800d000231ec02380d117be4c3411d85f70c02383c72b81f305ea0b9200dc021002e0f94000802d2bc61f1c00d8d3b0c8603e4b628dce8037005c1f287c70f96578c01083db0f46002c003800105d6007c16d8a81021a209400780bb2bda143c019801b025a051c0a2897305a60bb47d191051fb602cc0798497039e20aa00dc01707ca578c3e3801a8067005c1f295e30f8e001c00082db0016445c17682d3028a08ba007c001001e00e43084021802e0f941ed87a3000218cc01080332bc613c43e3803505d6043400792ef007305cc72d4035804200cc27f801707ca1f1caf1800b01c218cc1ed87a3000231ec03d80c304f64bba019c00b0042005c1f283db0f46001c00093af212a00ae08380328043005c0058007000200ac0208021068a00d43be8f750046458a01ac01707ca0004003802b00761f1c0108abf07b61c3c1e1800d0d36067c0c782ac8043008400b83e50002001c015803b00ce01041ed87a3001600440068345006a08f402784f311de01f201ac399002e0f940008007005600ec3e383db00164f6c1da93c30b9e0182010c02b002e0f94000800700761c3438783db001a0084175402b802e0f9400580070002514c510802b006a1f1c283815100fd00d6000800b002e0f6c01e83e50c66018c15d98b928a61e8c3e6870f0e1a5efc01c83c3006900f62a7813a8073002c0088001005a002411f81512a06084401bc1a523b100d600b800107b6003407d402b802e0f9400083db001a00bc029870f0e1a5efc00c8021878603ea00cc0070002008200bc28700ba005c00c82692bc6060402d4019800e00040368017000e000484a803700fd005e0038001002e00f40174017800e000413482bd0096014ca2997bf2c6e09f2005c017003200ac081843f087600d4005802e805704ec01c8018804f514c003800102060bdc8b598b922e25d0c45b8823093209fc154802b223d0076008800700023adc17b8ee88033005c0038001003205d408140198206005c00c800700020f94085807f31720d2c3e382bb324d00660038001020609a40854017803a0f6c013801d0086005c00c8011000237346e7803f2a2607649e581230732087c1be85bf00d217640308102807f040c0008dcf000e00fc03f4027820600740218017003200041f2904f01d2081c3d193af09e213fc9ac85cf2c36009a021c001212a578c1ed83e501d21e8c9d74039800200b40df8240803f00440008ea31cfa0dbc775401782060074b4880190022) (q (ReplayFast.packedGroup 4 0x1f2c3d18019001e0d14b0e401980421bbcb2f8003000a001c000817480230044003800104ee5b2c0ae8153290a146c0604003802e0f6c00483cd000a00841f280070002006400182772d960af4009965e8007005c1f280190f8e004400580210012006c00f8151000225cc003800507b61e8c3e583cd001e1bbc32f81b7093604e41e187150d4e5e3439284b70006028a00dc13907ca1f2c1ed83c3079a1e8c016961d0d52014415d87150dde4aa43928b6d0b6e5a6200cc01707b600241e1800500420f94005810f0022001c000803b005e514cc5c813902a2285425b80190a26344c23c801b27b64e44030828d054e017a00dc001000e00ec01798b928a609fc15d8029008a017c1d28a0480334a6c2bd87c924ca0aec154850d2c1100260028021002e0f941ed87a30016043c00380010012006401d802f00364a6c15d8029023a007401381ee8037001c000809e8033000401687cb0f8e0bacb9780192b3e1aa415d98b902720544a74871501961bbc2958533006d0026002801707ca0f6c3d18001002a1f2c3e382eb2e5e006415d8008802b0004003807e800b002c00d80330056425400a8035004a051400240258002064c03782f1004900d600b802b00420124a45825f07b6002c0038056802b00cc00b83e500564254a2985130042) (ReplayFast.packedGroup 3 0x40c0038001002e0f6c1f28021000a000c007800900161f1cbdf806700ca2afc1b583cd1bde004c32f82a28017003c001816f000a008400b83e507b61e8c0058007001a000401d802f28a609142618591009a0aa43e68631030a056418a81e1142a0162007c003000a001c000800f002e00b400180112d8a001400380012f7e05d2008c003000a008400b83e507b61e8c005864301be004411389fb030a226c9c8813901fe57b40174011802e3aa41ed400f807600c40174009800e00040148f7522c65efc011400380060054005801707ca008400283db00120f3400180110f8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40975 : (runProg 6 (evenMask 217) (s40975,get4 s40975 0) p40975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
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
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [15, 24] [40] 0 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6277 := (m.poolC false [15, 53] [40] 0 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [15, 57] [40] 0 0 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h26 h30 h56 h60 h64 h78 h86 h87 h90 h91 h94 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3313 u124 124),Z7240,(R u1 Z3 1)⟩,⟨(R Z693 u16 16),(R (R Z4605 u56 56) u120 120),(R Z7845 u64 64),(R Z693 u16 16)⟩,⟨(R u91 Z1604 91),(R (R Z5288 u56 56) u120 120),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2319 109),Z6422,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z172,Z3547,(R Z7349 u16 16),Z172⟩,⟨Z990,Z4793,Z990,Z990⟩,⟨(R u107 Z1818 107),(R (R (R Z5490 u56 56) u86 86) u120 120),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),(R Z6765 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3799,(R Z7467 u64 64),(R u87 Z336 87)⟩,⟨(R u87 Z1175 87),Z4941,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1989,Z5805,Z1989,Z1989⟩,⟨Z2744,Z6915,Z2744,Z2744⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4116,Z7639,(R (R Z506 u78 78) u90 90)⟩,⟨(R u91 Z1391 91),(R (R Z5096 u78 78) u86 86),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2200,(R Z6098 u64 64),Z2200,Z2200⟩,⟨(R (R u60 Z3073 60) u64 64),Z7025,(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3357,(R Z7282 u64 64),(R u65 Z30 65)⟩,⟨Z774,(R (R Z4679 u56 56) u120 120),Z774,Z774⟩,⟨Z1630,(R (R Z5369 u56 56) u120 120),Z1630,Z1630⟩,⟨(R u45 Z2336 45),(R Z6492 u64 64),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z188,Z3614,(R Z7383 u16 16),Z188⟩,⟨Z1006,Z4857,Z1006,Z1006⟩,⟨Z1861,Z5720,Z1861,Z1861⟩,⟨(R u113 Z2551 113),Z6788,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z372,Z3862,Z7501,Z372⟩,⟨(R u87 Z1191 87),Z5006,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2034,(R (R Z5834 u56 56) u120 120),Z2034,Z2034⟩,⟨Z2804,Z6934,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4174 u56 56) u78 78) u120 120),Z7678,(R u107 Z551 107)⟩,⟨(R u26 Z1427 26),(R Z5156 u78 78),(R u26 Z1427 26),(R u26 Z1427 26)⟩,⟨(R u43 Z2225 43),(R Z6242 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3139 109),Z7071,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R Z7305 u16 16),(R u65 Z63 65)⟩,⟨(R Z827 u78 78),(R (R Z4720 u56 56) u120 120),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u94 Z1666 94),Z5402,(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6616,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3677,Z7412,(R u65 Z233 65)⟩,⟨Z1029,(R (R Z4885 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u45 Z1892 45),(R (R Z5749 u56 56) u120 120),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2605 113),Z6825,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z391,Z3884,Z7571,Z391⟩,⟨(R (R Z1226 u23 23) u56 56),Z5040,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2062,(R (R Z5865 u56 56) u120 120),Z2062,Z2062⟩,⟨(R u113 Z2937 113),Z6963,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z596,Z4277,(R Z7726 u64 64),Z596⟩,⟨(R Z1491 u30 30),(R (R (R Z5188 u56 56) u78 78) u120 120),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨Z2242,(R Z6278 u16 16),Z2242,Z2242⟩,⟨(R u94 Z3197 94),(R Z7182 u16 16),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R Z7327 u16 16),(R u65 Z117 65)⟩,⟨(R (R Z931 u86 86) u90 90),(R Z4758 u78 78),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1756,(R Z5463 u86 86),Z1756,Z1756⟩,⟨(R u49 Z2495 49),Z6716,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z286,Z3733,(R Z7433 u64 64),Z286⟩,⟨(R Z1065 u23 23),(R Z4913 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1965,Z5777,Z1965,Z1965⟩,⟨(R (R Z2680 u120 120) u124 124),Z6872,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z4048,Z7595,(R u1 Z414 1)⟩,⟨(R u26 Z1311 26),(R Z5068 u78 78),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨(R Z2099 u120 120),Z6036,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R (R Z2996 u90 90) u124 124),Z6988,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z616,(R (R Z4540 u56 56) u120 120),Z7764,Z616⟩,⟨(R u94 (R (R Z1569 u78 78) u86 86) 94),Z5262,(R u94 (R (R Z1569 u78 78) u86 86) 94),(R u94 (R (R Z1569 u78 78) u86 86) 94)⟩,⟨(R u45 Z2297 45),Z6318,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3241,Z7215,Z3241,Z3241⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3319,(R Z7247 u64 64),(R u1 Z9 1)⟩,⟨(R (R Z697 u16 16) u30 30),Z4624,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1608,Z5298,Z1608,Z1608⟩,⟨(R u109 Z2324 109),Z6442,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z176,Z3557,(R Z7355 u16 16),Z176⟩,⟨Z994,(R Z4802 u86 86),Z994,Z994⟩,⟨(R u107 Z1830 107),(R (R (R Z5495 u56 56) u86 86) u120 120),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),(R Z6771 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3813,Z7475,(R u87 Z345 87)⟩,⟨(R u87 Z1179 87),(R (R Z4948 u56 56) u120 120),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1993,Z5810,Z1993,Z1993⟩,⟨(R Z2757 u56 56),(R Z6919 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4148 u78 78),Z7646,(R (R Z510 u78 78) u90 90)⟩,⟨(R u91 Z1400 91),(R (R Z5101 u78 78) u86 86),(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨Z2204,Z6174,Z2204,Z2204⟩,⟨(R (R u60 Z3077 60) u64 64),Z7032,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3378,(R Z7289 u64 64),Z35⟩,⟨Z809,(R (R Z4694 u56 56) u120 120),Z809,Z809⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5378 u56 56) u120 120),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u109 Z2356 109),Z6518,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z192,Z3618,(R Z7390 u16 16),Z192⟩,⟨Z1016,Z4861,Z1016,Z1016⟩,⟨Z1867,(R (R Z5728 u56 56) u120 120),Z1867,Z1867⟩,⟨(R u113 Z2555 113),Z6800,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3868,Z7510,(R Z379 u16 16)⟩,⟨(R u87 Z1196 87),Z5011,(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2044,Z5841,Z2044,Z2044⟩,⟨(R u87 Z2828 87),Z6940,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R Z4188 u78 78),(R Z7684 u64 64),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u60 Z1432 60),(R Z5166 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2229 107),(R Z6249 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3147 109),Z7126,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R Z7310 u16 16),(R u65 Z67 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4735,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1670,Z5407,Z1670,Z1670⟩,⟨(R (R Z2458 u16 16) u64 64),Z6646,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z247,Z3684,Z7417,Z247⟩,⟨Z1033,(R (R Z4894 u56 56) u120 120),Z1033,Z1033⟩,⟨(R u109 Z1925 109),(R (R Z5757 u56 56) u120 120),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2617 113),Z6835,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z395,(R Z3980 u78 78),(R Z7577 u64 64),Z395⟩,⟨Z1244,Z5046,Z1244,Z1244⟩,⟨Z2076,Z5956,Z2076,Z2076⟩,⟨(R u26 Z2953 26),Z6969,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨Z604,(R (R Z4300 u56 56) u120 120),Z7730,Z604⟩,⟨(R u94 Z1496 94),Z5198,(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2247 43),(R Z6288 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u94 Z3203 94),(R (R Z7187 u16 16) u64 64),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨Z139,Z3500,(R (R Z7331 u16 16) u64 64),Z139⟩,⟨(R (R Z958 u23 23) u27 27),(R Z4766 u78 78),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1771,(R Z5475 u86 86),Z1771,Z1771⟩,⟨(R u113 Z2506 113),Z6725,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3759,Z7438,(R (R Z297 u78 78) u86 86)⟩,⟨(R u87 Z1083 87),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1972,Z5782,Z1972,Z1972⟩,⟨(R u49 Z2694 49),(R Z6880 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4078,Z7614,(R u65 Z446 65)⟩,⟨(R u26 Z1321 26),(R Z5077 u78 78),(R u26 Z1321 26),(R u26 Z1321 26)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6042,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 (R u43 Z3002 43) 60),Z6994,(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩,⟨⟨(R u45 Z627 45),Z4570,(R Z7807 u64 64),(R u45 Z627 45)⟩,⟨Z1575,Z5267,Z1575,Z1575⟩,⟨(R u45 Z2306 45),Z6336,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3252,Z7223,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3324,(R Z7256 u64 64),(R u65 Z21 65)⟩,⟨(R Z748 u16 16),Z4644,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u87 Z1612 87),(R (R Z5303 u56 56) u120 120),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2328 109),Z6452,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z180,Z3566,(R Z7360 u16 16),Z180⟩,⟨Z998,(R (R (R Z4809 u56 56) u86 86) u120 120),Z998,Z998⟩,⟨Z1841,(R Z5502 u86 86),Z1841,Z1841⟩,⟨(R u49 Z2527 49),(R Z6777 u16 16),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z3821,(R Z7482 u64 64),Z354⟩,⟨(R u87 Z1183 87),(R Z4957 u86 86),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2006,Z5821,Z2006,Z2006⟩,⟨(R Z2781 u120 120),(R Z6925 u16 16),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4160 u78 78),(R Z7651 u64 64),(R u43 Z519 43)⟩,⟨(R u91 Z1409 91),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2211 43),Z6206,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u45 Z3111 45),(R Z7053 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R Z7295 u16 16),(R u1 Z39 1)⟩,⟨Z813,Z4703,Z813,Z813⟩,⟨(R u94 Z1654 94),(R (R Z5386 u56 56) u120 120),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2361 109),(R Z6530 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R (R Z7397 u16 16) u64 64),(R u1 Z200 1)⟩,⟨Z1020,Z4867,Z1020,Z1020⟩,⟨Z1877,Z5738,Z1877,Z1877⟩,⟨Z2574,Z6808,Z2574,Z2574⟩⟩,⟨⟨Z383,Z3876,Z7527,Z383⟩,⟨Z1201,(R (R Z5017 u56 56) u120 120),Z1201,Z1201⟩,⟨Z2049,(R (R Z5849 u56 56) u120 120),Z2049,Z2049⟩,⟨(R u87 Z2833 87),Z6946,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z586 u16 16),Z4231,Z7695,(R Z586 u16 16)⟩,⟨(R u91 Z1447 91),(R Z5171 u78 78),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u107 Z2234 107),(R Z6256 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7168,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R Z7316 u16 16),(R u65 Z71 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4743,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5413 u56 56) u120 120),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2481,(R Z6688 u64 64),Z2481,Z2481⟩⟩,⟨⟨Z261,Z3708,Z7423,Z261⟩,⟨Z1037,(R (R Z4900 u56 56) u120 120),Z1037,Z1037⟩,⟨Z1939,Z5763,Z1939,Z1939⟩,⟨(R Z2651 u56 56),(R Z6847 u64 64),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z399,Z4020,Z7583,Z399⟩,⟨(R Z1280 u27 27),(R (R Z5053 u56 56) u120 120),(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨Z2084,Z5978,Z2084,Z2084⟩,⟨(R u60 (R u26 Z2962 26) 60),Z6974,(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨Z608,(R (R (R Z4354 u56 56) u86 86) u120 120),(R Z7747 u64 64),Z608⟩,⟨(R u94 Z1500 94),Z5207,(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2251 43),Z6298,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3226,Z7192,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z159,Z3506,(R Z7337 u16 16),Z159⟩,⟨(R u91 (R u87 Z967 87) 91),Z4773,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1779,(R Z5481 u86 86),Z1779,Z1779⟩,⟨(R u113 Z2510 113),Z6742,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z309,Z3764,(R Z7443 u64 64),Z309⟩,⟨Z1099,(R Z4922 u86 86),Z1099,Z1099⟩,⟨Z1979,Z5790,Z1979,Z1979⟩,⟨(R u113 Z2714 113),(R Z6901 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u26 Z469 26),Z4088,(R Z7626 u64 64),(R u26 Z469 26)⟩,⟨(R (R u26 Z1328 26) u30 30),(R Z5083 u78 78),(R (R u26 Z1328 26) u30 30),(R (R u26 Z1328 26) u30 30)⟩,⟨Z2155,Z6058,Z2155,Z2155⟩,⟨(R u107 Z3037 107),Z6998,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4582,(R Z7822 u64 64),(R u45 Z634 45)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5272,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u45 Z2310 45),(R Z6348 u64 64),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3262,Z7228,Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,Z7276,(R u65 Z25 65)⟩,⟨Z758,Z4675,Z758,Z758⟩,⟨(R u91 (R u87 Z1616 87) 91),(R (R Z5309 u56 56) u120 120),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u45 Z2332 45),Z6478,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z184,Z3591,(R Z7378 u16 16),Z184⟩,⟨Z1002,Z4851,Z1002,Z1002⟩,⟨Z1853,Z5712,Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z6782,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,Z3858,Z7489,Z360⟩,⟨(R u87 Z1187 87),(R Z4964 u86 86),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2021,(R (R Z5828 u56 56) u120 120),Z2021,Z2021⟩,⟨(R Z2785 u86 86),(R Z6929 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4168 u78 78),Z7669,(R u107 Z542 107)⟩,⟨Z1413,(R Z5151 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2216 43),(R Z6234 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3119 45),(R Z7060 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3432,(R Z7301 u16 16),(R u1 Z43 1)⟩,⟨Z823,(R (R Z4714 u56 56) u120 120),Z823,Z823⟩,⟨(R u94 Z1662 94),(R (R Z5393 u56 56) u120 120),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6562,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,Z7405,(R u65 Z226 65)⟩,⟨Z1024,Z4878,Z1024,Z1024⟩,⟨Z1887,(R (R Z5743 u56 56) u120 120),Z1887,Z1887⟩,⟨(R u49 Z2588 49),Z6818,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z387,Z3880,(R Z7563 u64 64),Z387⟩,⟨Z1218,(R (R Z5032 u56 56) u120 120),Z1218,Z1218⟩,⟨Z2054,(R (R Z5858 u56 56) u120 120),Z2054,Z2054⟩,⟨(R u113 Z2921 113),(R Z6958 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z590 u16 16),Z4247,Z7714,(R Z590 u16 16)⟩,⟨Z1477,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1477,Z1477⟩,⟨(R u107 Z2238 107),(R Z6272 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u94 Z3188 94),(R Z7176 u16 16),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3465,(R Z7321 u16 16),(R u1 Z92 1)⟩,⟨Z896,Z4750,Z896,Z896⟩,⟨Z1742,(R Z5456 u86 86),Z1742,Z1742⟩,⟨Z2485,(R Z6708 u64 64),Z2485,Z2485⟩⟩,⟨⟨Z269,Z3715,Z7428,Z269⟩,⟨Z1041,(R (R Z4906 u78 78) u86 86),Z1041,Z1041⟩,⟨Z1956,(R (R Z5770 u56 56) u120 120),Z1956,Z1956⟩,⟨(R (R Z2676 u120 120) u124 124),(R Z6868 u64 64),(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z403,(R (R Z4035 u56 56) u120 120),Z7589,Z403⟩,⟨Z1299,(R Z5063 u78 78),Z1299,Z1299⟩,⟨Z2093,Z6008,Z2093,Z2093⟩,⟨Z2989,Z6980,Z2989,Z2989⟩⟩,⟨⟨Z612,Z4514,(R Z7758 u64 64),Z612⟩,⟨(R u94 Z1549 94),(R Z5217 u86 86),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2272 107),Z6306,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3236 u64 64),Z7200,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨Z164,Z3524,(R (R Z7342 u16 16) u64 64),Z164⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z4780 u56 56) u120 120),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1784,(R Z5486 u86 86),Z1784,Z1784⟩,⟨(R u113 Z2514 113),Z6760,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z331,Z3773,Z7449,Z331⟩,⟨Z1107,Z4932,Z1107,Z1107⟩,⟨Z1985,(R (R Z5798 u56 56) u120 120),Z1985,Z1985⟩,⟨(R u113 Z2725 113),Z6906,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u26 Z476 26),Z4102,Z7633,(R u26 Z476 26)⟩,⟨(R u91 Z1387 91),(R (R Z5091 u78 78) u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2178,Z6072,Z2178,Z2178⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7014,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4592,(R Z7836 u64 64),(R u109 Z663 109)⟩,⟨(R u87 Z1600 87),Z5280,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2314 109),Z6402,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3300,Z7234,Z3300,Z3300⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3315 u120 120) u124 124),Z7242,(R u1 Z4 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4607 u56 56) u120 120),(R Z7848 u64 64),(R (R Z694 u16 16) u30 30)⟩,⟨(R u91 Z1605 91),Z5290,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2320 109),Z6426,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z173,Z3550,(R Z7351 u16 16),Z173⟩,⟨Z991,Z4794,Z991,Z991⟩,⟨(R u107 Z1819 107),(R Z5492 u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),(R Z6766 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3800,Z7470,(R u87 Z340 87)⟩,⟨(R u87 Z1176 87),Z4942,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1990,Z5806,Z1990,Z1990⟩,⟨Z2754,(R Z6916 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R Z507 u78 78),Z4120,Z7641,(R Z507 u78 78)⟩,⟨(R u91 Z1394 91),(R (R Z5097 u78 78) u86 86),(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2201,(R Z6100 u64 64),Z2201,Z2201⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7026 u64 64),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,Z7285,(R u65 Z31 65)⟩,⟨Z775,(R (R Z4680 u56 56) u120 120),Z775,Z775⟩,⟨(R (R Z1646 u16 16) u30 30),Z5373,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2337 45),Z6494,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z189,Z3615,(R Z7384 u16 16),Z189⟩,⟨Z1007,Z4858,Z1007,Z1007⟩,⟨Z1862,(R (R Z5721 u56 56) u120 120),Z1862,Z1862⟩,⟨(R u113 Z2552 113),(R Z6792 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3863,Z7502,(R Z374 u16 16)⟩,⟨(R u87 Z1192 87),Z5007,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2038,Z5837,Z2038,Z2038⟩,⟨(R (R Z2809 u23 23) u56 56),Z6935,(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R (R (R Z4175 u56 56) u78 78) u120 120),Z7680,(R u107 (R u91 Z554 91) 107)⟩,⟨(R u60 (R u26 Z1428 26) 60),(R Z5159 u78 78),(R u60 (R u26 Z1428 26) 60),(R u60 (R u26 Z1428 26) 60)⟩,⟨(R u107 Z2226 107),(R Z6244 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3141 109),(R Z7081 u64 64),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,(R (R Z7306 u16 16) u64 64),(R u65 Z64 65)⟩,⟨(R Z829 u78 78),Z4732,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u94 Z1667 94),Z5403,(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6626 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3680,Z7413,(R u65 Z237 65)⟩,⟨Z1030,Z4887,Z1030,Z1030⟩,⟨(R u45 Z1904 45),Z5753,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2613 113),Z6827,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z392,Z3885,Z7573,Z392⟩,⟨(R u87 Z1232 87),Z5042,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2064,Z5868,Z2064,Z2064⟩,⟨Z2942,Z6964,Z2942,Z2942⟩⟩,⟨⟨Z599,Z4279,Z7727,Z599⟩,⟨(R u94 Z1493 94),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u43 Z2243 43),(R Z6280 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u94 Z3199 94),(R Z7183 u16 16),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3495,(R Z7328 u16 16),(R u65 Z118 65)⟩,⟨(R Z932 u86 86),(R Z4760 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1768,(R (R (R Z5469 u56 56) u86 86) u120 120),Z1768,Z1768⟩,⟨(R u49 Z2496 49),Z6718,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3739,Z7434,(R (R Z294 u78 78) u86 86)⟩,⟨Z1067,(R Z4914 u78 78),Z1067,Z1067⟩,⟨Z1967,Z5778,Z1967,Z1967⟩,⟨Z2681,(R Z6873 u64 64),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z434 65),(R Z4052 u78 78),(R Z7596 u64 64),(R u65 Z434 65)⟩,⟨(R u26 Z1315 26),(R (R (R Z5069 u56 56) u78 78) u120 120),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2100 u120 120),(R Z6037 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R Z2997 u90 90),Z6990,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z617,Z4560,(R Z7765 u64 64),Z617⟩,⟨(R u94 (R (R (R Z1570 u78 78) u86 86) u90 90) 94),Z5263,(R u94 (R (R (R Z1570 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1570 u78 78) u86 86) u90 90) 94)⟩,⟨(R u45 Z2299 45),Z6320,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3244,Z7216,Z3244,Z3244⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3320,Z7251,(R u1 Z18 1)⟩,⟨Z724,Z4628,Z724,Z724⟩,⟨(R u91 (R u87 Z1609 87) 91),(R (R Z5299 u56 56) u120 120),(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u109 Z2325 109),Z6444,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z177,Z3559,(R Z7356 u16 16),Z177⟩,⟨Z995,(R Z4803 u86 86),Z995,Z995⟩,⟨Z1833,(R Z5497 u86 86),Z1833,Z1833⟩,⟨(R u49 Z2524 49),(R Z6773 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u87 Z346 87),Z3816,Z7477,(R u87 Z346 87)⟩,⟨(R u87 Z1180 87),Z4950,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1994,(R (R Z5812 u56 56) u120 120),Z1994,Z1994⟩,⟨Z2759,(R Z6920 u16 16),Z2759,Z2759⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4150 u78 78),Z7647,(R (R Z511 u78 78) u90 90)⟩,⟨(R u91 Z1401 91),(R Z5140 u78 78),(R u91 Z1401 91),(R u91 Z1401 91)⟩,⟨Z2205,Z6176,Z2205,Z2205⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7033 u64 64),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3385,(R Z7292 u64 64),(R u1 Z36 1)⟩,⟨Z810,(R (R Z4696 u56 56) u120 120),Z810,Z810⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5382,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u109 Z2357 109),Z6520,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z193,Z3619,(R (R Z7391 u16 16) u64 64),Z193⟩,⟨Z1017,Z4863,Z1017,Z1017⟩,⟨Z1870,Z5733,Z1870,Z1870⟩,⟨(R u113 Z2556 113),Z6801,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z380,Z3873,(R Z7511 u64 64),Z380⟩,⟨(R u87 Z1197 87),Z5013,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2046,(R (R Z5843 u56 56) u120 120),Z2046,Z2046⟩,⟨(R u87 Z2829 87),Z6942,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z565,Z4191,(R Z7687 u64 64),Z565⟩,⟨(R u60 Z1433 60),(R Z5167 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u107 Z2230 107),(R Z6250 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3150 109),Z7133,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,(R Z7312 u16 16),(R u65 Z68 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4736 u86 86),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1671,(R (R Z5408 u56 56) u120 120),Z1671,Z1671⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6649 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z251,Z3688,Z7419,Z251⟩,⟨Z1034,Z4896,Z1034,Z1034⟩,⟨(R u109 Z1930 109),Z5759,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2626,Z6837,Z2626,Z2626⟩⟩,⟨⟨Z396,Z4008,Z7578,Z396⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R Z5047 u56 56) u120 120),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨Z2077,(R Z5966 u16 16),Z2077,Z2077⟩,⟨(R u60 Z2958 60),(R Z6970 u64 64),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z605,(R Z4338 u86 86),(R Z7732 u64 64),Z605⟩,⟨(R u94 Z1497 94),Z5203,(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R (R Z6289 u16 16) u64 64),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R u94 Z3204 94),Z7189,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨Z141,Z3501,(R Z7332 u16 16),Z141⟩,⟨(R Z959 u23 23),(R Z4767 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1772,(R Z5476 u86 86),Z1772,Z1772⟩,⟨(R u113 Z2507 113),Z6727,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3760,Z7440,(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1093 u86 86),(R Z4919 u78 78),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1973,(R (R Z5784 u56 56) u120 120),Z1973,Z1973⟩,⟨(R u113 Z2708 113),(R Z6883 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z449 65),Z4080,(R Z7617 u64 64),(R u65 Z449 65)⟩,⟨(R u26 Z1322 26),(R Z5078 u78 78),(R u26 Z1322 26),(R u26 Z1322 26)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6044,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z6995,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R u45 Z628 45),Z4572,Z7813,(R u45 Z628 45)⟩,⟨Z1576,Z5268,Z1576,Z1576⟩,⟨(R u45 Z2307 45),Z6342,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3258,Z7225,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3325,Z7268,(R u65 Z22 65)⟩,⟨(R Z749 u16 16),Z4648,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u87 Z1613 87),Z5305,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨Z2329,Z6454,Z2329,Z2329⟩⟩,⟨⟨Z181,Z3569,(R (R Z7361 u16 16) u64 64),Z181⟩,⟨Z999,(R Z4811 u86 86),Z999,Z999⟩,⟨Z1847,(R (R (R Z5504 u56 56) u86 86) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2528 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z356,Z3825,Z7484,Z356⟩,⟨(R u87 Z1184 87),(R Z4958 u86 86),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2017,(R (R Z5824 u56 56) u120 120),Z2017,Z2017⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z6926 u16 16),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4165 u78 78),Z7663,(R u43 Z521 43)⟩,⟨(R u91 Z1410 91),(R Z5147 u78 78),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2212 43),Z6218,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3113 45),(R Z7055 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3393,(R Z7296 u16 16),(R u1 Z40 1)⟩,⟨Z820,Z4704,Z820,Z820⟩,⟨(R u94 Z1655 94),Z5389,(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u109 Z2363 109),(R Z6532 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3635,Z7399,(R u1 Z206 1)⟩,⟨Z1021,Z4870,Z1021,Z1021⟩,⟨Z1884,(R (R Z5739 u56 56) u120 120),Z1884,Z1884⟩,⟨Z2575,Z6812,Z2575,Z2575⟩⟩,⟨⟨Z384,Z3877,(R Z7530 u64 64),Z384⟩,⟨Z1212,Z5023,Z1212,Z1212⟩,⟨Z2050,(R (R Z5853 u56 56) u120 120),Z2050,Z2050⟩,⟨(R Z2834 u120 120),Z6947,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨(R Z587 u16 16),Z4234,(R Z7696 u64 64),(R Z587 u16 16)⟩,⟨Z1456,(R Z5172 u78 78),Z1456,Z1456⟩,⟨(R u107 Z2235 107),(R Z6265 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7172 u64 64),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z87,Z3462,(R Z7318 u16 16),Z87⟩,⟨(R u113 (R u65 Z876 65) 113),Z4745,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5414 u56 56) u120 120),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2482,Z6694,Z2482,Z2482⟩⟩,⟨⟨Z262,Z3710,Z7424,Z262⟩,⟨Z1038,Z4903,Z1038,Z1038⟩,⟨Z1943,(R (R Z5764 u56 56) u120 120),Z1943,Z1943⟩,⟨Z2664,Z6857,Z2664,Z2664⟩⟩,⟨⟨Z400,Z4030,Z7584,Z400⟩,⟨(R u91 Z1292 91),Z5056,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2086,Z5984,Z2086,Z2086⟩,⟨(R u26 Z2964 26),Z6975,(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨Z609,(R (R (R Z4356 u56 56) u86 86) u120 120),Z7750,Z609⟩,⟨(R u94 Z1501 94),(R Z5211 u86 86),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z6300,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R Z3232 u64 64),Z7194,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z160,Z3517,(R Z7338 u16 16),Z160⟩,⟨(R u87 Z968 87),Z4774,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1780,(R Z5482 u86 86),Z1780,Z1780⟩,⟨(R u113 Z2511 113),Z6752,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z323 u23 23),Z3765,Z7445,(R Z323 u23 23)⟩,⟨Z1101,Z4926,Z1101,Z1101⟩,⟨Z1981,Z5791,Z1981,Z1981⟩,⟨(R u113 Z2718 113),Z6902,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u26 Z471 26),Z4092,Z7628,(R u26 Z471 26)⟩,⟨(R (R u26 Z1329 26) u30 30),(R (R (R Z5084 u56 56) u78 78) u120 120),(R (R u26 Z1329 26) u30 30),(R (R u26 Z1329 26) u30 30)⟩,⟨Z2175,Z6062,Z2175,Z2175⟩,⟨(R u107 (R u91 Z3041 91) 107),Z6999,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u109 Z657 109),Z4584,Z7828,(R u109 Z657 109)⟩,⟨(R (R Z1594 u23 23) u27 27),(R (R Z5273 u56 56) u120 120),(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u45 Z2311 45),Z6350,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3263,Z7230,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R Z7277 u64 64),(R u65 Z27 65)⟩,⟨Z761,Z4676,Z761,Z761⟩,⟨(R u91 Z1617 91),Z5312,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u45 Z2333 45),Z6486,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z185,Z3595,(R Z7379 u16 16),Z185⟩,⟨Z1003,Z4852,Z1003,Z1003⟩,⟨Z1856,(R (R Z5713 u56 56) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z6783,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z365,Z3859,Z7491,Z365⟩,⟨(R u87 Z1188 87),(R Z4965 u86 86),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2026,Z5830,Z2026,Z2026⟩,⟨(R (R Z2786 u86 86) u120 120),(R Z6930 u16 16),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4170 u78 78),Z7671,(R u107 Z545 107)⟩,⟨(R u26 Z1424 26),(R Z5152 u78 78),(R u26 Z1424 26),(R u26 Z1424 26)⟩,⟨(R u43 Z2222 43),(R Z6236 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3121 45),(R Z7066 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3433,(R Z7302 u16 16),(R u1 Z44 1)⟩,⟨(R Z824 u78 78),(R (R Z4715 u56 56) u120 120),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u94 Z1663 94),Z5396,(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6564,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3656,Z7406,(R u65 Z227 65)⟩,⟨Z1026,(R (R Z4879 u56 56) u120 120),Z1026,Z1026⟩,⟨Z1888,Z5745,Z1888,Z1888⟩,⟨(R u113 Z2602 113),Z6819,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z388,Z3881,Z7567,Z388⟩,⟨(R (R Z1223 u23 23) u56 56),Z5034,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2056,(R (R Z5859 u56 56) u120 120),Z2056,Z2056⟩,⟨(R u113 Z2924 113),Z6959,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4249,Z7716,(R Z591 u16 16)⟩,⟨Z1481,(R Z5182 u78 78),Z1481,Z1481⟩,⟨(R u107 Z2239 107),(R Z6274 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u94 Z3191 94),(R Z7177 u16 16),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3467,(R Z7322 u16 16),(R u1 Z100 1)⟩,⟨Z906,(R Z4751 u78 78),Z906,Z906⟩,⟨Z1752,(R Z5458 u86 86),Z1752,Z1752⟩,⟨Z2486,(R Z6710 u64 64),Z2486,Z2486⟩⟩,⟨⟨Z270,Z3716,Z7429,Z270⟩,⟨Z1042,(R Z4910 u78 78),Z1042,Z1042⟩,⟨Z1959,Z5772,Z1959,Z1959⟩,⟨(R Z2677 u120 120),Z6869,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z404,(R (R Z4036 u56 56) u120 120),Z7590,Z404⟩,⟨(R Z1305 u90 90),(R Z5064 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2096 u120 120),Z6014,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R Z2993 u124 124),(R Z6981 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z613,Z4520,Z7759,Z613⟩,⟨(R u94 (R (R (R Z1566 u78 78) u86 86) u90 90) 94),(R (R (R Z5218 u56 56) u86 86) u120 120),(R u94 (R (R (R Z1566 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1566 u78 78) u86 86) u90 90) 94)⟩,⟨(R u107 Z2273 107),Z6308,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3237,(R Z7201 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨Z165,Z3525,(R Z7343 u16 16),Z165⟩,⟨(R u91 (R u87 Z980 87) 91),(R Z4784 u86 86),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨(R u43 Z1789 43),(R Z5487 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2515 113),Z6762,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3774,Z7451,(R u87 Z332 87)⟩,⟨Z1108,(R (R Z4933 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1986,Z5801,Z1986,Z1986⟩,⟨(R u113 Z2726 113),Z6907,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4104,Z7635,(R u26 Z478 26)⟩,⟨(R u91 Z1388 91),(R (R Z5093 u78 78) u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2179,Z6074,Z2179,Z2179⟩,⟨(R u60 Z3061 60),(R Z7015 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u109 Z664 109),Z4596,(R Z7839 u64 64),(R u109 Z664 109)⟩,⟨Z1601,(R (R Z5281 u56 56) u120 120),Z1601,Z1601⟩,⟨(R u109 Z2315 109),Z6406,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3306,Z7236,Z3306,Z3306⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3316 u120 120) u124 124),Z7244,(R u1 Z5 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4608 u56 56) u120 120),Z7849,(R (R Z695 u16 16) u30 30)⟩,⟨(R u87 Z1606 87),(R (R Z5294 u56 56) u120 120),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2322 109),Z6430,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z174,Z3553,(R (R Z7352 u16 16) u64 64),Z174⟩,⟨Z992,(R (R Z4795 u56 56) u120 120),Z992,Z992⟩,⟨(R u107 Z1827 107),(R Z5493 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),(R Z6767 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u87 Z342 87),Z3810,(R Z7473 u64 64),(R u87 Z342 87)⟩,⟨(R u87 Z1177 87),Z4946,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1991,(R (R Z5807 u56 56) u120 120),Z1991,Z1991⟩,⟨(R Z2755 u56 56),(R Z6917 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R Z4132 u78 78) u86 86),(R Z7642 u64 64),(R (R Z508 u78 78) u90 90)⟩,⟨(R u91 Z1395 91),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2202,(R Z6170 u16 16),Z2202,Z2202⟩,⟨(R (R u60 Z3075 60) u64 64),Z7027,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3372,(R Z7286 u64 64),(R u65 Z32 65)⟩,⟨Z776,Z4688,Z776,Z776⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5376,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),Z6496,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z190,Z3616,(R Z7386 u16 16),Z190⟩,⟨Z1008,Z4859,Z1008,Z1008⟩,⟨Z1864,Z5723,Z1864,Z1864⟩,⟨(R u113 Z2553 113),Z6794,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z375 u16 16),Z3864,Z7507,(R Z375 u16 16)⟩,⟨(R u87 Z1193 87),(R (R Z5008 u56 56) u120 120),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2041,Z5838,Z2041,Z2041⟩,⟨(R (R Z2810 u23 23) u56 56),Z6936,(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z7681 u64 64),(R u107 Z556 107)⟩,⟨(R u60 (R u26 Z1429 26) 60),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u60 (R u26 Z1429 26) 60),(R u60 (R u26 Z1429 26) 60)⟩,⟨(R u107 Z2227 107),(R Z6246 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3143 109),Z7097,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R Z7307 u16 16),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4733 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1668,(R (R Z5404 u56 56) u120 120),Z1668,Z1668⟩,⟨Z2435,(R Z6628 u64 64),Z2435,Z2435⟩⟩,⟨⟨(R u65 Z239 65),Z3682,Z7415,(R u65 Z239 65)⟩,⟨Z1031,Z4888,Z1031,Z1031⟩,⟨(R u109 Z1918 109),Z5754,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2614 113),(R Z6828 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z393,Z3970,Z7574,Z393⟩,⟨(R u87 Z1233 87),(R (R Z5043 u56 56) u120 120),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2067,(R (R Z5871 u56 56) u120 120),Z2067,Z2067⟩,⟨Z2946,Z6966,Z2946,Z2946⟩⟩,⟨⟨Z602,(R (R Z4297 u56 56) u120 120),Z7728,Z602⟩,⟨(R u94 Z1494 94),(R Z5192 u78 78),(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z6285 u16 16),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u94 Z3200 94),(R Z7184 u16 16),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3496,(R Z7329 u16 16),(R u65 Z127 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R Z4763 u78 78),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1769,(R Z5473 u86 86),Z1769,Z1769⟩,⟨(R u49 Z2499 49),Z6719,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3756,Z7436,(R Z295 u78 78)⟩,⟨(R Z1068 u23 23),(R Z4915 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1968,(R (R Z5779 u56 56) u120 120),Z1968,Z1968⟩,⟨(R u49 Z2682 49),(R Z6877 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4062 u86 86),Z7610,(R u65 Z437 65)⟩,⟨(R u26 Z1316 26),(R Z5071 u78 78),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2101 u120 120),(R Z6038 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R (R Z2998 u90 90) u124 124),(R Z6991 u64 64),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨Z618,Z4566,(R Z7767 u64 64),Z618⟩,⟨(R u94 (R (R (R Z1571 u78 78) u86 86) u90 90) 94),(R (R Z5264 u56 56) u120 120),(R u94 (R (R (R Z1571 u78 78) u86 86) u90 90) 94),(R u94 (R (R (R Z1571 u78 78) u86 86) u90 90) 94)⟩,⟨(R u45 Z2300 45),Z6322,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3246,Z7217,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3321,Z7253,(R u65 Z19 65)⟩,⟨(R Z746 u16 16),Z4632,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u91 Z1610 91),Z5301,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u109 Z2326 109),(R Z6446 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z178,Z3560,(R Z7357 u16 16),Z178⟩,⟨Z996,(R Z4804 u86 86),Z996,Z996⟩,⟨Z1837,(R Z5498 u86 86),Z1837,Z1837⟩,⟨(R u49 Z2525 49),(R Z6774 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z348,Z3817,(R Z7478 u64 64),Z348⟩,⟨(R u87 Z1181 87),Z4951,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1995,(R (R Z5813 u56 56) u120 120),Z1995,Z1995⟩,⟨Z2768,(R Z6921 u16 16),Z2768,Z2768⟩⟩,⟨⟨Z512,(R Z4152 u78 78),Z7648,Z512⟩,⟨(R u91 Z1407 91),(R Z5141 u78 78),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2206,Z6182,Z2206,Z2206⟩,⟨Z3105,(R Z7035 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3388,(R Z7293 u16 16),(R u1 Z37 1)⟩,⟨Z811,Z4701,Z811,Z811⟩,⟨(R u94 Z1652 94),Z5383,(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u109 Z2358 109),Z6526,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z194,Z3620,(R Z7393 u16 16),Z194⟩,⟨Z1018,(R (R Z4864 u56 56) u120 120),Z1018,Z1018⟩,⟨Z1873,(R (R Z5734 u56 56) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2557 113),Z6806,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z381,Z3874,Z7520,Z381⟩,⟨(R u87 Z1198 87),Z5015,(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2047,Z5845,Z2047,Z2047⟩,⟨Z2830,Z6944,Z2830,Z2830⟩⟩,⟨⟨Z568,Z4214,Z7691,Z568⟩,⟨(R u91 Z1444 91),(R (R (R Z5168 u56 56) u78 78) u120 120),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u107 Z2232 107),(R Z6252 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u109 Z3151 109),Z7135,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R Z7314 u16 16),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4740,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1676,Z5410,Z1676,Z1676⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6650 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z256,Z3691,Z7421,Z256⟩,⟨Z1035,Z4897,Z1035,Z1035⟩,⟨(R u109 Z1931 109),Z5760,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2628,Z6842,Z2628,Z2628⟩⟩,⟨⟨Z397,Z4010,Z7580,Z397⟩,⟨Z1254,Z5050,Z1254,Z1254⟩,⟨Z2079,(R Z5968 u16 16),Z2079,Z2079⟩,⟨(R u60 (R u26 Z2959 26) 60),Z6971,(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨Z606,(R Z4340 u86 86),Z7741,Z606⟩,⟨(R u94 Z1498 94),(R (R Z5204 u56 56) u120 120),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u43 Z2249 43),(R (R Z6290 u16 16) u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3205,Z7190,Z3205,Z3205⟩⟩⟩,⟨⟨⟨Z157,Z3503,(R Z7333 u16 16),Z157⟩,⟨(R Z960 u27 27),Z4768,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1774,(R (R (R Z5477 u56 56) u86 86) u120 120),Z1774,Z1774⟩,⟨(R u113 Z2508 113),(R Z6730 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3762,Z7441,(R (R Z299 u78 78) u86 86)⟩,⟨Z1096,(R Z4920 u78 78),Z1096,Z1096⟩,⟨Z1975,(R (R Z5785 u56 56) u120 120),Z1975,Z1975⟩,⟨(R u113 Z2712 113),Z6891,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z455,Z4082,Z7623,Z455⟩,⟨(R u26 Z1323 26),(R Z5079 u78 78),(R u26 Z1323 26),(R u26 Z1323 26)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6046,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 (R u43 Z3007 43) 60),Z6996,(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4574 u56 56) u120 120),(R Z7814 u64 64),(R u45 Z631 45)⟩,⟨Z1582,Z5269,Z1582,Z1582⟩,⟨(R u45 Z2308 45),Z6344,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3260,(R Z7226 u64 64),Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3327,(R Z7271 u64 64),(R u65 Z23 65)⟩,⟨Z752,(R (R Z4660 u56 56) u120 120),Z752,Z752⟩,⟨Z1614,Z5306,Z1614,Z1614⟩,⟨(R u45 Z2330 45),Z6456,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z182,Z3570,(R Z7372 u16 16),Z182⟩,⟨Z1000,(R Z4812 u86 86),Z1000,Z1000⟩,⟨Z1849,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1849,Z1849⟩,⟨(R u49 Z2529 49),Z6779,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z3830,(R Z7485 u64 64),Z357⟩,⟨(R u87 Z1185 87),(R Z4961 u86 86),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2018,Z5826,Z2018,Z2018⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z6927 u16 16),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨(R u43 Z525 43),(R Z4166 u78 78),Z7665,(R u43 Z525 43)⟩,⟨(R u91 Z1411 91),(R Z5148 u78 78),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2213 43),(R Z6230 u64 64),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u45 Z3115 45),(R Z7056 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,(R Z7297 u16 16),(R u1 Z41 1)⟩,⟨Z821,Z4708,Z821,Z821⟩,⟨Z1658,Z5391,Z1658,Z1658⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6554,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3639,Z7400,(R u65 Z221 65)⟩,⟨Z1022,Z4871,Z1022,Z1022⟩,⟨Z1885,Z5741,Z1885,Z1885⟩,⟨(R u49 Z2576 49),Z6814,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z385,Z3878,Z7552,Z385⟩,⟨Z1213,(R (R Z5025 u56 56) u120 120),Z1213,Z1213⟩,⟨Z2051,Z5855,Z2051,Z2051⟩,⟨Z2893,Z6949,Z2893,Z2893⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4238 u56 56) u120 120),Z7708,(R Z588 u16 16)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R (R Z5174 u56 56) u78 78) u120 120),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2236 107),(R Z6266 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7173 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R (R Z7319 u16 16) u64 64),(R u1 Z89 1)⟩,⟨Z883,Z4746,Z883,Z883⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5417,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,Z6696,Z2483,Z2483⟩⟩,⟨⟨Z263,Z3712,Z7426,Z263⟩,⟨Z1039,(R Z4904 u78 78),Z1039,Z1039⟩,⟨Z1953,Z5766,Z1953,Z1953⟩,⟨Z2670,(R Z6862 u64 64),Z2670,Z2670⟩⟩,⟨⟨Z401,Z4032,Z7586,Z401⟩,⟨(R u91 Z1293 91),(R Z5057 u78 78),(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2088,Z5992,Z2088,Z2088⟩,⟨(R u26 Z2965 26),Z6977,(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z610,(R Z4366 u86 86),Z7755,Z610⟩,⟨Z1509,(R Z5214 u86 86),Z1509,Z1509⟩,⟨(R u107 Z2269 107),Z6302,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3234 u64 64),Z7196,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3519,(R Z7339 u16 16),Z161⟩,⟨(R u91 Z970 91),Z4776,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1781,(R Z5483 u86 86),Z1781,Z1781⟩,⟨(R u113 Z2512 113),Z6754,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z3767,Z7447,Z328⟩,⟨Z1102,Z4927,Z1102,Z1102⟩,⟨Z1982,(R (R Z5792 u56 56) u120 120),Z1982,Z1982⟩,⟨(R u113 Z2719 113),Z6904,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z472,Z4098,(R Z7629 u64 64),Z472⟩,⟨(R (R u26 Z1330 26) u30 30),(R Z5086 u78 78),(R (R u26 Z1330 26) u30 30),(R (R u26 Z1330 26) u30 30)⟩,⟨Z2176,Z6064,Z2176,Z2176⟩,⟨(R u107 Z3042 107),(R Z7000 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z659 109),Z4586,(R Z7829 u64 64),(R u109 Z659 109)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5275,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u45 Z2312 45),Z6386,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3293,Z7231,Z3293,Z3293⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3352,Z7278,(R u65 Z28 65)⟩,⟨Z772,(R (R Z4677 u56 56) u120 120),Z772,Z772⟩,⟨(R u87 Z1618 87),(R (R (R Z5323 u56 56) u86 86) u120 120),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2334 45),Z6488,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z186,Z3609,(R Z7381 u16 16),Z186⟩,⟨Z1004,Z4854,Z1004,Z1004⟩,⟨Z1858,Z5715,Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z6785,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z366,Z3860,Z7497,Z366⟩,⟨(R u87 Z1189 87),Z5003,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2028,Z5831,Z2028,Z2028⟩,⟨Z2787,(R (R Z6931 u16 16) u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z547 107),(R Z4172 u78 78),(R Z7672 u64 64),(R u107 Z547 107)⟩,⟨(R u26 Z1425 26),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u26 Z1425 26),(R u26 Z1425 26)⟩,⟨(R u43 Z2223 43),(R Z6238 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3134 109),(R (R Z7067 u16 16) u64 64),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3434,(R Z7303 u16 16),(R u1 Z45 1)⟩,⟨(R Z825 u78 78),(R (R Z4716 u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u94 Z1664 94),Z5398,(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6566 u64 64),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z231 65),Z3672,(R Z7410 u64 64),(R u65 Z231 65)⟩,⟨Z1027,Z4881,Z1027,Z1027⟩,⟨Z1889,Z5746,Z1889,Z1889⟩,⟨(R u113 Z2603 113),Z6823,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z389,Z3882,Z7568,Z389⟩,⟨(R (R Z1224 u23 23) u56 56),Z5035,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2058,Z5862,Z2058,Z2058⟩,⟨(R u113 Z2928 113),Z6960,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z592,Z4251,Z7721,Z592⟩,⟨(R Z1489 u30 30),(R (R (R Z5183 u56 56) u78 78) u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2240 107),(R Z6276 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u94 Z3193 94),(R Z7178 u16 16),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R Z7325 u16 16),(R u65 Z115 65)⟩,⟨Z925,(R (R Z4753 u78 78) u86 86),Z925,Z925⟩,⟨Z1754,(R Z5459 u86 86),Z1754,Z1754⟩,⟨(R u49 Z2490 49),(R Z6712 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z272,Z3718,Z7430,Z272⟩,⟨(R Z1063 u23 23),(R Z4911 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1962,Z5774,Z1962,Z1962⟩,⟨(R Z2678 u124 124),Z6870,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z405,Z4044,Z7592,Z405⟩,⟨(R u26 Z1309 26),(R Z5065 u78 78),(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨Z2097,(R Z6028 u64 64),Z2097,Z2097⟩,⟨(R (R Z2994 u90 90) u124 124),Z6982,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨Z614,Z4534,(R Z7762 u64 64),Z614⟩,⟨(R u94 (R (R Z1567 u86 86) u90 90) 94),(R Z5220 u86 86),(R u94 (R (R Z1567 u86 86) u90 90) 94),(R u94 (R (R Z1567 u86 86) u90 90) 94)⟩,⟨(R u107 Z2275 107),Z6310,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3238,Z7203,Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z166,Z3545,(R Z7347 u16 16),Z166⟩,⟨(R u91 Z982 91),Z4788,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u43 Z1801 43),(R Z5488 u86 86),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2516 113),(R Z6763 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3794,(R Z7452 u64 64),(R u87 Z334 87)⟩,⟨Z1111,Z4935,Z1111,Z1111⟩,⟨Z1987,Z5802,Z1987,Z1987⟩,⟨Z2731,Z6909,Z2731,Z2731⟩⟩,⟨⟨Z489,(R (R Z4106 u56 56) u120 120),Z7636,Z489⟩,⟨(R u91 Z1389 91),(R (R Z5094 u78 78) u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2196,Z6082,Z2196,Z2196⟩,⟨(R u60 Z3066 60),Z7018,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z665 u78 78),Z4600,(R Z7842 u64 64),(R Z665 u78 78)⟩,⟨Z1602,Z5283,Z1602,Z1602⟩,⟨(R u109 Z2316 109),Z6410,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3311 u120 120) u124 124),(R Z7237 u64 64),(R (R Z3311 u120 120) u124 124),(R (R Z3311 u120 120) u124 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3318,Z7246,(R u1 Z8 1)⟩,⟨(R Z696 u30 30),Z4616,(R Z7851 u64 64),(R Z696 u30 30)⟩,⟨(R u87 Z1607 87),Z5296,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2323 109),Z6434,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z175,Z3555,(R Z7354 u16 16),Z175⟩,⟨Z993,Z4798,Z993,Z993⟩,⟨(R u107 Z1828 107),(R Z5494 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,(R Z6769 u16 16),Z2522,Z2522⟩⟩,⟨⟨(R u87 Z343 87),Z3811,Z7474,(R u87 Z343 87)⟩,⟨(R u87 Z1178 87),Z4947,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1992,Z5809,Z1992,Z1992⟩,⟨(R Z2756 u56 56),(R Z6918 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z509 u90 90),(R Z4146 u78 78),Z7644,(R Z509 u90 90)⟩,⟨(R u91 Z1397 91),(R (R Z5100 u78 78) u86 86),(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2203,(R Z6172 u16 16),Z2203,Z2203⟩,⟨(R u60 Z3076 60),(R Z7030 u64 64),(R u60 Z3076 60),(R u60 Z3076 60)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3375,Z7288,(R u65 Z34 65)⟩,⟨Z808,Z4692,Z808,Z808⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5377,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2339 45),Z6506,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z191,Z3617,(R Z7388 u16 16),Z191⟩,⟨Z1009,Z4860,Z1009,Z1009⟩,⟨Z1866,Z5727,Z1866,Z1866⟩,⟨(R u113 Z2554 113),Z6796,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3866,Z7508,(R Z377 u16 16)⟩,⟨(R u87 Z1195 87),Z5010,(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2043,(R (R Z5839 u56 56) u120 120),Z2043,Z2043⟩,⟨Z2827,Z6938,Z2827,Z2827⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4184 u78 78),Z7683,(R u107 (R u91 Z557 91) 107)⟩,⟨(R u60 Z1431 60),(R Z5164 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u107 Z2228 107),(R Z6248 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3145 109),Z7124,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z7308 u16 16),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4734,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1669,Z5406,Z1669,Z1669⟩,⟨(R Z2457 u16 16),Z6638,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z244,Z3683,Z7416,Z244⟩,⟨Z1032,(R (R Z4890 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u109 Z1924 109),Z5755,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2616 113),Z6833,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z394,Z3976,Z7576,Z394⟩,⟨(R u87 Z1235 87),Z5045,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R Z2072 u56 56),Z5954,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u60 (R u26 Z2950 26) 60),Z6967,(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨Z603,(R (R Z4299 u56 56) u120 120),(R Z7729 u64 64),Z603⟩,⟨(R u94 Z1495 94),Z5197,(R u94 Z1495 94),(R u94 Z1495 94)⟩,⟨(R u43 Z2246 43),(R Z6286 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u94 Z3202 94),(R Z7186 u16 16),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,(R Z7330 u16 16),(R u65 Z130 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R (R (R Z4764 u56 56) u78 78) u120 120),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1770,(R Z5474 u86 86),Z1770,Z1770⟩,⟨(R u49 Z2505 49),Z6721,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z296 u86 86),Z3758,Z7437,(R Z296 u86 86)⟩,⟨(R u87 Z1082 87),(R Z4916 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1970,Z5781,Z1970,Z1970⟩,⟨(R u49 Z2688 49),Z6879,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4064 u86 86),(R Z7611 u64 64),(R u65 Z440 65)⟩,⟨(R u26 Z1317 26),(R Z5072 u78 78),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6040 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2999,Z6993,Z2999,Z2999⟩⟩,⟨⟨(R u45 Z622 45),Z4568,(R Z7768 u64 64),(R u45 Z622 45)⟩,⟨Z1572,Z5266,Z1572,Z1572⟩,⟨(R u45 Z2301 45),Z6334,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3248,Z7219,Z3248,Z3248⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,Z7255,(R u65 Z20 65)⟩,⟨(R Z747 u16 16),(R (R Z4636 u56 56) u120 120),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u91 Z1611 91),Z5302,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u109 Z2327 109),(R Z6448 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z179,Z3564,(R Z7358 u16 16),Z179⟩,⟨Z997,(R Z4805 u86 86),Z997,Z997⟩,⟨Z1840,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1840,Z1840⟩,⟨(R u49 Z2526 49),(R Z6775 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3818,Z7481,Z353⟩,⟨(R u87 Z1182 87),(R Z4955 u86 86),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1996,(R (R Z5819 u56 56) u120 120),Z1996,Z1996⟩,⟨Z2777,(R Z6922 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u43 Z516 43),(R Z4156 u78 78),Z7650,(R u43 Z516 43)⟩,⟨(R u91 Z1408 91),(R Z5143 u78 78),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2210 43),Z6186,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3108 45),(R Z7036 u64 64),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3390,(R Z7294 u16 16),(R u1 Z38 1)⟩,⟨Z812,Z4702,Z812,Z812⟩,⟨(R u94 Z1653 94),Z5384,(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2360 109),Z6528,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R (R Z7394 u16 16) u64 64),(R u1 Z195 1)⟩,⟨Z1019,Z4866,Z1019,Z1019⟩,⟨Z1875,Z5736,Z1875,Z1875⟩,⟨(R u113 Z2558 113),Z6807,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z382,Z3875,Z7526,Z382⟩,⟨(R u87 Z1199 87),Z5016,(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2048,(R (R Z5848 u56 56) u120 120),Z2048,Z2048⟩,⟨(R u87 Z2831 87),(R Z6945 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z579,Z4229,Z7693,Z579⟩,⟨(R u91 Z1445 91),(R Z5170 u78 78),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u107 Z2233 107),(R Z6254 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3158,Z7146,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R Z7315 u16 16),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4741,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5411,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2480,Z6674,Z2480,Z2480⟩⟩,⟨⟨Z258,Z3707,(R Z7422 u64 64),Z258⟩,⟨Z1036,(R (R Z4899 u56 56) u120 120),Z1036,Z1036⟩,⟨(R u109 Z1936 109),Z5762,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u60 Z2648 60),Z6844,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z398,Z4016,Z7581,Z398⟩,⟨(R u26 Z1260 26),(R (R Z5052 u56 56) u120 120),(R u26 Z1260 26),(R u26 Z1260 26)⟩,⟨Z2080,Z5972,Z2080,Z2080⟩,⟨(R u60 (R u26 Z2961 26) 60),Z6972,(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨Z607,(R Z4348 u86 86),Z7744,Z607⟩,⟨(R u94 Z1499 94),Z5206,(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z6292 u16 16) u64 64),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨Z3211,Z7191,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z158,Z3505,(R Z7336 u16 16),Z158⟩,⟨(R (R Z962 u23 23) u27 27),(R Z4769 u86 86),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z1775,(R Z5480 u86 86),Z1775,Z1775⟩,⟨(R u113 Z2509 113),(R Z6732 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z300,Z3763,Z7442,Z300⟩,⟨Z1098,Z4921,Z1098,Z1098⟩,⟨Z1976,Z5788,Z1976,Z1976⟩,⟨(R u113 Z2713 113),(R Z6900 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4084,Z7625,Z459⟩,⟨(R u26 Z1327 26),(R Z5082 u78 78),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6050,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u43 Z3016 43),Z6997,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4576 u56 56) u120 120),(R Z7817 u64 64),(R u45 Z633 45)⟩,⟨Z1588,Z5271,Z1588,Z1588⟩,⟨(R u45 Z2309 45),(R Z6346 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3261,Z7227,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3328,Z7274,(R u65 Z24 65)⟩,⟨Z753,Z4673,Z753,Z753⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z5308 u56 56) u120 120),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u45 Z2331 45),Z6466,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z183,Z3589,(R (R Z7376 u16 16) u64 64),Z183⟩,⟨Z1001,Z4849,Z1001,Z1001⟩,⟨Z1850,(R Z5508 u86 86),Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z6781,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z359,Z3854,(R Z7488 u64 64),Z359⟩,⟨(R u87 Z1186 87),(R (R (R Z4962 u56 56) u86 86) u120 120),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2020,Z5827,Z2020,Z2020⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z6928 u16 16),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4167 u78 78),(R Z7666 u64 64),(R u43 Z530 43)⟩,⟨(R u91 Z1412 91),(R Z5149 u78 78),(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2214 43),(R Z6232 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3117 45),(R Z7058 u16 16),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3399,(R Z7300 u16 16),(R u1 Z42 1)⟩,⟨Z822,(R (R Z4713 u56 56) u120 120),Z822,Z822⟩,⟨Z1659,Z5392,Z1659,Z1659⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6556,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3641,Z7401,(R u65 Z225 65)⟩,⟨Z1023,(R (R Z4872 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1886,Z5742,Z1886,Z1886⟩,⟨(R u49 Z2579 49),(R Z6817 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z386,Z3879,(R Z7560 u64 64),Z386⟩,⟨Z1215,Z5028,Z1215,Z1215⟩,⟨Z2053,Z5856,Z2053,Z2053⟩,⟨(R u49 Z2902 49),Z6955,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z589,(R (R Z4240 u56 56) u120 120),(R Z7711 u64 64),Z589⟩,⟨Z1466,(R Z5178 u78 78),Z1466,Z1466⟩,⟨(R u107 Z2237 107),(R Z6270 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7175 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3464,(R Z7320 u16 16),(R u1 Z91 1)⟩,⟨(R u26 Z894 26),(R (R Z4747 u56 56) u120 120),(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1731,(R Z5455 u86 86),Z1731,Z1731⟩,⟨Z2484,(R Z6700 u64 64),Z2484,Z2484⟩⟩,⟨⟨Z267,Z3713,Z7427,Z267⟩,⟨Z1040,(R Z4905 u78 78),Z1040,Z1040⟩,⟨Z1955,Z5767,Z1955,Z1955⟩,⟨(R (R Z2675 u120 120) u124 124),Z6863,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z402,(R (R Z4034 u56 56) u120 120),(R Z7587 u64 64),Z402⟩,⟨(R u91 Z1296 91),(R (R Z5058 u78 78) u86 86),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2090,Z6006,Z2090,Z2090⟩,⟨Z2978,Z6978,Z2978,Z2978⟩⟩,⟨⟨Z611,(R Z4368 u86 86),Z7757,Z611⟩,⟨Z1518,(R Z5216 u86 86),Z1518,Z1518⟩,⟨(R u107 Z2270 107),Z6304,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3235 u64 64),Z7198,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨Z163,Z3521,(R Z7341 u16 16),Z163⟩,⟨(R u91 Z971 91),Z4779,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1782,(R (R (R Z5484 u56 56) u86 86) u120 120),Z1782,Z1782⟩,⟨(R u113 Z2513 113),Z6758,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3769,Z7448,(R u87 Z329 87)⟩,⟨Z1105,Z4931,Z1105,Z1105⟩,⟨Z1984,Z5795,Z1984,Z1984⟩,⟨(R u113 Z2720 113),Z6905,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u26 Z475 26),Z4100,(R Z7632 u64 64),(R u26 Z475 26)⟩,⟨(R (R u26 Z1333 26) u30 30),(R Z5087 u78 78),(R (R u26 Z1333 26) u30 30),(R (R u26 Z1333 26) u30 30)⟩,⟨Z2177,Z6070,Z2177,Z2177⟩,⟨(R u107 (R u91 Z3044 91) 107),Z7012,(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4588,(R Z7832 u64 64),(R u109 Z660 109)⟩,⟨(R u91 Z1599 91),Z5276,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2313 109),(R Z6400 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3294,Z7233,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3353,Z7281,(R u65 Z29 65)⟩,⟨Z773,(R (R Z4678 u56 56) u120 120),Z773,Z773⟩,⟨Z1625,Z5368,Z1625,Z1625⟩,⟨(R u45 Z2335 45),(R Z6490 u64 64),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z187,Z3613,(R (R Z7382 u16 16) u64 64),Z187⟩,⟨Z1005,(R (R Z4855 u56 56) u120 120),Z1005,Z1005⟩,⟨Z1859,Z5716,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z6787,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z369,Z3861,(R Z7500 u64 64),Z369⟩,⟨(R u87 Z1190 87),Z5005,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2032,(R (R Z5833 u56 56) u120 120),Z2032,Z2032⟩,⟨Z2801,Z6933,Z2801,Z2801⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),(R (R (R Z4173 u56 56) u78 78) u120 120),(R Z7677 u64 64),(R u107 (R u91 Z548 91) 107)⟩,⟨(R u60 (R u26 Z1426 26) 60),(R Z5155 u78 78),(R u60 (R u26 Z1426 26) 60),(R u60 (R u26 Z1426 26) 60)⟩,⟨(R u43 Z2224 43),(R Z6240 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3137 109),Z7070,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3436,(R Z7304 u16 16),(R u65 Z62 65)⟩,⟨(R Z826 u78 78),(R (R Z4718 u56 56) u120 120),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u94 Z1665 94),(R (R Z5399 u56 56) u120 120),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6568 u64 64),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3675,Z7411,(R u65 Z232 65)⟩,⟨Z1028,Z4882,Z1028,Z1028⟩,⟨Z1890,(R (R Z5748 u56 56) u120 120),Z1890,Z1890⟩,⟨(R u113 Z2604 113),Z6824,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z390,Z3883,Z7570,Z390⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R Z5038 u56 56) u120 120),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2060,(R (R Z5864 u56 56) u120 120),Z2060,Z2060⟩,⟨(R u113 Z2934 113),Z6961,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z594,Z4272,Z7723,Z594⟩,⟨(R Z1490 u30 30),(R Z5186 u78 78),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2241 107),(R Z6277 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3195,(R Z7180 u16 16),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R Z7326 u16 16),(R u65 Z116 65)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z4757 u78 78),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1755,(R (R (R Z5460 u56 56) u86 86) u120 120),Z1755,Z1755⟩,⟨(R u49 Z2493 49),(R Z6715 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z277,Z3719,Z7432,Z277⟩,⟨(R Z1064 u23 23),(R Z4912 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1964,(R (R Z5775 u56 56) u120 120),Z1964,Z1964⟩,⟨(R (R Z2679 u120 120) u124 124),Z6871,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨Z406,Z4046,Z7593,Z406⟩,⟨(R u26 Z1310 26),(R Z5067 u78 78),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨(R Z2098 u120 120),Z6034,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨(R (R Z2995 u90 90) u124 124),Z6984,(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨Z615,Z4536,Z7763,Z615⟩,⟨(R u94 (R (R Z1568 u78 78) u90 90) 94),(R Z5221 u86 86),(R u94 (R (R Z1568 u78 78) u90 90) 94),(R u94 (R (R Z1568 u78 78) u90 90) 94)⟩,⟨(R u107 Z2277 107),Z6312,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3239,Z7204,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z167,Z3546,(R Z7348 u16 16),Z167⟩,⟨Z989,Z4789,Z989,Z989⟩,⟨(R u107 Z1815 107),(R Z5489 u86 86),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),(R Z6764 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z335,Z3795,Z7464,Z335⟩,⟨Z1114,Z4936,Z1114,Z1114⟩,⟨Z1988,(R (R Z5803 u56 56) u120 120),Z1988,Z1988⟩,⟨Z2734,Z6913,Z2734,Z2734⟩⟩,⟨⟨Z500,(R (R Z4108 u56 56) u120 120),Z7638,Z500⟩,⟨(R u91 Z1390 91),(R (R Z5095 u78 78) u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2199,Z6094,Z2199,Z2199⟩,⟨(R u60 Z3067 60),(R Z7021 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4604,Z7844,(R (R Z692 u16 16) u30 30)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5287,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2317 109),Z6412,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3312 u120 120) u124 124),Z7238,(R (R Z3312 u120 120) u124 124),(R (R Z3312 u120 120) u124 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40975 ok40975)

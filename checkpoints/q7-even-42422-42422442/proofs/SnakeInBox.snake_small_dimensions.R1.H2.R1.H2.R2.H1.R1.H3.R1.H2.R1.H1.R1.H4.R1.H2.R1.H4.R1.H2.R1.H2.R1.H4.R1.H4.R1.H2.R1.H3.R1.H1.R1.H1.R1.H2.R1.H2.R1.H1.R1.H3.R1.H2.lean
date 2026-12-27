import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s17863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12885426204) (lf 57349) (lf 57349)) (node (lf 130304812884109) (lf 74773770469384) (lf 130304812884109) (lf 130304812884109)) (lf 778271) (lf 3441009)) (node (node (lf 5033517067) (lf 6862999530218191224862) (lf 5033517067) (lf 5033517067)) (node (lf 35737953443865) (lf 12617416724) (lf 35737953443865) (lf 35737953443865)) (lf 1135037413930598572) (lf 1134993975837745182)) (node (node (lf 46731190509587) (lf 102266124697658) (lf 46731190509587) (lf 46731190509587)) (node (lf 175926222979120) (lf 114361826410544) (lf 175926222979120) (lf 175926222979120)) (lf 16980353213) (lf 1143993478645219344)) (node (node (lf 10773348927598900822020) (lf 9372080995515052818484) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 114363102478478) (lf 3211559) (lf 12482723864))) (node (node (node (lf 1089541) (lf 864791188308672540) (lf 1089541) (lf 1089541)) (node (lf 100617462112403) (lf 738678309214519308) (lf 100617462112403) (lf 100617462112403)) (lf 1990891) (lf 3359103)) (node (node (lf 95117487743115) (lf 918821191845249054) (lf 95117487743115) (lf 95117487743115)) (node (lf 9224227824150620029082) (lf 12617777200) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7449976913) (lf 13691805772)) (node (node (lf 1261038683667218452) (lf 139650057355316) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1026932878448541828) (lf 936853188714823742) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3162371) (lf 94567664254992)) (node (node (lf 127004935774343) (lf 9371873833230728282170) (lf 127004935774343) (lf 127004935774343)) (lf 5436448785) (lf 3391803) (lf 918836583665713176))) (node (node (node (lf 13221798021) (lf 113254932742172) (lf 13221798021) (lf 13221798021)) (node (lf 64324987412501) (lf 882808890587643918) (lf 64324987412501) (lf 64324987412501)) (lf 7449944167) (lf 107215269134360)) (node (node (lf 113810124955787) (lf 11275075624) (lf 113810124955787) (lf 113810124955787)) (node (lf 1135011022429913260) (lf 1062953976402378814) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 68727329415253) (lf 107214464090164)) (node (node (lf 1279038238836817932) (lf 138550948364346) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99740291179273090748661770) (lf 1071971067906293840) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3195149) (lf 11542954008)) (node (node (lf 31339370061861) (lf 139646433230932) (lf 31339370061861) (lf 31339370061861)) (lf 581655) (lf 3342663) (lf 139646433132568))) (node (node (node (lf 79790579942186610048679940) (lf 819749700785061918) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 34638441930791) (lf 130852622024724) (lf 34638441930791) (lf 34638441930791)) (lf 16846266603) (lf 13086916636)) (node (node (lf 114908697059465) (lf 1134999473396383784) (lf 114908697059465) (lf 114908697059465)) (node (lf 106115691405495) (lf 103365099716644) (lf 106115691405495) (lf 106115691405495)) (lf 16980599027) (lf 1144021520621748288)) (node (node (lf 104464276209806) (lf 138552290541646) (lf 104464276209806) (lf 104464276209806)) (lf 130306960629901) (lf 3440925) (lf 864777994168942616)) (node (node (lf 1342104577679573002) (lf 738665108900970504) (lf 1342104577679573002) (lf 1342104577679573002)) (lf 137453719077018) (lf 3359063) (lf 837761893560287260)))) (node (node (node (node (lf 77978150488493595035746308) (lf 786460) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1062952877763674252) (lf 1071960074534895624) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 1585320401457348688) (lf 3178869)) (node (node (lf 13624270987) (lf 819741999237611550) (lf 13624270987) (lf 13624270987)) (node (lf 34638576115755) (lf 90170691289124) (lf 34638576115755) (lf 34638576115755)) (lf 1957999) (lf 107214464712756)) (node (node (lf 46732801155093) (lf 139649520484424) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115624304800) (lf 114356189265968) (lf 106115624304800) (lf 106115624304800)) (lf 14093884496544902398014) (lf 864770297587531792)) (node (node (lf 125906229469349) (lf 100062001266742) (lf 125906229469349) (lf 125906229469349)) (lf 44535523156041) (lf 3244331) (lf 13825064984))) (node (node (node (lf 4630585349) (lf 864793387331960860) (lf 4630585349) (lf 4630585349)) (node (lf 133602945163411) (lf 936825693676109836) (lf 133602945163411) (lf 133602945163411)) (lf 1990819) (lf 3539327)) (node (node (lf 918828891648401546) (lf 1144001175227105310) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106115557187765) (lf 97867272749106) (lf 106115557187765) (lf 106115557187765)) (lf 7449747505) (lf 1597524)) (node (node (lf 2080612379) (lf 112162400469046) (lf 2080612379) (lf 2080612379)) (node (lf 98531217785703672605851654) (lf 1062957276816310340) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3285391) (lf 100065222246416)) (node (node (lf 1035927981061849222) (lf 1144016568389992506) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 114912858316945) (lf 3350935) (lf 1135009369000722456))) (node (node (node (lf 2617368583) (lf 113256140750876) (lf 2617368583) (lf 2617368583)) (node (lf 64324987297813) (lf 103363623419918) (lf 64324987297813) (lf 64324987297813)) (lf 7449927719) (lf 139651063988248)) (node (node (lf 927820697673220230) (lf 7084369471799921393704) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 35738356244511) (lf 747687701318516772) (lf 35738356244511) (lf 35738356244511)) (lf 13724904574675183108148) (lf 918841538581725238)) (node (node (lf 10478164980977407000588) (lf 113262583201856) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8634004080183119200394) (lf 3293455) (lf 102258473926680)) (node (node (lf 57727112224777) (lf 846753704886501384) (lf 57727112224777) (lf 57727112224777)) (lf 1007709) (lf 3391821) (lf 756691601501437980))) (node (node (node (lf 756683911430455428) (lf 1135001674701570078) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 93696104730989123407757334) (lf 103365099159572) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16040943819) (lf 107213927727134)) (node (node (lf 114909770817677) (lf 12886310976) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015911309471) (lf 91263223595046) (lf 105015911309471) (lf 105015911309471)) (lf 17114816747) (lf 1135019269370642508)) (node (node (lf 105563922088080) (lf 17046683732) (lf 105563922088080) (lf 105563922088080)) (lf 8707854109071898132620) (lf 3359007) (lf 1144001175226662936)) (node (node (lf 129205167038635) (lf 747672308155727880) (lf 129205167038635) (lf 129205167038635)) (lf 6510321693) (lf 3375457) (lf 927833887449874460)))) (node (node (node (node (lf 1597573) (lf 837768490630152220) (lf 1597573) (lf 1597573)) (node (lf 3288670225) (lf 7674728314962298044424) (lf 3288670225) (lf 3288670225)) (lf 106994141370981130044981282) (lf 3187075)) (node (node (lf 15944059559947) (lf 837756396941819934) (lf 15944059559947) (lf 15944059559947)) (node (lf 94905178124557991190806554) (lf 855774099891798052) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 69826438291535) (lf 13087703092)) (node (node (lf 83418980840616371454885892) (lf 100067638165556) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1614019) (lf 130849266532400) (lf 1614019) (lf 1614019)) (lf 17114816703) (lf 774706006990241808)) (node (node (lf 8412526040113757855906) (lf 864793389479493690) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 53331750412361) (lf 3195187) (lf 17046683672))) (node (node (node (lf 2483200005) (lf 1135009369000722460) (lf 2483200005) (lf 2483200005)) (node (lf 8929061900174174208146) (lf 1062952875548573708) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 7852630117) (lf 13087408144)) (node (node (lf 43432789811215) (lf 11544100904) (lf 43432789811215) (lf 43432789811215)) (node (lf 139100906021045) (lf 129753110380600) (lf 139100906021045) (lf 139100906021045)) (lf 7047094321) (lf 16912449571)) (node (node (lf 2080595987) (lf 138550679928886) (lf 2080595987) (lf 2080595987)) (node (lf 57729259970569) (lf 1071971073140834384) (lf 57729259970569) (lf 57729259970569)) (lf 3514795) (lf 9664462864)) (node (node (lf 22542605918217) (lf 927847081992372288) (lf 22542605918217) (lf 22542605918217)) (lf 696403) (lf 3506497) (lf 105559559241752))) (node (node (node (lf 91268995678343) (lf 138546787385372) (lf 91268995678343) (lf 91268995678343)) (node (lf 12617949362) (lf 91270202834964) (lf 12617949362) (lf 12617949362)) (lf 13282128667113555558440) (lf 107214463729692)) (node (node (lf 26939175854093) (lf 837761896110571560) (lf 26939175854093) (lf 26939175854093)) (node (lf 69823350956063) (lf 103365099257892) (lf 69823350956063) (lf 69823350956063)) (lf 2056315) (lf 918841538850160698)) (node (node (lf 10551960982613777399830) (lf 139650862661696) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 100344827939109294114947140) (lf 3277077) (lf 113254932381720)) (node (node (lf 57728185999369) (lf 87970057191432) (lf 57728185999369) (lf 57728185999369)) (lf 1007643) (lf 3408207) (lf 837756396002066460))) (node (node (node (lf 92368641532038) (lf 102265185058846) (lf 92368641532038) (lf 92368641532038)) (node (lf 12752183462) (lf 97864319909908) (lf 12752183462) (lf 12752183462)) (lf 8389501029) (lf 878301993499017246)) (node (node (lf 936836693155233932) (lf 1409108) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1144019871287689398) (lf 103365233934374) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 2072701) (lf 13087014996)) (node (node (lf 352291) (lf 837768492375031860) (lf 352291) (lf 352291)) (lf 100949364644900102929465414) (lf 3490079) (lf 1144006672784883736)) (node (node (lf 1053944578863022218) (lf 7674611221371986198536) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 8389369933) (lf 3490145) (lf 1144006672784883740)))) (node (node (node (node (lf 1204363) (lf 98962489376796) (lf 1204363) (lf 1204363)) (node (lf 32439284441139) (lf 936823497069035528) (lf 32439284441139) (lf 32439284441139)) (lf 1876163) (lf 3416479)) (node (node (lf 9887580933094851559428) (lf 9297996769550045495326) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 138001394393267) (lf 91270202916902) (lf 138001394393267) (lf 138001394393267)) (lf 131407344877774) (lf 13087752250)) (node (node (lf 3691192343) (lf 113261777895476) (lf 3691192343) (lf 3691192343)) (node (lf 97926681079912863791333380) (lf 855787295239290930) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17114833089) (lf 92368640737296)) (node (node (lf 10846928731713944436742) (lf 1135009369000837178) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 5436465169) (lf 3522871) (lf 98962489376792))) (node (node (node (lf 11074084997) (lf 105558753935388) (lf 11074084997) (lf 11074084997)) (node (lf 31339638579221) (lf 103364831592462) (lf 31339638579221) (lf 31339638579221)) (lf 15906676933) (lf 1597464)) (node (node (lf 9961593089371192508422) (lf 102265856147496) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 139101174472877) (lf 114361827065936) (lf 139101174472877) (lf 139101174472877)) (lf 1657385142991847472) (lf 878301994975412276)) (node (node (lf 10671579275) (lf 112162668904506) (lf 10671579275) (lf 10671579275)) (node (lf 12101532530700077006856) (lf 7674728344649111994430) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 3227913) (lf 9371810759746200797200)) (node (node (lf 57727649128487) (lf 1144019866924777536) (lf 57727649128487) (lf 57727649128487)) (lf 12544308438262509879316) (lf 3227973) (lf 1135019264605519896))) (node (node (node (lf 22541666230281) (lf 7084306415907579953182) (lf 22541666230281) (lf 22541666230281)) (node (lf 1499191) (lf 12617777172) (lf 1499191) (lf 1499191)) (lf 7315742763) (lf 13086818332)) (node (node (lf 10035389090457605734408) (lf 864783493874843688) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 69823216672799) (lf 103365099323428) (lf 69823216672799) (lf 69823216672799)) (lf 8523833459) (lf 107215269199936)) (node (node (lf 87971601793166) (lf 13690896460) (lf 87971601793166) (lf 87971601793166)) (lf 130306155323589) (lf 3424537) (lf 139646432673816)) (node (node (lf 92919873962120) (lf 1071931485487005704) (lf 92919873962120) (lf 92919873962120)) (lf 1810587) (lf 3391829) (lf 1134993975837704220))) (node (node (node (lf 2885787659) (lf 10603986974) (lf 2885787659) (lf 2885787659)) (node (lf 35737953558569) (lf 7785086996) (lf 35737953558569) (lf 35737953558569)) (lf 139104127590573) (lf 918841536971112478)) (node (node (lf 12013756563) (lf 864790096044884020) (lf 12013756563) (lf 12013756563)) (node (lf 1441187619047669808) (lf 12616925232) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1711436586065690716) (lf 1144052856904466556)) (node (node (lf 1400995) (lf 1135006070466052148) (lf 1400995) (lf 1400995)) (lf 131405666967755) (lf 3227941) (lf 11543412760)) (node (node (lf 130303739125901) (lf 74773770403848) (lf 130303739125901) (lf 130303739125901)) (lf 16913244364) (lf 3195235) (lf 139649520484380))))) (node (node (node (node (node (lf 90117) (lf 589852) (lf 90117) (lf 90117)) (node (lf 846771849111306380) (lf 936852085713534984) (lf 846771849111306380) (lf 846771849111306380)) (lf 1585320401457348688) (lf 3457393)) (node (node (lf 9597722763) (lf 810734799982854174) (lf 9597722763) (lf 9597722763)) (node (lf 11511056563710617616424) (lf 936856480001851412) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 1135037413930401964) (lf 1134993975838007326)) (node (node (lf 15944596496389) (lf 102266124795962) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953575613) (lf 12617318448) (lf 12953575613) (lf 12953575613)) (lf 1139548160517701820) (lf 711647907975233552)) (node (node (lf 99517413531813) (lf 7527136373262611120182) (lf 99517413531813) (lf 99517413531813)) (lf 1071971074416656526) (lf 3227943) (lf 12885426200))) (node (node (node (lf 872488965) (lf 100062001020956) (lf 872488965) (lf 872488965)) (node (lf 102816485367955) (lf 87970325856268) (lf 102816485367955) (lf 102816485367955)) (lf 1925315) (lf 3383707)) (node (node (lf 95117487743109) (lf 9298086841542593069086) (lf 95117487743109) (lf 95117487743109)) (node (lf 9224227824150619963546) (lf 10738270256) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7449976881) (lf 13826023502)) (node (node (lf 1261038683667218440) (lf 102266795671606) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 125357547602052) (lf 1071961177536184382) (lf 125357547602052) (lf 125357547602052)) (lf 3187075) (lf 1135001673762045968)) (node (node (lf 819747502366670982) (lf 102261024522298) (lf 819747502366670982) (lf 819747502366670982)) (lf 6510223433) (lf 3162431) (lf 927843783054671896))) (node (node (node (lf 1105927) (lf 6443040796) (lf 1105927) (lf 1105927)) (node (lf 31339638464533) (lf 936852086116188174) (lf 31339638464533) (lf 31339638464533)) (lf 7986815079) (lf 13086916632)) (node (node (lf 113810124955783) (lf 138549740404776) (lf 113810124955783) (lf 113810124955783)) (node (lf 1135012671898681516) (lf 129753110380648) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 68727329300565) (lf 1135014320561684532)) (node (node (lf 10478164980977407000588) (lf 139650460008506) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13893214411) (lf 8781713142954398154832) (lf 13893214411) (lf 13893214411)) (lf 3244301) (lf 229400)) (node (node (lf 57727649128485) (lf 1144052852273938516) (lf 57727649128485) (lf 57727649128485)) (lf 974871) (lf 3424585) (lf 138546787385368))) (node (node (node (lf 79791760605864921497911300) (lf 837764099294576670) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638307680295) (lf 10738368532) (lf 34638307680295) (lf 34638307680295)) (lf 15906726091) (lf 13087014940)) (node (node (lf 114909770817679) (lf 1144006672785342504) (lf 114909770817679) (lf 114909770817679)) (node (lf 106115691405471) (lf 1062952877159186468) (lf 106115691405471) (lf 106115691405471)) (lf 16980599019) (lf 13087014984)) (node (node (lf 106113677910161) (lf 139651802185806) (lf 106113677910161) (lf 106113677910161)) (lf 8707854109071898132676) (lf 3473693) (lf 927828389891653656)) (node (node (lf 1342130966965346338) (lf 846766899026231304) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 6510321749) (lf 3359067) (lf 864783491727163420)))) (node (node (node (node (lf 1106053) (lf 16912449564) (lf 1106053) (lf 1106053)) (node (lf 1062952877763625100) (lf 7231979435594699227144) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 193520556818512) (lf 3277173)) (node (node (lf 11476885643) (lf 819742000042917918) (lf 11476885643) (lf 11476885643)) (node (lf 11585104751532957909018) (lf 801730904363253796) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 8523735147) (lf 100067101294627)) (node (node (lf 46731190509573) (lf 11543511124) (lf 46731190509573) (lf 46731190509573)) (node (lf 1597507) (lf 1062963868517138480) (lf 1597507) (lf 1597507)) (lf 14093884496544365527102) (lf 79171279880208)) (node (node (lf 99517413499013) (lf 1135007169977778230) (lf 99517413499013) (lf 99517413499013)) (lf 53331750412365) (lf 3211569) (lf 688152))) (node (node (node (lf 1409392645) (lf 102259413696540) (lf 1409392645) (lf 1409392645)) (node (lf 133603213598867) (lf 882808890453426188) (lf 133603213598867) (lf 133603213598867)) (lf 8929278100447367282850) (lf 107212987195422)) (node (node (lf 918828891648401540) (lf 1134993975838244894) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106115557187757) (lf 1062947379332612146) (lf 106115557187757) (lf 106115557187757)) (lf 7315726417) (lf 786467)) (node (node (lf 1946378259) (lf 113261912113206) (lf 1946378259) (lf 1946378259)) (node (lf 40136939708425) (lf 1071964476071067716) (lf 40136939708425) (lf 40136939708425)) (lf 3293443) (lf 102264245534736)) (node (node (lf 1384489) (lf 9372080998813587701818) (lf 1384489) (lf 1384489)) (lf 14027440332) (lf 3375425) (lf 1144016568389681176))) (node (node (node (lf 9597689991) (lf 6443139100) (lf 9597689991) (lf 9597689991)) (node (lf 103915996995749) (lf 8707800029585975410702) (lf 103915996995749) (lf 103915996995749)) (lf 6912794663) (lf 107212987154460)) (node (node (lf 927828394254614662) (lf 819747497601056808) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823350956091) (lf 747687701855387684) (lf 69823350956091) (lf 69823350956091)) (lf 8523800691) (lf 107214598209590)) (node (node (lf 1279072873654419468) (lf 12885590080) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1679437) (lf 3522833) (lf 105557411463192)) (node (node (lf 31339370061833) (lf 7674476113383164837896) (lf 31339370061833) (lf 31339370061833)) (lf 761883) (lf 3457357) (lf 10603446300))) (node (node (node (lf 79174032212100) (lf 1144008873956327454) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015642841255) (lf 90167738400788) (lf 105015642841255) (lf 105015642841255)) (lf 16040943787) (lf 13087522846)) (node (node (lf 114909770817673) (lf 1409096) (lf 114909770817673) (lf 114909770817673)) (node (lf 140200551866551) (lf 103365233475622) (lf 140200551866551) (lf 140200551866551)) (lf 17114816699) (lf 1144026468625399884)) (node (node (lf 12886220944) (lf 16912449632) (lf 12886220944) (lf 12886220944)) (lf 8707854107422429315212) (lf 3408159) (lf 11274616856)) (node (node (lf 129204227498123) (lf 747672308692598792) (lf 129204227498123) (lf 129204227498123)) (lf 6241820749) (lf 3408225) (lf 92364614205468)))) (node (node (node (node (lf 1138823) (lf 864790088797028380) (lf 1138823) (lf 1138823)) (node (lf 4362477585) (lf 936823496263729160) (lf 4362477585) (lf 4362477585)) (lf 1892581) (lf 3219847)) (node (node (lf 42333143932939) (lf 7527109338470707314718) (lf 42333143932939) (lf 42333143932939)) (node (lf 105016045559987) (lf 882795697656070180) (lf 105016045559987) (lf 105016045559987)) (lf 140203773452495) (lf 12214255651)) (node (node (lf 1677910035) (lf 102266661453876) (lf 1677910035) (lf 1677910035)) (node (lf 1663171) (lf 1071986461069115440) (lf 1663171) (lf 1663171)) (lf 17114718399) (lf 6641539514444890226704)) (node (node (lf 8412490009117514285188) (lf 9298023806540972556346) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 5436465225) (lf 3227955) (lf 837768490630152216))) (node (node (node (lf 4630683653) (lf 1144016568389681180) (lf 4630683653) (lf 4630683653)) (node (lf 8929061901273685835922) (lf 8781587004781436207116) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 7315693637) (lf 13086457880)) (node (node (lf 43432789794827) (lf 94569274966056) (lf 43432789794827) (lf 43432789794827)) (node (lf 139100906021037) (lf 10738368568) (lf 139100906021037) (lf 139100906021037)) (lf 1657385143260479568) (lf 16912769148)) (node (node (lf 2080595979) (lf 139650191573046) (lf 2080595979) (lf 2080595979)) (node (lf 57729796874249) (lf 129754989428840) (lf 57729796874249) (lf 57729796874249)) (lf 3547567) (lf 138548129792016)) (node (node (lf 57727112241189) (lf 9298086860234290741312) (lf 57727112241189) (lf 57727112241189)) (lf 679955) (lf 3522881) (lf 1135012667535654936))) (node (node (node (lf 1122313) (lf 139646433230876) (lf 1122313) (lf 1122313)) (node (lf 12148162724) (lf 10737811476) (lf 12148162724) (lf 12148162724)) (lf 1925227) (lf 100066497314844)) (node (node (lf 44533509398541) (lf 864783492264230952) (lf 44533509398541) (lf 44533509398541)) (node (lf 34638576148511) (lf 90166933192740) (lf 34638576148511) (lf 34638576148511)) (lf 8523849851) (lf 1135014320964337722)) (node (node (lf 10551960982613777399822) (lf 688200) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100344827939109294114947084) (lf 3293461) (lf 5637373976)) (node (node (lf 92919941079177) (lf 74770012078088) (lf 92919941079177) (lf 92919941079177)) (lf 104576584825608356753915930) (lf 3457359) (lf 86866250678300))) (node (node (node (lf 92368641532036) (lf 105563719991326) (lf 92368641532036) (lf 92368641532036)) (node (lf 104465887019174) (lf 12616925204) (lf 104465887019174) (lf 104465887019174)) (lf 8389501005) (lf 878304192522305566)) (node (node (lf 1204243) (lf 1409120) (lf 1204243) (lf 1204243)) (node (lf 1144019871287689374) (lf 1062952877293404198) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 14020088513050675347548) (lf 139651063988308)) (node (node (lf 417827) (lf 837768493180338228) (lf 417827) (lf 417827)) (lf 100948774286038799349235726) (lf 3522847) (lf 1409048)) (node (node (lf 103915460059301) (lf 74770549178376) (lf 103915460059301) (lf 103915460059301)) (lf 6241755165) (lf 3514795) (lf 1409052)))) (node (node (node (node (lf 1597579) (lf 1135006070465789980) (lf 1597579) (lf 1597579)) (node (lf 92487031301390908245950482) (lf 720654015100207116) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1925351) (lf 3441021)) (node (node (lf 9887797105876965343236) (lf 9371783745845017919518) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015911276715) (lf 1062940782262845478) (lf 105015911276715) (lf 105015911276715)) (lf 139654017663182) (lf 12886237248)) (node (node (lf 2080563219) (lf 12080283700) (lf 2080563219) (lf 2080563219)) (node (lf 97926681115943859833552900) (lf 104466221613112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 2089153) (lf 11543904272)) (node (node (lf 10847144904496058220550) (lf 9298077849736501100602) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 53331750395977) (lf 3178809) (lf 1144013269854748696))) (node (node (node (lf 13221568645) (lf 105559559241756) (lf 13221568645) (lf 13221568645)) (node (lf 64325255864371) (lf 936836692953399310) (lf 64325255864371) (lf 64325255864371)) (lf 15906676901) (lf 107214463729688)) (node (node (lf 87420906365067) (lf 105564391079976) (lf 87420906365067) (lf 87420906365067)) (node (lf 139100905971885) (lf 12617777256) (lf 139100905971885) (lf 139100905971885)) (lf 7852679219) (lf 878307492533633076)) (node (node (lf 12550660251) (lf 113262180548666) (lf 12550660251) (lf 12550660251)) (node (lf 1663051) (lf 882809987549134910) (lf 1663051) (lf 1663051)) (lf 3293449) (lf 9372080975723843518480)) (node (node (lf 31338833174537) (lf 1135019264605683788) (lf 31338833174537) (lf 31338833174537)) (lf 679959) (lf 3260741) (lf 1144027563506122776))) (node (node (node (lf 40133852274697) (lf 756691605259616286) (lf 40133852274697) (lf 40133852274697)) (node (lf 34638441930803) (lf 104464342564884) (lf 34638441930803) (lf 34638441930803)) (lf 7449960491) (lf 5637431324)) (node (node (lf 88520417992845) (lf 9298023796645367906344) (lf 88520417992845) (lf 88520417992845)) (node (lf 11732417495893935570974) (lf 90166933258276) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 8523833451) (lf 918841539252813888)) (node (node (lf 104464343359642) (lf 13690994764) (lf 104464343359642) (lf 104464343359642)) (lf 114912724033677) (lf 3522841) (lf 94568603435032)) (node (node (lf 11342758024) (lf 103364831543304) (lf 11342758024) (lf 11342758024)) (lf 2056395) (lf 3424597) (lf 1144001175226662940))) (node (node (node (lf 5033271307) (lf 138549069316126) (lf 5033271307) (lf 5033271307)) (node (lf 35737953558553) (lf 104466221613076) (lf 35737953558553) (lf 35737953558553)) (lf 130307497500845) (lf 86867056025630)) (node (node (lf 11946639507) (lf 100067101442102) (lf 11946639507) (lf 11946639507)) (node (lf 175926223028280) (lf 6979780656) (lf 175926223028280) (lf 175926223028280)) (lf 1711436585663037532) (lf 711647907975200784)) (node (node (lf 1466531) (lf 1144013269855010868) (lf 1466531) (lf 1466531)) (lf 131405666967695) (lf 3260709) (lf 139649520484376)) (node (node (lf 103915460010125) (lf 7674647250169005228040) (lf 103915460010125) (lf 103915460010125)) (lf 794719) (lf 3309923) (lf 12080021532))))) (node (node (node (node (node (lf 90119) (lf 13690830876) (lf 90119) (lf 90119)) (node (lf 1062952877763674276) (lf 103363220668424) (lf 1062952877763674276) (lf 1062952877763674276)) (lf 1585320401457348688) (lf 3482023)) (node (node (lf 11476770955) (lf 810734800788160542) (lf 11476770955) (lf 11476770955)) (node (lf 11511025036863824265240) (lf 1071971067906097172) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 9298226494919463764140) (lf 1135014319085289502)) (node (node (lf 29139004497941) (lf 1144016571477246010) (lf 29139004497941) (lf 29139004497941)) (node (lf 12953575585) (lf 129754989428784) (lf 12953575585) (lf 12953575585)) (lf 2089087) (lf 9663905808)) (node (node (lf 95119098552453) (lf 864791189650931766) (lf 95119098552453) (lf 95119098552453)) (lf 130855776895118) (lf 3309863) (lf 589848))) (node (node (node (lf 1409359877) (lf 1135007169977434140) (lf 1409359877) (lf 1409359877)) (node (lf 102816619585683) (lf 103364831576076) (lf 102816619585683) (lf 102816619585683)) (lf 1925283) (lf 3408255)) (node (node (lf 112711552868493) (lf 86867861733406) (lf 112711552868493) (lf 112711552868493)) (node (lf 9224218816401005428890) (lf 129753110380592) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 7449944145) (lf 688163)) (node (node (lf 1261038683667202056) (lf 105565330604086) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1026932878448541828) (lf 104466222055486) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 3227907) (lf 1144008873016803344)) (node (node (lf 1035927981128999074) (lf 1135009369000935482) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 53331750363153) (lf 3211583) (lf 102260219002904))) (node (node (node (lf 1006706695) (lf 112155823800348) (lf 1006706695) (lf 1006706695)) (node (lf 64325255864357) (lf 103363623321614) (lf 64325255864357) (lf 64325255864357)) (lf 7047274567) (lf 13087014936)) (node (node (lf 711647915559436422) (lf 139649252048936) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1564735) (lf 10738368616) (lf 1564735) (lf 1564735)) (lf 68727329169461) (lf 878307492667850806)) (node (node (lf 1279072873654468628) (lf 12885491776) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15772262603) (lf 1071986461069115496) (lf 15772262603) (lf 15772262603)) (lf 3293453) (lf 98959536390168)) (node (node (lf 31338833158153) (lf 936823495659749384) (lf 31338833158153) (lf 31338833158153)) (lf 12618104422855913029654) (lf 3244363) (lf 139646433230872))) (node (node (node (lf 92918464454791) (lf 94568603779102) (lf 92918464454791) (lf 92918464454791)) (node (lf 93696104730989123407855638) (lf 801730896981164052) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15906726059) (lf 138551552344092)) (node (node (lf 88520417976457) (lf 12081004596) (lf 88520417976457) (lf 88520417976457)) (node (lf 106115691372703) (lf 1071960076413943844) (lf 106115691372703) (lf 106115691372703)) (lf 16980598971) (lf 138551552344136)) (node (node (lf 10805821584) (lf 786516) (lf 10805821584) (lf 10805821584)) (lf 8117504253868195217548) (lf 3490077) (lf 86867055984664)) (node (node (lf 1342130965958639626) (lf 7674584199774221926408) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 6510321741) (lf 3391835) (lf 92363808899100)))) (node (node (node (node (lf 1138821) (lf 17046683676) (lf 1138821) (lf 1138821)) (node (lf 35737416572945) (lf 7674701293364533772296) (lf 35737416572945) (lf 35737416572945)) (lf 843843) (lf 3252619)) (node (node (lf 13624500363) (lf 9297978755151535980574) (lf 13624500363) (lf 13624500363)) (node (lf 11585104751532957843482) (lf 90170691354660) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 8523735143) (lf 102266124582947)) (node (node (lf 46732801187861) (lf 139649520484436) (lf 46732801187861) (lf 46732801187861)) (node (lf 565315) (lf 1071971067906097200) (lf 565315) (lf 565315)) (lf 14093884494345342271550) (lf 1134986279256293392)) (node (node (lf 125906229502117) (lf 1144014369366736950) (lf 125906229502117) (lf 125906229502117)) (lf 5436465229) (lf 3309873) (lf 786456))) (node (node (node (lf 2483134469) (lf 102260219002908) (lf 2483134469) (lf 2483134469)) (node (lf 6863008549520194945170) (lf 936852085981970444) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 7852597349) (lf 1597475)) (node (node (lf 1171471) (lf 1144001175227203614) (lf 1171471) (lf 1171471)) (node (lf 139101174472891) (lf 12617777208) (lf 139101174472891) (lf 139101174472891)) (lf 7315726385) (lf 786499)) (node (node (lf 1946378251) (lf 12214501430) (lf 1946378251) (lf 1946378251)) (node (lf 57729796874309) (lf 114361826607184) (lf 57729796874309) (lf 57729796874309)) (lf 3318163) (lf 105562780467216)) (node (node (lf 26940786663461) (lf 9298077853035035983936) (lf 26940786663461) (lf 26940786663461)) (lf 114912791199888) (lf 3408193) (lf 927847081589604376))) (node (node (node (lf 11208302727) (lf 138546787287068) (lf 11208302727) (lf 11208302727)) (node (lf 103366241173668) (lf 8781587005880947834894) (lf 103366241173668) (lf 103366241173668)) (lf 16040911015) (lf 1335324)) (node (node (lf 1187857) (lf 7084387486198430908456) (lf 1187857) (lf 1187857)) (node (lf 35738356211743) (lf 747687705076613156) (lf 35738356211743) (lf 35738356211743)) (lf 8523800679) (lf 1135014320695902262)) (node (node (lf 1302559) (lf 12885688384) (lf 1302559) (lf 1302559)) (lf 42336231399437) (lf 3391763) (lf 4832067608)) (node (node (lf 57728186064937) (lf 846754804398145544) (lf 57728186064937) (lf 57728186064937)) (lf 1007691) (lf 3490125) (lf 810734797835190300))) (node (node (node (lf 756683911430455428) (lf 98966650126366) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 104465887019174) (lf 12616859668) (lf 104465887019174) (lf 104465887019174)) (lf 15772246187) (lf 878300893987373086)) (node (node (lf 720655664502898824) (lf 13691617356) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 140200551866527) (lf 91266444820518) (lf 140200551866527) (lf 140200551866527)) (lf 16846315707) (lf 6443139107)) (node (node (lf 303139) (lf 17046683744) (lf 303139) (lf 303139)) (lf 8707854109071898083468) (lf 3440927) (lf 864783491727163416)) (node (node (lf 1053936882281627786) (lf 7674593206973476683784) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 8389369941) (lf 3440993) (lf 92365419511836)))) (node (node (node (node (lf 1204359) (lf 98960878764060) (lf 1204359) (lf 1204359)) (node (lf 1369129474381381648) (lf 8707800026287440527368) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 1925349) (lf 3375485)) (node (node (lf 15944059559941) (lf 7600896314765679738910) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916399648939) (lf 90170691747876) (lf 103916399648939) (lf 103916399648939)) (lf 1144045712696983758) (lf 13087719478)) (node (node (lf 2080579607) (lf 105565196386356) (lf 2080579607) (lf 2080579607)) (node (lf 1613893) (lf 103366038847538) (lf 1613893) (lf 1613893)) (lf 140204511707326) (lf 7084261372214724771856)) (node (node (lf 8412526037914533249156) (lf 9371810782835944980538) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 6510223439) (lf 3309875) (lf 864790088797028376))) (node (node (node (lf 4630814725) (lf 105557948629020) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 103363622633486) (lf 1482805) (lf 1482805)) (lf 7852564549) (lf 107212987154456)) (node (node (lf 43432789794823) (lf 98967321215016) (lf 43432789794823) (lf 43432789794823)) (node (lf 106115557138605) (lf 104466222415934) (lf 106115557138605) (lf 106115557138605)) (lf 1657385143260479536) (lf 16913031292)) (node (node (lf 3959676955) (lf 105565599039546) (lf 3959676955) (lf 3959676955)) (node (lf 12101532530700077023300) (lf 130854501073000) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 3383707) (lf 139647641436176)) (node (node (lf 31339370061863) (lf 105559559405632) (lf 31339370061863) (lf 31339370061863)) (lf 64327135043605) (lf 3547567) (lf 1144019866924613656))) (node (node (node (lf 13745036271623) (lf 1144052852273938460) (lf 13745036271623) (lf 13745036271623)) (node (lf 103366241173668) (lf 97867272699924) (lf 103366241173668) (lf 103366241173668)) (lf 7449976939) (lf 107214597963804)) (node (node (lf 10035389090457605750796) (lf 7527136365566029725736) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 69823216705591) (lf 801730897383931940) (lf 69823216705591) (lf 69823216705591)) (lf 8389615723) (lf 1144016568389681187)) (node (node (lf 10551960982613777367054) (lf 786504) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 130306155323595) (lf 3375385) (lf 6442680344)) (node (node (lf 92919873962120) (lf 103363219980296) (lf 92919873962120) (lf 92919873962120)) (lf 1810635) (lf 3490127) (lf 86867055984668))) (node (node (node (lf 1138699) (lf 10603790366) (lf 1138699) (lf 1138699)) (node (lf 35737953558581) (lf 114354578456596) (lf 35737953558581) (lf 35737953558581)) (lf 139104127639725) (lf 878307491057238046)) (node (node (lf 3422724115) (lf 16912842876) (lf 3422724115) (lf 3422724115)) (node (lf 1581121) (lf 103365502369834) (lf 1581121) (lf 1581121)) (lf 1711436586065756268) (lf 138551552344160)) (node (node (lf 1351843) (lf 864790090139303988) (lf 1351843) (lf 1351843)) (lf 100949364644900102929465358) (lf 3178789) (lf 100067101294616)) (node (node (lf 95119232770189) (lf 103363220209672) (lf 95119232770189) (lf 95119232770189)) (lf 8389369885) (lf 3539297) (lf 100067101294620)))) (node (node (node (node (lf 1597587) (lf 1144013269854748700) (lf 1597587) (lf 1597587)) (node (lf 92487031319405306755432466) (lf 639588116121894924) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1990887) (lf 3506557)) (node (node (lf 9887797112474236461066) (lf 864777995511398430) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 7010609527555859234970) (lf 1062942981286101034) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 139654017630414) (lf 13087801408)) (node (node (lf 3691241495) (lf 12080382004) (lf 3691241495) (lf 3691241495)) (node (lf 125358017388738) (lf 12617318456) (lf 125358017388738) (lf 125358017388738)) (lf 2072769) (lf 819749699845537808)) (node (node (lf 100616656707719) (lf 9371864826031473524794) (lf 100616656707719) (lf 100616656707719)) (lf 6510223437) (lf 3227961) (lf 100062001020952))) (node (node (node (lf 11074117765) (lf 1135012667535654940) (lf 11074117765) (lf 11074117765)) (node (lf 29140480991253) (lf 1071944681774759950) (lf 29140480991253) (lf 29140480991253)) (lf 15369543845) (lf 107214597963800)) (node (node (lf 87420906365063) (lf 11274879016) (lf 87420906365063) (lf 87420906365063)) (node (lf 1135012671898730676) (lf 129754989854828) (lf 1135012671898730676) (lf 1135012671898730676)) (lf 16846315699) (lf 918841538447507508)) (node (node (lf 12550627475) (lf 12482936890) (lf 12550627475) (lf 12550627475)) (node (lf 5302231115) (lf 936853183077679166) (lf 5302231115) (lf 5302231115)) (lf 3326217) (lf 86863432089624)) (node (node (lf 57728185999399) (lf 9372081009808703979598) (lf 57728185999399) (lf 57728185999399)) (lf 778263) (lf 3293509) (lf 6443139096))) (node (node (node (lf 40134926016521) (lf 9371702681051725103134) (lf 40134926016521) (lf 40134926016521)) (node (lf 31339772796967) (lf 10738270228) (lf 31339772796967) (lf 31339772796967)) (lf 7181262891) (lf 10939432988)) (node (node (lf 114908697059469) (lf 92365419872296) (lf 114908697059469) (lf 114908697059469)) (node (lf 11732696719620923932726) (lf 90167738564644) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 8523833403) (lf 107215269298240)) (node (node (lf 855771900802187406) (lf 13825114190) (lf 855771900802187406) (lf 855771900802187406)) (lf 130306960662733) (lf 3375389) (lf 10603446296)) (node (node (lf 11342741640) (lf 936836692550746120) (lf 11342741640) (lf 11342741640)) (lf 1663131) (lf 3473749) (lf 11274616860))) (node (node (node (lf 2885804043) (lf 139648580960286) (lf 2885804043) (lf 2885804043)) (node (lf 31339772715033) (lf 114361826410516) (lf 31339772715033) (lf 31339772715033)) (lf 139104127393965) (lf 86867056287774)) (node (node (lf 15944596496403) (lf 1135007173199233078) (lf 15944596496403) (lf 15944596496403)) (node (lf 175926223028272) (lf 104466221613104) (lf 175926223028272) (lf 175926223028272)) (lf 16980598973) (lf 9663873040)) (node (node (lf 10773132748219717271556) (lf 1135006070466150452) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 131405532717199) (lf 3309861) (lf 12080021528)) (node (node (lf 130304812884133) (lf 103363220275208) (lf 130304812884133) (lf 130304812884133)) (lf 778319) (lf 3342697) (lf 12214255644))))) (node (node (node (node (node (lf 548875) (lf 688156) (lf 548875) (lf 548875)) (node (lf 1062944631225090188) (lf 1062952875280138248) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 193520556818524) (lf 3506545)) (node (node (lf 11476787339) (lf 6863008537417445982238) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 747687708834709540) (lf 1531963) (lf 1531963)) (lf 1135037413527748780) (lf 1144021518340046878)) (node (node (lf 46731190542357) (lf 138550008840264) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953559201) (lf 130854501072944) (lf 12953559201) (lf 12953559201)) (lf 14093884496544902529118) (lf 837748699420655632)) (node (node (lf 125905692598437) (lf 9298023804341949300790) (lf 125905692598437) (lf 125905692598437)) (lf 1712209) (lf 3162411) (lf 13690830872))) (node (node (node (lf 2483101701) (lf 1144014369366392860) (lf 2483101701) (lf 2483101701)) (node (lf 133603213631667) (lf 882782497342357516) (lf 133603213631667) (lf 133603213631667)) (lf 1990851) (lf 3506559)) (node (node (lf 918813498284261508) (lf 1134993975838146590) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 9224227823600260169882) (lf 10738368560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 7449944113) (lf 688195)) (node (node (lf 1269787) (lf 12214403126) (lf 1269787) (lf 1269787)) (node (lf 5302198343) (lf 107764756840516) (lf 5302198343) (lf 5302198343)) (lf 3252619) (lf 98965710602256)) (node (node (lf 1035920284480454790) (lf 1144016568389894202) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 6510223377) (lf 3244351) (lf 102261024309272))) (node (node (node (lf 2617319431) (lf 1144026463994478620) (lf 2617319431) (lf 2617319431)) (node (lf 64325255864341) (lf 1062952875682791438) (lf 64325255864341) (lf 64325255864341)) (lf 7047274535) (lf 138551552344088)) (node (node (lf 7600770206283894702214) (lf 6863008542915004121128) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35738356244535) (lf 129753110446188) (lf 35738356244535) (lf 35738356244535)) (lf 13724936101522781798452) (lf 107214598111286)) (node (node (lf 1279072873654468620) (lf 112163071557696) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 13758980235) (lf 3162383) (lf 100059182235672)) (node (node (lf 57728185999397) (lf 630578717843881992) (lf 57728185999397) (lf 57728185999397)) (lf 761931) (lf 3342667) (lf 1144052852273938456))) (node (node (node (lf 92918464454789) (lf 94568603877406) (lf 92918464454789) (lf 92918464454789)) (node (lf 93696104703966975552176150) (lf 90163711868948) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 16846282987) (lf 139651063988252)) (node (node (lf 114908697043081) (lf 12483657786) (lf 114908697043081) (lf 114908697043081)) (node (lf 140200686117023) (lf 103365099814948) (lf 140200686117023) (lf 140200686117023)) (lf 17114816755) (lf 139651063988296)) (node (node (lf 12886220958) (lf 16912449620) (lf 12886220958) (lf 12886220958)) (lf 8707800064226900869260) (lf 3522845) (lf 1134993975837704216)) (node (node (lf 102815948431499) (lf 738665112659066888) (lf 102815948431499) (lf 102815948431499)) (lf 8389402717) (lf 3318163) (lf 918826688060915740)))) (node (node (node (node (lf 1204357) (lf 819754091852234780) (lf 1204357) (lf 1204357)) (node (lf 4362477609) (lf 855758702970912776) (lf 4362477609) (lf 4362477609)) (lf 942187) (lf 3449251)) (node (node (lf 1155085) (lf 7084387480700872769566) (lf 1155085) (lf 1155085)) (node (lf 11585104749883086422042) (lf 103365100175396) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 8523735119) (lf 11543314467)) (node (node (lf 83418980840614172431630340) (lf 1144052855360962684) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 614467) (lf 129749620686896) (lf 614467) (lf 614467)) (lf 17114816751) (lf 1143993478645252112)) (node (node (lf 6641602578041397330052) (lf 864793388674187322) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 44535523155985) (lf 3162419) (lf 16912449560))) (node (node (node (lf 4630618117) (lf 102261024309276) (lf 4630618117) (lf 4630618117)) (node (lf 8929061901273753084066) (lf 103363489103884) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 7047258149) (lf 107212047613968)) (node (node (lf 43431850270727) (lf 9372080983420424912926) (lf 43431850270727) (lf 43431850270727)) (node (lf 103916399665325) (lf 10738270264) (lf 103916399665325) (lf 103916399665325)) (lf 7315529777) (lf 1597536)) (node (node (lf 3959660571) (lf 12214599734) (lf 3959660571) (lf 3959660571)) (node (lf 44535120437257) (lf 1062963873886077008) (lf 44535120437257) (lf 44535120437257)) (lf 3326211) (lf 9664364560)) (node (node (lf 31338833174565) (lf 9371864829330008408128) (lf 31338833174565) (lf 31338833174565)) (lf 14027440272) (lf 3440961) (lf 105558753935384))) (node (node (node (lf 11208351879) (lf 139646433132572) (lf 11208351879) (lf 11208351879)) (node (lf 103366241173668) (lf 90170691190804) (lf 103366241173668) (lf 103366241173668)) (lf 7047028777) (lf 1597468)) (node (node (lf 9346855575561) (lf 837761895305265192) (lf 9346855575561) (lf 9346855575561)) (node (lf 69823350956087) (lf 90163711967268) (lf 69823350956087) (lf 69823350956087)) (lf 8523800631) (lf 1144021519950659638)) (node (node (lf 10551960965571011592206) (lf 138551351017536) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 59928551661581) (lf 3178773) (lf 112155286536216)) (node (node (lf 57727649128457) (lf 7674485120582419595272) (lf 57727649128457) (lf 57727649128457)) (lf 614427) (lf 3359055) (lf 819741997224149020))) (node (node (node (lf 92368171745412) (lf 100066161770526) (lf 92368171745412) (lf 92368171745412)) (node (lf 12752183474) (lf 97860293378068) (lf 12752183474) (lf 12752183474)) (lf 1941613) (lf 819744752982736926)) (node (node (lf 936828446616682632) (lf 13825835086) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 140200551833759) (lf 91266444886054) (lf 140200551833759) (lf 140200551833759)) (lf 16846250171) (lf 6443139139)) (node (node (lf 319523) (lf 139654889193596) (lf 319523) (lf 319523)) (lf 1695823) (lf 3473695) (lf 92364614205464)) (node (node (lf 8633913990596238000266) (lf 747672311913824264) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6241820701) (lf 3473761) (lf 1134999473395925020)))) (node (node (node (node (lf 1597575) (lf 927840484519739420) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 8781587002582412951560) (lf 1466419) (lf 1466419)) (lf 1990885) (lf 3391869)) (node (node (lf 42333143965709) (lf 837756397747126302) (lf 42333143965709) (lf 42333143965709)) (node (lf 103916399648923) (lf 1071946882005975076) (lf 103916399648923) (lf 103916399648923)) (lf 139654017663206) (lf 12482723875)) (node (node (lf 1677910023) (lf 12080185396) (lf 1677910023) (lf 1677910023)) (node (lf 46734412161093) (lf 97864319959090) (lf 46734412161093) (lf 46734412161093)) (lf 2089213) (lf 9297870661063897497616)) (node (node (lf 8412526040113556504708) (lf 102261024423994) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 53331750412305) (lf 3359031) (lf 98961684070424))) (node (node (node (lf 9463472261) (lf 927847081589604380) (lf 9463472261) (lf 9463472261)) (node (lf 31339638579237) (lf 738678309348737038) (lf 31339638579237) (lf 31339638579237)) (lf 6778560549) (lf 13087637528)) (node (node (lf 9961376916589078724614) (lf 100066832859176) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 139101174472885) (lf 107764757299268) (lf 139101174472885) (lf 139101174472885)) (lf 1657385143260282928) (lf 17047249022)) (node (node (lf 10671579283) (lf 12482838586) (lf 10671579283) (lf 10671579283)) (node (lf 12101532530700077023240) (lf 1071986466303623276) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 3211529) (lf 7084387473004291375120)) (node (node (lf 26940786663433) (lf 1135012667535818816) (lf 26940786663433) (lf 26940786663433)) (lf 12544200348022960848916) (lf 3178821) (lf 112156629106712))) (node (node (node (lf 40133852209159) (lf 92369580261406) (lf 40133852209159) (lf 40133852209159)) (node (lf 12617949348) (lf 10737877012) (lf 12617949348) (lf 12617949348)) (lf 7315742795) (lf 107215269134364)) (node (node (lf 10035389090457605750792) (lf 864783493069537320) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 69823216705567) (lf 801730901410463780) (lf 69823216705567) (lf 69823216705567)) (lf 8389615675) (lf 1144016568389754938)) (node (node (lf 105014166282383) (lf 16912449608) (lf 105014166282383) (lf 105014166282383)) (lf 130305886871693) (lf 3408153) (lf 138546786828312)) (node (node (lf 11342758052) (lf 936823494652624904) (lf 11342758052) (lf 11342758052)) (lf 2056413) (lf 3375445) (lf 86867861291036))) (node (node (node (lf 1006739467) (lf 10603888670) (lf 1006739467) (lf 1006739467)) (node (lf 31339772813337) (lf 130849266139156) (lf 31339772813337) (lf 31339772813337)) (lf 130307900154029) (lf 107212987498526)) (node (node (lf 82814444134824463330082835) (lf 17047060606) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35738356228145) (lf 103366038798384) (lf 35738356228145) (lf 35738356228145)) (lf 1711436586065756252) (lf 139651063988320)) (node (node (lf 1368227) (lf 98962489638964) (lf 1368227) (lf 1368227)) (lf 100949364644900102929432590) (lf 3195173) (lf 102266124582936)) (node (node (lf 130303739125925) (lf 936823494652854280) (lf 130303739125925) (lf 130303739125925)) (lf 16980353229) (lf 3162467) (lf 102266124582940)))) (node (node (node (node (lf 7158066364012550996100) (lf 837769590141796380) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816619602099) (lf 846754804666581004) (lf 102816619602099) (lf 102816619602099)) (lf 1892547) (lf 3539325)) (node (node (lf 9887797112474236461060) (lf 9371810767442782191646) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 9224227824150620029098) (lf 10737877040) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7449976937) (lf 1597512)) (node (node (lf 1261021641035644936) (lf 138550545711156) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 112163408068740) (lf 12617416760) (lf 112163408068740) (lf 112163408068740)) (lf 17047716032) (lf 837764098355052560)) (node (node (lf 127005875314855) (lf 9298086856935755857978) (lf 127005875314855) (lf 127005875314855)) (lf 53331750395921) (lf 3359035) (lf 864793387331960856))) (node (node (node (lf 13221601413) (lf 1144019866924613660) (lf 13221601413) (lf 13221601413)) (node (lf 64324987412517) (lf 103363622862862) (lf 64324987412517) (lf 64324987412517)) (lf 1892455) (lf 102258473984024)) (node (node (lf 113810124972175) (lf 11274977320) (lf 113810124972175) (lf 113810124972175)) (node (lf 1135012671898730668) (lf 130854501482606) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 16779206834) (lf 107214463991860)) (node (node (lf 12550627467) (lf 12483035194) (lf 12550627467) (lf 12550627467)) (node (lf 7181295691) (lf 1062963868517335120) (lf 7181295691) (lf 7181295691)) (lf 3178765) (lf 92361661317144)) (node (node (lf 57727112241161) (lf 138546787385428) (lf 57727112241161) (lf 57727112241161)) (lf 974919) (lf 3342661) (lf 138546787287064))) (node (node (node (lf 40134926082057) (lf 810742501530304542) (lf 40134926082057) (lf 40134926082057)) (node (lf 65424767508531) (lf 129753110380564) (lf 65424767508531) (lf 65424767508531)) (lf 16040960235) (lf 5637693468)) (node (node (lf 88520417992841) (lf 1144006672785244200) (lf 88520417992841) (lf 88520417992841)) (node (lf 11732696719070832541726) (lf 936852087592583204) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 17114833147) (lf 107215269396544)) (node (node (lf 104464343359630) (lf 13825212494) (lf 104464343359630) (lf 104464343359630)) (lf 130306155323533) (lf 3391773) (lf 837756396002066456)) (node (node (lf 1400875) (lf 6125057697579801018376) (lf 1400875) (lf 1400875)) (lf 2056347) (lf 3490133) (lf 819747494782369820))) (node (node (node (lf 5033287691) (lf 6715425577628246376478) (lf 5033287691) (lf 5033287691)) (node (lf 35737953542169) (lf 130854501072916) (lf 35737953542169) (lf 35737953542169)) (lf 1135037413930598604) (lf 107212987596830)) (node (node (lf 46730922074131) (lf 1144014372453990454) (lf 46730922074131) (lf 46730922074131)) (node (lf 1441187619047669808) (lf 107764756545584) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 16980484285) (lf 1134986279256260624)) (node (node (lf 10773348921001831055364) (lf 1144013269855109172) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 130855844045002) (lf 3162407) (lf 12214255640)) (node (node (lf 130303739076749) (lf 936823494652919816) (lf 130303739076749) (lf 130303739076749)) (lf 1040479) (lf 3285391) (lf 12482723868))))))
set_option maxRecDepth 524288 in
private def p17863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x9ba2a9c3ff099e0b3c28445418bd22d3a29ac3ff099e0b64284452985d22d5a291c5090a43188431185ab05f504fe1f3813f0c2e18642f5840688d704d426b8401023a0864169828b0b4218642b5815088c7186430b445388020b2409a81508883186c21083b8887f17ac5a7442d8bbe17cc30e84f6884b13dc1008b4e8843183c2ed441b87620ee45b48b4e86c30ee409085d90c32155a14cc1510786142214ac3b90bb6183c2b081448403175430b41fb843e0b0a0f1c5f30ae107865b18144832f18642af4189859a11e417d817f8ad2055e31185aa827f134c27b40f9828a03162b486230ab902ae09c815a806b00d40bf40a988d6125a041c421084a03e41184043884a106c02681a6800f001c0cb81d516fe27fc4f289f70382010c50682f703c2280a021c19713da02a45bf81890aea18444ff800713ca27dc0e080ab13e204fc50b81d51162078c4e7857f02da055c0f0820508be010c0cd843f08c5010e0f189cf13fe001c4f289f70382065c0ea80ab116202a45bf89ed031215d430889f1027e285c0ab81e10406020c2bb86130b1608540668043018902ae0f180ab139d078e0cb89ed16fe06242ba86110afe27fc00389e513ee07040b680490336111c509419781522dfc0c485750c22161c0bd800713ca05b40fd8a0d04d6078c0cb820103e2273c4f8807d142e11340ee81a48403013c0ee81a283f727fc00389e513ee070417b8b7f140607740f0c8b1116a0ad445d40ab815205ec0438b6d093a2d2a054c295140602ac50689f7000e27944ff82f7050e07040b68299052e2dfc0c485750aee184430985870b1607845c182151396285406681fb040202a20c4c9ff000e27944fb81c10311022e04583e081570a4c50140a9815200340554189800e27940b6818902f90d5e083877280fb116c03e81e485e70c341a7831a818b14a406242838bce16f20fdc35706c20f820f1c17b083610840d480150465065e0bd8013003206a420e82328313001c4f2803113ad04fe224845b0a41008603b80d10131001e5018007142627dc0fe8b84800f2dfc4728541031227c4003845b142e113422989ff1406092c4fd819704b6118c506400794062dfc4728a13049627ec0038441142e110c4e28021141a144c47b850d0c4214d42f4840b11e5008601089ff031227c40b881ab16fe27dc17b8b7304b6078c1418b770b0d001e501813f0496001a09fc9ff13ee04fc50682f714062dfc17988f8832f06244f8817116fe275c50c80f5097607ec0cb413f8a82280c09f800793f6284c0c489f102e2275c50c84bb085a065c29185870bee07940038410832f284c2168b7f0c12154c264413f84d6065a09ec13f027a007a2adc043003d15060ed80208a4305c42bf8587033600140f244858c261502179c30713b907be290800882af0bd44ee81570a260bca0c4c189010a021c4e58b8113ee03bc4e780d10e3506264fb8b87004212140c48b8102ea11940f784810562280a299c0d1042912165c084848a53055c4ee448596fe239212ec30d086a0ed418d41fb8a46163c10d40218042280a0c9c6110b1d064609185330ab506362c9860d0b11008650c89f713ae27fc01081fb16e2284450983b5039a22ca010c021049627ec4eb8a1916fe05d44e5802b031a2dc4508830d086a0ed40c8831b069609741a78a15087611940c98485001a0ac40f7425d939606345b88a11143210d401089d7076a2dfc12589fb097605d44f885830876064c0058b7d00f200844eb824b13f603d450c84bb02e627fc5bf81750b0e163c0f2821b08b6097450b89ed089a069a0c8c4bb0b7614a430584c8831b00844eb802b049627ec0b981f303fa062c0c682b513e2285422c807903ca161c291853f03220d2c1a78a11064b0c44192419193ee026c1098211117500864fb8b89143223b45088435061a05d40c8819503e607ec0fe802113e2272c50a89d702e201e422c834f076a079418d85870c2216da5c6c04f034d2e2e308857e91db05d4020843d0329160e50889cb142a0d9c1a788ec8a4f149c2c14b7f96fe275a5c4c43b170f284c5c2c4ad14290a5614a89f0970711640f144638a26125a230c47f08c2118c1f04b8183e6280a5bfc9ff048e28620f0c07903c12dce1448b7313f52df6291860909912dee23281ec96f3163c5bbc6110b352dd62c8853e832f05d4125819686430c44020843d0641154e1da8a110a5b0c44020843d0645043e087852d0aa52dce1258a028b2318442c3436d8c2616421b3c36d07aa0d9a2a2c5e70a8916e630685b896e305d4020843d032515e63068578852b0a545014487810e08b623581ec832f0a4c116822f001e105c0cb4483890610542434b6f8c4615a25b6c08708ca07c25b5c46b093113be27784ed085511a65ac81610272007a233c46908ce0f825b4c5eb16cf18642ec4b6587d2050c2028b638abe175630c85ea8a6314c42ea43bd87860ef428444bd89d612f41184b6193d227cc0de89f8893b11ac0f8449b893a106c24d4b5f8ad2188c2aa4b5d8a122d6e2b885f30c4d0a7e097828a853b0a7c1ef829c96b304dc0b04479880204a45a9447588ea11e42154b578276056a5aac30d07460e7418c4b53859a2d325a8c4a509422cca5a7c3fb07c6101a5a6c11d02a12d2e50b8a15094627da5a4c3fb074e102a5a3c16d02fd) (ReplayFast.packedGroup 6 0x2fae5b18406947702c451d4be989d6145227bc19708c613da5f3c3cd06a52f96094814497c70e14071837e97c3273c2024bdf867a0f4a5eec0b102a51816193860487370f8c1cd83170c0d2f6e191843906d12f665b2850297af1394158850288af115c1e94bd5844e12fa5e9c4cf142114be297800897a3174c2f74bcf871618125e6c2d3026a2d4a5e5c3cf029d2f26177815a96331224283433986720cdc1da8b1897870fb408484c507712da6177826e96cb0f6c1b5453585de1452279c4d30a0d11c61e6850688cf2dbc2bf8535169908b6043822c86fb11c4279434988ce0df41a4431f80760c7a5a5c1150252053a541c3e9080e04a42f48b6f029d285e2c184068bbb0c5c1db83510b921772303c3b716ce14c62f5840489670dc425985310c0d2846269850889ef2e8427b49ff862e2a0a459c33d06e5188e1e783728c3310145b483b88c2714ac2e2461187ea185a234c0df00ce11a20cec19d04e1183623984b28a9f07bc2a74605867a0dc22ffc3e9080917f610f826c8bf717e404d435586aa0f822fcc5250a85100e13e84028bef0ff45e1442587ce10922f9c3fb13fd03e620080f88bcf0fbc45945e587f628422f1c3fb16c9106e1f1841a8b970fd45a5443387f6285a01ac43700690bce21982f282a710040a9419982de0662205c3fb0815086e0b9821a843b05cc10e419b82de066a0f2c17103c90c66186831886370c3418d418182da06021b9c3fd06e50ee61d883b88a130ffc284414f8802053a0aac40102a9142e1ff850a8a0f0ffc283437787fa0dda1b8c3fd06e10dd61fe837482fb05b40be45658be61592292c60d0a4914e630685388b3b18342ce45c18c2617022bbc6130aed172630285ca8a9b18642a640f78c3203da2d4c6190b910f4e31183d28b3f188c2cf452f8b5214ba194c5a90651171e2d485fc8b7f16a42df45498bce152229dc5e70a7515462ff85508823184420841ef8c2207ba2d1c6110b45151e3088546882317dc20845c58bf610422e0c5f908210f4e2f183d28a9b17941e943418b8a0d02297c5c706810ca62e0832881ef153407b40098a5e0022292c52500112d6e1fd8b5a96a704740a8c40102a110161fd84048a1b0ffc286425d88022d4a019c03304b901f60b8807c971b05dc5c64b6d82f22db25e3c44d16d512f60bd84bc893b05e424e419582ea065218ec31106390c8e1888322831f05d40c741a982ee06a20d3c177034d06960bb81a4834705dc0d1434986260d2218fc311063d07c60bc81f083db05e40f649fb800e27ea118c17b046108ce0bd8232845f05ec1174bc585d22e4a5e1c14f079e0dca201c11907f6048c4fb8402832306442fa4037806e01a25c3c2ef170d2f06123824915b111062628440973b0fec13e8b9c8c030fd44e24295898a0a522e1c129139512e625c86010b85173630e85f30b9911061d883f509ee04342204a1387f6284a5dfc0bb017a007a14ac3f50529101e1fd8406977b100408a815085f30fbc08389c482af055c17c44e389c613842154bbb87b20f7c281460f8c1e170a092c9f7024915662ac860f0b5e0bea2dac5f5138a159e2da85668c43188c1ff86210a112ee626e83ff05aa133c2844bb787d213745dac12f05ae0a625d9c4dd05aa2dca1dbc3b1076d2ec604b8146975f041c1b04bad864e0cda5c7c3f3171d18063078600973709e45cd4bab85622d7a14ac10d05292ea60868144974f09040a2452b8012179c2954ba587d204a4501c401140508b60bc822c974704540904b4d88020b645a645df8be6177a2a5c5b50a95173e31185ce8bb7139415885da96f705e45bd4ba187a20f240a24b9f824227c42d746038c0a180a5cec11913fd121e24389e49737083c17f4b6195da07445b045f18be217cc2d883009733041c0a2417f8592045417d817f08a52e5e1fa810516962e5647c8120890f13ac175813b090e2e4a5aec3ff16b9148e1ff8522972704ec0b04b91825e2d2a5c7c09702852df61fd83e709a62df25aecb5d02a12e260ab82fc970f0f640ad4b8585d6157a2f0c4d70859168630c85a08b2f188c2cb43c58c4617841e2453587a214d22d9c5b50b65174e30285d2970711cc04b83529703016c0914b7f820e04824e5c40105b2272a5bec5090b06101a243c48705452dde16382fa96e7086414f4b7185da2d5a5afc21f04a12d6e1d18402969704140a24b198782047a50cc05b023d272e26989cb1699285e1d28404942b0b8c5ab4a1387d2101a508c5b10be617c42034a03880e04542fa81510ae716d42b949ff87d2101c09089f78bda27c6307855893972d6c29a4521859e14842a9415782ae18822eac3ff07d2272a2b4c5d50ad127b61bd84988b0f13a4273842a8ae315c42c382fc93cb13ac176851493bb0ea41a1836488130f9c1fd85ab0bd2185417e8409095e13e24e7c5f30be1272e2c78406938b04bc0a248f9832e155a07cc129022a03e40a8407396be0482038c11508a5002e038800b00e522d613d82fa9167041c14ac3b1052922c610f829c8c2f135c27b460b84322c622edc21f0541176613b826485330ffc14c45d58c4617a22dec2e502b50a6620385e90c4615a43108298827f0ffc09f45bb827202ec0ac436187620d822ccc5b50b31164e5a7858f85f616262f885878be616c22c1c5e90aff188c310455f843e)) (q (ReplayFast.packedGroup 6 0xfc427c83cd06a1321610987289907084c37e4c81841e0c0263fc7fb18fb041c3be48b3871622ca63dc2eb17d131e6293854298ef1e94639877898eb0b443c84c73843e093a638c48917d1314e18b89a4885b04242164581841e23021b6c58106da08721d5c2cd125d0de61bc83aa8523107c211831318a505ce2bf850c82e305c40b9829098df060c12b408d811a07c2636c17502f2080a635c217051d31a60c1820a98cf0a6c1014c6588760652631c46503e1318656a850c98bf11bc1044c5d833e076a62dc96d05ae24fa5f3c2010c2d2d6e27c83c917cd13d623984f483ab060c0ea467187ca2d6a330c6250cbb168414546558cba198400f46538caa194c00f466f8cde19c400f468d87d61a325fac3e9180521a61f8886897630fcc5d8452f823214ba212c4c5084918661f1861895cf091c57343b385d62fd207bc3b301ed0d06187834098b3134c2a945db85d2176a01ac16d00690bce01782f28c0f0f8c3034c57842e0a3c0ef82090496081a609c48f1826142a5f6c10d17d90a6626982d105310eee1c8832706e10d265b7840109ae114c09a83bb07a502261f0808906910a5614a83d10881315609d84e507ee0f825a0c13b02b12cfe26e8b16885b131421649e9899e27a253ccb3f1612128c5a04a6b829629e411b8a6a98a7125c1c24c51815a014c07649df891e1ada0d8c9df0361313e16b8509189b0f0c0a84bdd85ae2f72625c5ff16c62e42624c109020a198227dc18303b9093e1578183049d13d627a83c909f5160e50985831771311e202856902a531161e483d114051ace35986b50855310e0bd8179054907e604281f8988301340344c3f826a2ef261ec063187714ec2be4c39867a134c58b4c3784fa01ca22cc45903c9068e02781a2976b2ed43e54c358f9620345dacbf70ffd15e602681a282fb15e40be485f90be0262224c3f509ae2ed2023c04708911056192841503e130ce026844d034d032e02580ca98630334053419b8092066a224c449033530be23b842a888f0124223819a985b04a41f481429857123c2854c2989a61232613c44d171905f6016817c95cf090c57349ed88be11344f64c25872a0dd2611c45f08fd305e0278c1697eb0abc5fa4c21878210142b4815097c30b940b1815e962f0e542478ad50a0e0efc2028ad797a20dc256acbe10c4d29be1f4858f8b1e101a4f4c3a30919279e0f88202836306c456d8acd0376279a0d8c1b1035e07144f741b1940206c457749e18c0617ba4efc9e1038606e40e789de93c327840e481b313d1278653789e094e3152c2fa4531832e14c2537c1bf159129966038b908297052c5378ad7048e2992537c245048629c20a5cb1714de092456a414182820f2c0a543c7878e101260fc3e5080930761f28c1b873a101260cc41f0846126260bc1a9089a1452601cc03080d1c7e38f85ea982b0f9c2024c13879a0dc2608c0a50411303e0b083dd07012efe09b8bbf02bd30160338065003d2ff61ca848c97e70f6c1b14be5827605725d9cbfd16a52ebe2678b7c826f04dc0ad4b95898a106a07dc13701f52dee08a85a4801302540044b6d820a0fa45ca8b90921f04642f949098716241e19e837480e7041c094807292032ecc2d08625177123fe1f78119175d23f623784f891f704a45de486988e6135c27c436182120d82039c11d00e62d4a216c42d07712196274851490bf15e42a145e187da13142f08bc28e4b080c5b6820a8e4704540398bbc8e430f24203471f8b520d4a38ec38706fd123624684048d1f0464090468d862e0eda345c2d912590d861f6836083f307e45bd41e983d210aa2ccc5990c51188609783f5028d17061d384048b7f0fa45f245a5820a17ca297c1051809123631085e8887f065c21f448b820e17ca1b0c119098a0d82194c3d30ab9002604b8091063216fc00442db861a15fc1f783b1025e13740a183d30a0e00bc03d834d091e122c297405591d214744788773181e1fcc02a88f311d2284c2f5832902c623d44748a130bd60ca41f7810716ce0ee41db8435061a17b44f881970bd215fc12c860117861304246868d0e3e146c48784d30b4a0b6c08f45a580b62402246c2e504de087c4724329820e2d9c0cb88690c022f0c4318bf910bd015660787f311e6041c4748a130bda27c4432805511fa1c8c08c811f00b6241a02ac8e90a360fbc0838a130bd6065c0a283ef020e284c2f58b67077213040cb8601076e10d418685e90afe0f4402a868b0e3a23fc19482db87862df4283848d091617042d282da8653041c50985ed13e2047c02d88fa80ab04b409583d1020e0fbc50985eb16ce0edc18685ed13e217a42bf83fb0762046408f80290e42016c02a89090d1e00242678507078a123424783288e431c94608872090cb0fbc0838a130bd62d9c1db85ed13e217a41fd83b1019a058c5f98861023e146c43588651823133c19583c4981f23c43f98c0f0ee5243e48786011209303e4798c0d820e2fb61f78bec981707845094c098c02301e5b18a1286c309dc1b04c0584ee0482601c4670bd130062fa854b01ad2ffe1f1840497fb15a45a74bfb898a185a5fcc2e10abd176e09d85da97ef04d416b84dd05312fd610f84eb05412f2e0588bcb06e9053e058814e97e7046408a871d02c621825f8c05908052d360948b4c97df04a40a84bed97ca) (ReplayFast.packedGroup 6 0x15043ff4b6d94262db42f6858313e214bc4894b6d8232250c490827716d933f60828a568ba70c0c28e8bb105c60b9c2e9894112de160c40545d397620b8c17382c50ba61e043c88bd30c4a16843a188c596ee085c12845d385ce058c1f38bb105c6304c4a1880d09ae284c2f58aad032e118c13e862109f2231404785d311ed304e5d882c5175d2ec61728bb10a3a24c25d8c2e50efe0b8c49183e70ffa101c2f581970c02041c49642ad855a0c225b1c627139e284a390c12f0cc3137433045f9872a123c29045d985f616ac2d785b10afe27c44e787210241166616a8541899e15045dc41af835e2bea263c31b19be10d426341fb978a04ec63d84eb03f515062cc811904321762243cbb108e10e6604b847116c60502168c2d10a810a9e2bf85cf091e0e64609422d8bf202620fdc487045a07ec1534b899712142a67dc2a919a533e613f8109174533de1f78b9891ff09ec47f4cf58252179a062c1290b7e03140a84bb196c62ec2679c41d19e308c41374b7f85f223e45bf4cef95de070c5744ced80be048a391c1290e452fc61cf8bf097bb0fbc5ee460b858e182a5cbc129022a2e5a660c247153d08361068cc099d709fc2d24ce987d23292286c54501350b46168850c99cf0b2c53745cd8b9a1a32672cbc907be14d2671c21314a501ce166827b00e503e61f78107059203e2670c4dd0a1514862908bfe99bf041c1db4cdd85a22e920b9c1731425175e0228117023d17362eb85cf071116de2e684f88773058c184431b87de0ee204ac095012207bc2db831a82870fbc083814286530ffc1f783b1025e0be426e8328853304a414c4cdb857609422c4c17b0b11336609a8a0299af17ac5b38bc297b30fdc23e8bd899ab04ec27582ed05452de611d8b78824b04942034cd385c20c22668c0cf023d0cd61a8849f06692f2e5e5886f058e21c2144c93510e60b4c49242638512098c4914c1f85d2157a5a8cc1f16a22cb424f8b2e983f2cc459a84ab166d2f0605f8be0963f29cc5e08b1e831309d40c44ba987de2ea25ebc3f708fa2f5a5bcc28516f2333a1dfc3bf0a0d08061008c1e992f04146044c0b820a302a330c2190cc22ee25bbc4d7053d132613a82fa882309fc20884c88b130b2c17d4253842e094a2bec18303ad15ee26983c68aeb133c1678c9e8aa30f9c2f28b768a430ddc2f443c784f61482141c27f0303162417d416d8716307c1e385e880d32ad464b8aac8027004c0068068806709240b6843503020ed418685750af615f40f78551050604440498032999f12ec10d4c3b805230ec0314ca18a2a0f7c0b04b7784f62dda632c2d101f11a3e13d868e988f123c1bb484587c60f941f48844987730ec01a49bb87e60fd44dd4a718252311a38fc33d071611cc38f840481ab11c453880d494cf3284533418f98ca08240c74ccd8c3a273c5ff453187e2025c29886209977021c0f8433787820cda60bcc1702c10dde2e7857f06ed2b6e1f68bdc959f01dc04d406f809a074c0374a95959e2b6c0dc8aca94cf2a2454681cd15290906533824115b9328665081c303822aba650caa3038e2a7a134c4cf04d12f7e08280f888e30f941cf8404878f0ff41f28bde874b0e941e3437786ee0dd41df84708adf0e5c2b78ca08ae30b3408e81290ae1308610985f10b811c8e083872297bb041c07c415585a2055230cc4c50c3105562bf8b6f02a915be2e78b6f0add17de65d85e90bed11b613f817e811b11b404642db87fe0b6a14cc3e705310dce16b813501620e5c5ee8c2106e52f9e1f38be719112c66108844f01ae0cdc05683bf16320e1264cc3e71931313e09a857f16de13746274cbf85a2123c28640a9889a02a25adc11d197d17de1cb840a877b2d6c2fa415582a605541e883bc88670e5c0588433064e17a41b985cf0bed31361ca84048a1b2dbc2bf850b0a1a0f4462647218e420ef2665c4d304ea1482664c20918ca080a663c5e9080933162b484049987134c27c4cc184f20bfa263c411098d304e28683bf18250f2e2aa89f116de17b41e54c45874e2fc21e5c40707962ef25aec11505b2133c6018c4507962d7265fc4cf16b932f602f84029977173c5b780b102aa054c311c3c10c4532e608a81548b1316242054cb791ee060c462417382e617a21c1c343070532d623e85029933080427c4bcb859232622e9c46f18d115be0588bcb07820dda1e3c05b01ad0dce2b78b6f0ba617a41e3837299670fa45f58c2c9963123c41b43b9820e0ee2657c1070b7d32b6083897499570aec6374c9f8a46327c17d4ca98bd22dbc23c877e994f0e8c6504ca58bca0bf2651c3a3081532862f4840a979f0c9c20585e90b9e2f3a646c3f7014a11f46464273823a0b340aa417b8b122d3a0bbc17b02ee09ca64fc5ad193b065c5d04c9b8ad211e264cc2cd1245184e0858612992f0bdc5504c95903a0424427429d82f605e414e4c93832e16fa648c2eb17d209cc5e382a698a7301c310442d87da10b2501c3e714052f6e4cc8c53133518265ed8364882310443044c8f842e0a2a087c0f5021d32361a183a906d12d6e2d982fc8c0b084c17e410f821e16522b8c57102a1172623983f5012e0e840a385630ace172430f8b5a83db0ecc0f682a687130e24302461787da185a645c2c9122532261f3840695af0c9c1c88ad6831b086c0c681e4990f))) (q (q (ReplayFast.packedGroup 6 0x1b9a290c011003a006c00b86c70ca61b2c02d810713ad10ce17180c917c9053e05786a308b60e5c20285e916de00440b2801700d6148408a814f086604a432c45218cee192c33f839180b60e42233c48f099e141a1c8c10713a102be057838f800e1a62057c6a308b602bc3278c4d0bd6065c09486a9066a18e2057c38f0722192c05786350cfe041c34386a30846107c24a8a1085a3113c5d640af871e059c1c7864b05a202bc33f829517f219b2168c3910022007400d80170a420b44333865308b6300a168c52107221a8c2b982d102521b3c37c86f317660b3428e86e085a3116c23385a7091e1b1416886ca88cf119c2f48c4c8b4f147436645738a4204a41c886b713961a52290c391071e1a8c008801d0036005c32586870cde133c2908675015e123c5b184f287230e3c1c8866a8a43192c31a811904f6122c33f448182522e945a9863c8723116c28d86a3183231ec34e864f0d2a11e41ca8cc4871f1a8c1c887210a521a541898c55071e193c2118427083e106429084810d65148650a86e08903133c2698a130bd215fc4ef8506871f14a434a831318aa0ae41c7857b0d6d0e3e1898c550a52116c1c743918846107c1c8849913c91166083868e8723058c1898c550a3d0e3e3238c4d0c7a19242f4857f18b1099e10b8266871303245e243738bd6065c19ac3e917310ae62118427083e1064359424186c60d940528480847f0e3c51d423b980e0be20f0c2cb0bb1063660e8bd1071105c61ca8bff0bda183c2f585a907c60c9c19e8317066a2f3a04ac2ef1941001e0b8869d0a361a8c0c6823b04820e5c20585e90afe2ee4627809503c202bc28e80cd0022005c36682e504de01ac15c83af000d02be28e8684812b07841b986a3031a09041cb823f0476137406683110616006c00b83e717ee0e4406381650c5618d43258459080a17ac334819708c60ad40a386010c2213e451c8ab7020e03f421880af01290e4612083e70d46063411d81e1072e08fc26e83910c6604bc6268a610c6e17a42f5863d0b3e065c23182e5028e13e4137808f08de315a1c8c2410d4606341cb864f07ce10142f581970c02041c35441e1848205c40f0864086e70904351818d04760f9419e8b3e8573191c02d86e4848305c40c6823f0c8a198c36f80cd0022005c378806b0dc6041c02d89d513a20ad402a423f8d4605c40c6823b0482116c15c8397047e18ec1818642847f0074143842704622fdc530823f0d7619b42d386b8847f0c0c11f42b98c8a1b04331812f0b9615842108bc30de109060b882410dbe147437a42418d46063411d839704821b0c323845b18961992120c6a3031a0e5c120863b0c860f8c319812f021a2aa2120c6a3031a0e5c0b8845b04821aec625865684830e5c188823f080a17ac0cb801d050e109c11882410ca204bc0a18107171e023c34486bd05722f62120c39706e6004400e801b002e312c624864b048204642d38652848310142f689f11432196211fc011003a006c00b865518961afa11dc6490dee0e5c333812f07d217fc2f58197047e05120c6c6a3031a0e4411d86490dee199c1ca85ff0bd6065c11f86010a3a1be211fc1070de508ee28d83908297174c0a5823b047e09021c8c1710c821b7c0f0c1e10d4506360b886a3031a190436f81e18db20e4432b86dd07c604bc08381e10bfd06362b986af031a18e428286a30846107c24a85210c5e0e54247872f075e041c54245218cd61a545f080ad072a123c29086a8955307845ff45738d5e1a8c26e84cf05aa116c5fe418d8c720b5c09a8bbd0ae618a40c686a294c32b545dc48f784862aa222dc45b0cc60fbc3784459826a04bc325407989ae0fd4310860109f200ac03c809b16ea116245ec2cb0319114e229849196de102222dc3e907c623da0b8c639117a05c4351418d89ba30aa0b8c64f14c204bc0b886f309ba1bc46738a1307d209fc2f58197138a051c07e85e90afe167c09782cb078e0a2c146850b0a1201e422d84cb031905c618582f9032e17ac50986f709ba0ff417c855d07de0ec409783d3067e065c2d68561084215fc2cf82cb0a1605c428482fb0922132c535c27f098d2986354864f09ae0be42ae81970afe17ac50986f7059630aa508c48f14c123de008801d0036005c32a48bd8d5223dc45e82f9032e17ac5a785170de923de354864f05f2065c2f58c890d5d22f628b86648f0b0a046404721983227922e9c14b14d608e411e8adc8b4f0b9413745258a4a169a000c5450a92026c00080b686070f9c6668bfa85cf174c17182e505ce0b14181892f127e25b440484cf09ae04bc1fa8a110e42189448e81970b42118c310828d09f2023c0ef88f308de0ad410443038ba60c0c17182e505ce0b141f3878509ae22f44998735101a0e9c20288f70bd2167c5bb8b73042e248415a8250917b304c2e9478587ce1cac4918943074e133c61445d386060b8c17282e70a3a25044b5896f0e6624c45dc8627139e2d222a0c5410ed6016c45e454180b201743c243038a820b8c49f82e5125e0b9c4b685d31772189423185a1058a1374181880907ea04bc43484f9051a23cc4ad846f03be30422e9c5410a3a25aa2a0c5d317620b8c17382c50a821e043c8877d0e421d0c2a0c5d317620b8c1738b6d0ff60b9c1718bb10ba62db440682e705c62ec42e98b6d058a) (ReplayFast.packedGroup 6 0x6626f84eb05ea0af400c8511043229ec1238b2480330f7c15380191792137c27582f5057a296400e810509d61d741648780803b0bd41ef82a700322f2426f84eb057a007413f8aac803b1d24164873c80330a9c16284df09d60bd415e83df003206e40b0817704e209bc0cf84bd003a161c0b5829301c6143c5a84019858a137c27582f5057a13a40c782ad097a006400781b916b205ac0f880db19921fca156c2a7058a09ba0c7c1b9058a0f7c1538161031e137c27582f5057a13a40b58cbb01b609bc25e800f19920ab44798c9711cd0ab66648772854f137c27582f5057a139c11782c5054e182c49682a709a2063c26f84eb05ea0af4273822f058a182c212892e854f13ac0c784d1054e20bc212882c854f0a5449e418f831e13ac26f82f5057a137c43d84eb12820b242888b1b04fe1e3a10cc511163506e617a8166831f13ac26f82f5057a139c27483df037208641778161197605ac05f80db000e0ab4153818f001e33c2153c4df09ce13a415342ad840623d2153c17704e2067c2158293041223d2149c43b0381086627584df052609d4273822f05ea0af44a0821916290a4e26f893083730f7c288815a833706e4223416f809205bc5c581ef081a066a144c1b918f2111a120c1070f5108ce22f8498845b0704149814a83832c7c5738a69048a2a020aac2130e6102be64c840a802f2a4454482f71519004600386af0022005c34e80af03821adc05680bf0cd61a7c0aa8ca6815f145c35a80110d5e001c18980af0cd602fc1c083870752305435085eb08c621a434c81a982760bb40b040af802e1a7400886af000e0c4c34f83a303521a841d480af0702193c34c80ad059207b20d4c6af0d6a1a7c1d18c150bd6118c2d481a9062e1aa20d4c473190d005e00b866b0022107c21186af000e0c4c28d849703821adc1bf80e307521a841f281a918062fdc34a869905c20ab20d4c41f08461abc34f800700220c4c28d849706fe0ea435086710bd6118c1f286b70d6a006e2398cc2802f004400383130846109c00e801b083e106400b80bf02c62f841738385070207045f281a904660ea428c81f10d6a308c144822c8023090420f8423054e02b415c84970d5e18c434f8ca30bea152c32785ed13e2183c2f58b67074e004400b830b0c7201ac02d86a9020e0c6c4ec84a706710c2e1d286388573146c12042a78a360702120c6a90d3e18c400880170c9e18e4035816b072102be0038313070202fc335841f0832108c357837f092e02b418886b50482193c1ec86a9052a2a0c348811d015e1a52144c007075211cc350403397960a22018c03100650a461f78bde84c70e7c298425f87ca2fc2037c03900dd072e1f489ba83830a440034009861a00220dfc4eb192106f61f585dc81ab0e7c06a41b58f36041c40e41b389da2f520d7c1af03662d840e681cb13dd06ce0d789eb15d2073c57741af835e06cc0db81b9140106ce0d789f3037e2bea0d7c1b5037a06ec4fc41ad835e06b454a81b5037a2b4a0d7c1af19de07040e38aec835f2b2c56481cd159906b60d681b3035d097612e84a3094e2b0a12ecaa5093e2a8a11ec23d11ed08fe2a3853e845b2b045558a9d04c62a6a0f6c3e914e1063617180bf17c905c603b80b50bf505a6083841a82a705ac5f240af85d613ac10f8423003607b2053c12902a5001e3578007014e0e3c39086b6814f0e3c05780a7000e1a84351838b07ca05c40b484cf091e31820b4c38b02d21a520b8c38b02d20b140c68695059e05c20c6c38b07ca2f940568405188e17a20b8c1630d3905a61888529183e2f1407186910c72193c354869f020a27fa059c377198d001e05786a1000e1a6405381690cd6033428b851b0d46306463d8be9058a1ad4239838b07ca0cf418584050e3e17a42f58b6f0b5212041a8869d0c5a1a54017827304ba02d40598131045905a6351866b02d20e2c1f284050bd21a7465f86b682d31adc21384190846107c351814f0a3a1aca063c1290b95029e05780a70d4618c406380b10cf219fc0b88676818f063415383ad002e006c06386a30c620e5c211841f0a2e1254526848f0d0e1bac0b4823e831b0a9c1d680170036031c3518631072e001c211841908fe063428f825f14960e5c15c85f70ade0b1463842b98cf211cc34242a7875a005c00d80c70d4618c4211841f0a3a146c24a82a7016219e4343814f0d090a9e1cb89df1499063620c842308fe1b443698673016211cc52540a7815e0e24053851d0571029e34e80af031a0e3c3518631072e0044211801b083e21140538327075a125421984050bd20ff436482cf054d0ff61cb83fd0c9d10ce008801b014e0e5c375866707fb025c4ef8a32831b0e3c1c486a30a2e27943748489031a1b921c4c38f09e20e241fe87210a3d0ff600d801708650e261d683e70d4618c41cb80110846006c20f83890a36125405383fd0dd6101424785e906ee28cc0688b0c87fb0f9c0a7871f012e199a1c4c3890d461b6c0a787210dc10e2617a816a864f05ac294414f87ca30e2057c0af029e18c212fc0b10cd5053e31c80af002e0e3c0a7801b07121a8c1cb845b080a17b44f885e9002202bc00b806b07fa0ebc29081190d520ec42b98659064e016c5c083c504be27ea2b9c1190bda27c42f581970bd215fc0838a190d1e1b645d0851b08ce)) (q (ReplayFast.packedGroup 6 0xb9418441df83be317a139c34b12ca009440341ed989e17a45a4418987d2170209fc3ad0b8104ce1eb83db06c9034e09783e90592179417e8beb028e034c06881ec824b0ea41b340f58a1a1652063cc8f04a10096012895901ea0494063878b031e284c2f48b6f1296246c038887705de145c4b388f104de135c50985eb08c60fa427c846f032e04bc0a3808f0bd2167c62b40c78f16284c2f485f50afe16cc4a586a50d4e25a416588bd027e18144ae8967018e23c2092c0f5004a04bc1f481250a321e2c4b3818f1426135c48d85e90bd6167c0cb84630c4213e4047846f11e20ad462b8250805717a42f5859f032e118c01541258f1625a426e8bb710ee0b9c50985eb08c6065c2f4859f031e246c09783e90a3a09bc4b3862109f2023c2378c5711e103d60128125125a1e2c07a894a824b146c496858312d104861598188822f24b46658966818f3234397406f92d20a644b34025900e24f4037878b004a09cc0638529178a307c0b580ad017e284c2f485eb0b9e065c4a5891b12ce2574082827f0b960e5431185f2818f00943c5806f018e04cc5c28968818f01bc0b380250f1609cc12c8133055a0bac50985eb032e031c48d8a130bda27c42f5819707d2041413f8a5b028204840928ba3028a0b7c0118113022e19f433d812d0a49031e4db8975018e2272156c9b9115225ec4e1827f172d09ce1398529178a176c0b580bf01c6246c4a5895d020a09fc1ca8a7484e72eac0b38517026626e4156897a8267252c66e887682230e541bb406f927a1e2c0128111183e14a40b182f500de0aac02a406f8e5e0b84138891b020a0704037895300b62752088c02517f21e2c28e810f923621dc50985eb032e04a42e58966804b0bfc204878b081a24f4496880712ce284c2fa85b30bda27c42f4857f004a04ec08c8111021e252c13d81230602014c4b484eb182e083c47881d5117d04c602981cf03b622fa087c2c505da043c4dc411198b2252a012c119046a103c32d865f109a20e43ea8c8904f60b341e585e91746048c5018b6f004a04c40998273022201142a7440f942617a45b7887708f2252a206c93d125a201c206878a86b70d6c105440d87d20aa44788953074632f41b6cc6f117d06360b1818c85ff256428e840905fe201a0abc2cf04f6055a17fc40d125a284c1fb82ff131e240c23e82bb06da145c4d3436d8bd215fc2a984d10a050bfe11a82ff0562145c0c4890c85ff046450985f50b6617b44f885e90afe165c267894b04f61a3c167855302e6048c13480fd04ca0bfc023c4d9036e0db4023440d8f4a2f5c3bc4409900e0ff63c583eb925a284c2f689f10a5e246a1efc48f18490ef61ef83bd11110f7e5ae8876877b1a2c5d2413585ae04d4330415782ae0bfc1e485e4803b09d400e43ad84260ef21d0c2130be100ae0978b7707ea18443008621174e00aa09fc4d307ce04fc6448b7d0bd217ac2fa84cb099a15fc23185b30a16330c17d843108aa10420abc55304f6055a1cfc1c913f9046e294811a85a3017c16842b9995a1e520dcc2b903721d2a1cbc845080d03b60d1857901d90a9627282a48723316c43c435195f229b411c8af6845310a400f8229097d0d260bb8bc1000e2efa169cc7f123509b61d38c011691047608e826c853f17f463d821f023b113408e429384e23394613815e834b135c0574193955a2a3c1218a58831313940a8c3f71969047613781a4823704dc0af827119e62e32040c08110ad03162d08b76810322dc45c814d018a020428d81290236272c471411b82522f344e58b6f0bd22d3c46f40c581021f8409a851b13961fc2040c081023a0a7c06288d111b2135c09482d308f215ac2d0828d08c6065c4348571042601e2062c129052606245e68b6f0bd2328c4694081818a1f7c46588c711920fd409484d705920d445d2840916de167c1a4815116ee0a34040811b03250a7e3f087ed0fc6135c1698452852723341668bb3119d06265e684d705a61242062c0c503120a4a062c8cb05260f9c0c488c71192135c64b82c906a21024062859f02360a7c5bc8be685270a4c3f04189831211ac466438f9262145c4994219874211cc10c438985ce0c221c0c39d0c190dfe5d084f886d3135422b84f886a70fa42da8b4e86a30b242c7432787ea13da0c9c2850b3616440c9821b081e079218dc42f03922d1a189c39d0ea90c461fb8368860733e448e42ad84fe33f210cc3cf07a216dc1a940c5825e2fbc062856b0472197200cc51b003108061ce820110d1067e434807880330ab41818219033e00644a68c970f050c2e21f83348607006448a42b9821a04143d742ad8032146c2758934854f0e8c18142198a360862149c7c908d61f7a10cc019100106e60848838833f137c00c851b129d063e1f48a6481eb09ec00ec2c714dd006626f8019123e007400c8911003203d413d877c81eb13ac00c80f5031e1d145378798831f13ac00c80f5031e154448e418f90221e4c4b9810f84f629ba07ac2c7122500ae07a802b021e333a00ec01d003213ac0c78c8b10d9063e16284eb0a1e137c17a82bd09d20f7c1ed83d7179205840b5826f1976038c06d84bd001e18245a8848308c210ec101409596062c042528b06803b137c27582f5057a144455a85110a1e137c27582f5057a2c8c0b3816b012a038c57e84a91641) (ReplayFast.packedGroup 6 0x5ac3c68c8300e609641778bc90a52057c0558517024e01ec1b7829303560fbc20385f50b6617ac23181970bd20fec1d883011752051c142859d0f021e3c37e84d704c60da4048834107a501ce3c682f502d6320c1f784070bea16cc039877f05fa0b1c3c04073827613ac1768c1707de101c2fa85b30efe320c17e830104c22a6202bc01d00e6145c02b8079142617ac0cb82f90732284c2f58197181a041c17a816b07de05140938ce30e2e0a5438983b30e2101e603c887901f224fa03cc87905d633d42af840080e7145c02b810705ea05ac0398a13181a17ac2f6819713e21a3c446829510fe218403c82f9110d01e61578a5880e701cc43c405785ea05ac02b807905de2e1c6728bc902be02ac244812707ba01ec1bd810707de05142b08563032e108430185eb19be284c18a815512aa1a344ad836308de12dc19684b480f70324027827080f3041c0854057820e0bd40b582ed14b60fac52b4029933e26642e6899a803b00a403d805702560fbc20385f50b6617ac23181970bd2167c066812500f21dfc09687810f1e1dac00e877d19561dca03cc77f00f21e02096c279190101e60978201058e01e426b828c824b0fbc20385f50b66049408682ed09d604ec60b877f0efa1dcc157812d05fa0c040cfc26115d504b6107857d0ed504964f284890a2e1e3c20d83ef080e17ac5b383b7086a0c5423181970bd2173c0668ba10282051427c808f005e0f3c096846f08e6026c2a185b906320eec3c381250f1104ae014878d00af01ec08380570217042c50985eb0bda065c4f882f90d1e248a085c92f023209ec5bf893e80af041c03d85050216284c2f689f10d1e0e3c0b483ef142617ac5b38cdf086a041c2f689f10d1e17d42d9860f08c6065c143814d019a14145d08335028213e4095812d005e11cc04d85430a7e16e42d1831916aa015c19c84ad05be0bf202bc30d00ae1a4c0f7410b8a2e25ac03d892f052a041c13d868f0216155c4f8846f032e16bc0a08301011e24744798581055e31a2085c10707de1a3c2ab819708c60dfa03dc0cd05de145c1818411069e0eb403d841881eb085c03c828e80f7145c3c783ef080e17ac23181970bd2167c1fd8259019a0ec414a84230202042c3c0812f06da185c26b84c1033e0f4c147807b01ea086a211c3ef080e17ac2318b67032e0bbc0a283b7174205040938315084a13e220fc16108de108a1d6c3ef0f6e1ee43d0840709ae04bc2f485eb0b3e065c231819f18d609ba1a7c411060610641f784070bd6145c1ce834f075a1e3a1a7c3ef080e17ac5b38197138a0edc1a787a888331e34181c3030822106428b841f142617ac0cb82f912820fbc50985eb16ce337c18a8463032e041c1778ba1066a050427c8127084b023c2378bc902c2108e0718366883f0bbc28b83ef127e0be4097855d0ace179c2cf861f12d6100426b84f911e609bc23780a518ad0b461c982d08833256c50985eb032e0be449c441185de145c0bb82f5027613ac5c98b5713ca07ec06d80bf017a02ec0718007037e089400f8089075612645b5845f040e01041b343ab889a09c2044c3f901110c0e28b834b07f20c0c1a581070a2e0eac509839d0bd6181c0cb82f9069e2f6a1d5c517127e0be42b3861f10d225aa181c34b05de04ec2758b9301122792014c51700520c0c1d5840d8eba10346548a12881b04a43ce82cd07690eae01483030eba0eac206440f821a0b4a206c78d07972fb43be43ab970a1e343c78a130bd6118c0cb85e90b3e04a406687810592135c0cf828c86070c0c1d5810710f2284c2f689f10d1e21ba1d5c2f502ce0c0c08380cd0a0a0fbc12c83ab0796284c2f5819716ce0be466f8a59081a0af429f82eb0b460b7c52d440d828a05040968409805e026a1e5c8ab052a22121d5c30310f2284c2f5819705f22e141cc4303981a0c0c1e5807380e6262c1d58ada860704a408383ef028a15844f8830288032474262896a87d70bdc52943cb81f22e1449f40298a2e00a21dac77f17661e321cbc27b0ab21a3a014c39710f20ed41cb878d12d604540838129080203341f783b115b633d40a282c5098615742b0856317d22dbc4f884210c0612245a58ba3023e337c34685d705020bdc01480630a7a171c1e5847309690f2e2288443088a0f121dac397076a1d741de85670c3e21ec4348870877b0be443843b58f1a04a41f7810701f205142b084210d1a265a1a7cba102820d3c05743ad88c616a423983ac872f0e741a583970bd6065c1da875d077a21ea1dac34b072e17ac23185a9032e32bc1da878e875b0eb427a43bd820e11cc5d080ae876b11cc27a85bf075b0ed464343998f0232bc438425384a62dda1bbc5eb032e24f41b6c12f028d054e1768152855b284c2f485cf1212257214cc9890af62702139c01b1295097e0088bbe818b031431240d5815a0352087c2b50531006e403851d0f16043c00d83eb12c9043e3c582ad04e625644b282a90036043c17188f107721cbc496825f06d9006e3c58273055a043c60f801b0a52058c3978959123604141cc401b84e60ab40878c1f12b214a40b1872f012e0fcc4df8977020a05042b3861f0a36006c4e0410f8f16043c28d8965077a25a217fc3db07ba0a82087c965021e2fe4156c93d12ca147413989670402256214cc163053108861108c048533)))) (q (q (q (ReplayFast.packedGroup 6 0xd2c1f4839d080a17ac0cb8147011e0fe4034826f052e0f84044837901e102be01288a711061d941ce8473142604140578c9d0bd5035600e80470126035407c8025012e045c015c96704b224f401283e9059200ac60d4097812e229a08bca130bd22dbc038893c81f3007406a8047114a26fc4d187bd059230fc0bf82810ad6237409281831215035617a851f003a011c049821f18f60bac08e824f11e1025e1008896812704fc4b38965125a21dc1ce8c9b1829011e049801d008e25941f4872f004a025c1bb8470808f0354049801d01f2011c17a816b0a5224b2023c2cf050e1cbc4b2802508e217d42d9820d0992011c3cb877919561dba07cc11701ab024c00e80d5025a1cbc28b80f91382269c0978486825b035400e80930e5e08ec012809707d211c42f5819706da051c10c89a481ab024c00e80d482470e2c0da890881ab035428b896881fb03f401240d58e5e0bd40f781cb12b2025c10980fd138626fc06a815281fb025c10c85c8808f284c2f689f10bd215fc2cb84cf059e09ec08c8157044209a42a9817304ca048c07e8046812700740498130822f14140cf40938f16024c4b28a13025a17d42d9811705f609fc48d412d92ca284c2fa85b30bd6118c0128093022e0bec140893d10d223c44b38cab117d045e165893c8207148c17d83c3173d024e3c58103012607bc13c895882071e2c049827b059e17540964093822e024c2ed892c81271e2c08b81ef12b209ec16785d50dda1bbc3788119099e139409d82b1188608d41f98287078e0bec64f83d109b216ac2d6810301fa165c0cb8265028e085c10e890b0126095407d82a50b2a062c0f3855b0a55045e0f7895904a6045c3c58279925a2f1405680bf12ca284c2f485cf1236257467583c11165045e129825904f20a1408b8978850b332c3cb4279859e09ec2bd85d5137d094e60f892d04f21efc1678505175e094a13cc57b12cd04b64bb81050259094e60f82990f7904c600e813112d106d65e884048263145c0da801d0262256411d8a130bd6118c4b38869127908ee00e8964826325644f2848912ca04c45e280ad017e0ab2098c96507fa279424484eb05da04ec4ac8b8512ca305c4b3878b125a284c2f786030bea16cc2f689f104f60464180812302620e02110c27b121d086e23b89e683df0d2c09f41b58696007409fc02512c903e601289c081a7004400f40c7825e137416580c6803b04fc07c801d0f1a0f2c3ae401d81f20bd409f8167003a06d40698b4f0bea16cc606810710da09fc2ea82530601034e48e80d310f1055613f830081f307bc09f80f9003a1e4414582b10eba04a463a8b5f076903e609f815501f22d3c60685eb032e0ef207cc01d03de04fc0aa827901f105560f7813f09e200740da81550562086c6068b5f10dd086e08383ef18ca21e20dac96d181a21f209fc21b027e08843c68b4f0bd6065c1f78781036a1df2110c01d027e086c11081ef09e208ec5a785eb032e0be41f7891304fe0a7c610872a843704fc00e8285051a1e345a785eb032e17a42e7821b05ea1dfc3be8bc50a522ea4056816b079e0f7c05f87888437086c3be428d803a04fc14281ef09e2041c0aa828d05ea0b7c5e2852902d602fc5a785eb032e041c1f78ba1066a0f3c58b891904fe29cc15988ee85bf2d3c2f58197020e0fbc488827f17522e842ea8c21079e0b143948b17172602fc495428d85ea24bc48e8bc50a5209fc0b580bf0936257c2478a76850b1e4417a828512da24cc5e28529015a05ac05f8b4f0bd6065c2f485cf1242258c13f8ba9072a188c2d2413f803a0a34110828b05be09e41f78b4f0bd6065c17c82f502d6041c09f872a84f309e4145c1ef0f1a2d3c2f4859f0f0204bc26e82cb05161dcc10b8cda85bf00740f7828d044209e414fc3ef169e17ac5b38cdf062a065c17c8107174205140a083cf011e2c5c49d893704c20e6c49c427983de13c411dc93f0d5a1aac11d413f8b8217ac0cb813f04f20512149c0a517b10a360f785db051a0a4c17a816b03de0ac46428aa0852707bc2ed828d0efe00740f785db051a0a4c08383ef125e2d3c2f5819716ce2e840a2814119be0f3c0478315162e24ac4938261073624a2149c5db12650a360f784f1003a0a340aa82cf0f1a1dcc5a785f50b662e6c655876a82ab041c13d81190be61ab43558154851b1e44142c10704f604642f9896c836b04344e240f981f22d3c2f58197036a0be4606889a81f303e43e24279858a049c0ad426391220c5c44941b5969e17ac0cb83ef0f561da44e282c917da06d4652820f0ef632ac3b840f9915a03e44d4426187ee277211dc12f05f20ca416584dd0bce15742b081970b3e15fc21085ad051a08ec145425385ee295a0aac3ff0762046426784590aaa0f14167827b0b2e09a422588ff04ca12ec2ab8b670afe0fbc10d81550aa504ae086812a8477117425d83ef0a120bec2668a6a844325b43c8823b1285034e09480d28437043409641ef803a067e17a851e82ab136c263412d84ea15d2095c4c5064d029e05680a6824b1684129410b88f630ba069ccf911f22ea2048c17704de08840ee407b85de09c203ccaf9033e2bf2039c08111c1015e0868b94803b007402b8073081a320c3c685170dfa1d743c78773052a33a4069877d058a1e0410f824f053d01ce02b82f5003a) (ReplayFast.packedGroup 6 0xfa4038827d080606dc13382508227307c0a280710e56084415d4055821e007415f82e300aa0ad2087c009056e1dcc03886fd042231bc3b540d980e2231202dc07104ad002600488f500b60adc3c783e900e224c463782ae80b7307c087878f00e225044b7873318de1ac450985ed13e217ac5b381970bd2230c02c801b04da01bc083811f0bae0f0c08982da80130adc0c480090346284c2f689f10552016c08c80d90262047c50c805309f623aa06cc07101b1016e175805b124d0bae171826d015a2e4a154c0710e361ca41548c6f0e310aa60988b9c83470afc15481a3028a250a0d1c3e900e2068c2c18c45057731bc45c42a9828a248a0d1c72b05521ca20c4c2b700120fa43b986fd0efe1e441d38189099e134c2f485eb0bea15fc2d4854b08ce141c3c4848905760e1405680d70346014c27d42bb86760d0c5c187868347150406b40d985c6068a004cc1f05760afc0a280710e5631bc1d38697142617d42a585ed13e2183c2f58b671172006c02c806f020e05a413680d9086a047c18185d70226002215fc14511cd0aee172826f042e307c3b983e900e21bf43c08791031204bc26b85e90bd6167c0cb8463051e18840968cc2856f0b9c03883b8856b01c418442af8e66311446141a380f2068c5c9428b84fa2ab2038c07105760a2c03882b7057623a2156c3b1020e01bc1e2832b023d0aa650b8bb88483090441842798fb6007444f419d81221d7207ec88b11f61e72038c071101201c407e82b511e601c6038819d022f045c40541df976e21ea0cec071056a23d2048c107181101c60ef809104f201c428f82a9056a0c1c3fb83e7055a1ddc50985eb08c606741328862855b16f4093801b169e0dcc3bb428d828a1d6a0efc1df056a1fcc15a801b06ae302213cc07104f201c414682ad055e0aa448242af80e22542156c2b5055e2652146c07103be0ad4125c24b0ff1024604881df056a0aa447342658252101c2f5819719ee0092048c1df04ca0ad404887f501220ad40a2877484cb0ad403887f900e20ad4125c77b028b04bc1f38a130bd6065c098814483bf01c428f409185aa2eba038c07103a20c02038c30105ea077c180801d0122202c157801d0ffe099400e8c890bd22dbc03887ca81230c0417a809103bf0a3415f417b86261d3a048c301003a0bd4157809102d6092c156883105f20f9c20385f50a9605ec177815f015a077c175417b880e17d42d9817a84970c04048801d10160bd40b5801d061a0bbc0af80ad03be32242fa854b0e8608ec1d2880281230abc180801d01221ffa0bdc01d05ea07bc45a881e81230c0400e880b06020c64048801d0e861f74403817b0f0902465b4824b05de05dc008809086330c3418043178aa21d0a186c01d04ca15443fe430380be0e8c22783388603146c4a6851b11d20ad440082af056a24d43c1812f142617ac0cb8cf712950be63a082af0e910bde1d883ed0a990bae1d2882a85d3007449242df85561ffa13dc8db04fa261a13ac27b0e8a09d43a3427b84f609fc40742d9803a08520dec109037900a64cf89a5091e00a2169c98304fa2352168c107023d0b3e00e87fe858f00743fd42b1913a00743ea42ad8e6e007438342a58e2a007438141bd87e21a340de8421079a186c27c429f889e12e4168413f827e254214cc2d705b2207a146c2af051700743f9419d88e606720f4c01d03d10a1600e880484f300744064269803a202a132c01d0e85098e00e87dc84b300744014089866630f4044425585a6103c084874284a7059c55e423b8e5a088600e8704843b0f5c5b24219929a074600e8808838b071457089e303a22b620e2c219038a071c5024219873e2c7204fc0391881020604087ee813b00f4020836a80070274001809e80c7008c031420d8096038403640cf83a630ca04cc077019e02620fdccb1107d07be40087ff058e1ff20f4c7ff059620320efc80104261c120dac7550b3220620bfc17f12d9067e131889681171194046808b03e1020e04183e0833b0fc4661418b867a0e340c54149820e0ec409783f510d2185430e83d30aca177c0a4834d00dd03165dc82d50189062e1ff854d0ba218941df837082ff123c4af4173852a006a0abc2d916b5054e00e8948828f0aac6694125824a147407e413f891e2522092c1251239024e27780928263041c00d412592d61e3409280fc825b023c0ef412592da134c216801a823b0b9c1dc4117803a253a088c01d122903f600e894c81f324043c040d5803a1e0a063c49d041102be4a1818f1241025e24781108123067404881dd08d216ea049c1e905450226013831a80df0fbc66f4047803620e2015c2e903f500760158047003a02244b288770a2e025c037408992ca022428b83e9012621dc5d580af17ee24f2057c02507d2237c1ce820f080a17d42d989a705920bf204bccdd0f15024e4b280890a2e0fa4012839d080a17a42cf8b6f0126025c5fb8cdd18ed025e3e0890d00e231cc4d340939152219c15d8c73018e225a044c96510ee0fa4012839d080a17a45b78479125900ae023802b003a08ec049812901121cba049c87b07d203f43974089890e0092037c7c101f225ea015c01d01aa011c049823b004a01bc04b802b022a2e9467582c912e101be04982f502ce02bc044806e81f30454675408998f60bac00c8129004a)) (q (ReplayFast.packedGroup 6 0x3bc1a683a91339024600d807f000200a44738b4f0bda27c42f58b670bd22dbc1b783b107d20fec2698781020e01bc0488129169632cc1e985d700ee00bc1a6809a8123001c5a785eb16ce1e0403780910696067a048c007169e17ac5b3878100de0c54269846307d2224c1d480a511fa0d9a014c00700522d3c2f581970122001c0ef402981622d3c014824a8163001c5db8b4f051a00a62f485eb0b3e065c23180f48003006c05880b300020d2c05a8241005226aa05ac007169e17ac0cb83b1029e226c3d58129020e2e840b640b3800e2d3c2f58b6707f603543d189a1112a267c083806f0252134c1ce85e3069a0bda058c01b0762001c09780c700022d3c0b685eb09ba135c0cb8091915e32bc3e3407f8e56001c03f86ff0e2e1cec16b8ba480ff001c04886fb08921c02000c01b000e0fa400080b100fe036a058c007169e17ac5b381970bd22dbc00e889b0f561b5436b8129174a2d2c08a810700de050c245802f01622b3c07b853f04b6168c16e407f89a62d3c2f58463032e17a42bf83e9091e0e542fc8b1709e601fc1e7830f067e133426580f90616001c31f875f016a17142a280b3185a102430340f989860df206dc89904ca1ea2000c00707d22d3c2f485eb0b3e065c23180db01ea000445782650f8d00065a785eb16ce065c2f4857f025e001c1f48bb709ba1d9c3408683162e05a40378143091e17e419f84350a0e000426684cb0b8903d603883e90259036e5a785eb08c6065c2f4859f11ea04bc26b80f504a103560038b4f0bd217ac2f68b6f16ce27c406387a3112a041c0378b4b196601dc2eb802f0137026c11f80b8818f2d3c2f48007018e02443b18c4f0f75031e4518c4f13790306086839a81670404309408d893e2c32004c08d07c1001e00e8009016603045098145000e00240b585290166030400e811a8183002406a40b3827e002628d851d0011025e02c821104d9002606d896f018e036c00480b3123e284c47a85ed13e214bc2f48931178a02b404b8961018603040598a130bda27c4297893100220b8c155829d0c1e09bc112801b003e05a40e0818511860c0c4ab40db82e6036c004892081b7036c06381730166002400d8a130bd62d9c2f689f10bd20fec07c89110232133c156891681f3239415583a7142617ac08384630bd20fa45e280ad012e24646618a7d06f629b42518a7e81b705cc00380090e4d031e06380b3031e25040b980c7801202cc00d891f0122244a059c51d0f1e03e402b801a805704341a94007800e056c0a980b3003a041450985ed13e214bc28b8987052a2612003c0c7178a02fc29480db01c602b40a9813b001202cc00c853505de05dc0ad8517037e00ac1138127142617ac5b38007091200740958113004a0a5403789ad062a0d9c1d5810a825700744d982951361049e00e87ad0f660e5460a85eb02561eba082c15301a9031e05982ef001200640ad815307d2007428b81a302ba0414509818f0bd6264c0cb84631742172c0a084f9024e023c474846f018d0576059851702b6054c00e87b30f3e135c22087ae82b7002408881538a3602ca0a2c5ed13e2051209fc009022103e6004877c816704fc07c8a130bda27c40598009003a24540a2c52f124904fe059851f142617a42e7801d028a2f1405680bf027e054c1ca8907012e0dd44d7833b18a9051600480b301f2007448a811b831e24d207cc01d0f0602ce28e8163142a02cc00480f90012046c50985ed13e214bc4898583028a260208dca130bd6065c00483e912222e4449140f980aa056a059c0b301f20aac17183b881f3046c004877d01f21e4208dc00901661dfc02ac16305ca015408d818500ce0772059c16307d2075409d82e3031a057405687910f12123c1ca80b283ab058c126838882b7058c1728529049a0c22004c15b0a2e0ad40ad82a90012176c50985ed13e217ac5b385e907f60074158895082b70ad4157800902b605ac5b8415b80120a3c15a82a9055e00745c284eb02760bb460b82e904f6252c08c8a130bda27c40838b9d023e014c0ea8107091600740ad82d30736234a0adc0a502b50ad615a8009003a24d4147851705520024038801d12a200744a584dd142617ac5b38197025e0fa41fd801d0762050c037854d011e0c541a68bd9128d0ad6004801d126a0a3c004801d129e04bc50985eb08c617a42cf83e909ae314c04784f908de315c128427b803a261c08c89b70916062413d40c782c2145405d80c682b7284c2f5846316ce065c1f4810706160edc5d08127062a13e420f815a85630074492894b0232133c1568944855f002428f42a980120352147c01d001223a206cc5a101b104b6096821704a104b6097862109ae13e4096828e8013146c0044275803a09d2133c07102490266011809880ab058c02a41d380360ac204fc1d3013d095e03888b084a301c4128424d80e20b02114c0710585068e03882bc82e3138425f40b1816205c2098c06508d1048e038824c800301dc000411387ca048a087c4270451015617283488013147402a88f500120adc0388733042231bc461405580120adc02a8735042232dc02d4055856e043c00480550226284c2f584630bd215fc1f481310312084445b84cf09e6128c6614131942617a42bf8729099e13cc25481310e3206260c1805a8263046450985e90b2e) (ReplayFast.packedGroup 6 0x26e14c87d08123026c61a4037803600dc405407382261d22037c21b0415013e06c893e803f01cc04940018002007c027806e80e701cc062406f80360c24162851b00de0244029896b07fe134c49f80d90ad61e3447d81491141024628d8309058a2024037c01b00ae0f8c0378bb50189013e00f800106120b1428d804f00162024029896b00f3134c49f80d90ad61894285848902fe0ea41c180a710f1014e00d87c517ba014a027c00100360c2428d8057009e01ba039cbaf0165013e16280c507c62ed200fc0010036146c00f8057009e01be00d83e300ae20c40968bf710a9013e1f1804f01aa335c203404f8e921d14153874c803f013c092809f105e178440c400180360c24162851b05c2007c0378189000220244b58879012201e431381e3169a03f2000c51b00160334000884500e602c4406407380e604b2058c7cb09a61ff45ae84cf02f61232037c06f0611025e5ae87fc80df0b8428d80c70209007e005830905c20b1428d80cd014a007c04b806f025a25ac039c01b0a36000406b406f80160294076801b00de202443c80730f1a1c8c08380b103762942048c7c5131a30dc471407390121e3403988fa80df006c1f6800b019a000405a8743080e17a45b7806f0122314465c406f80360fb402984d300dd0246048827d0ff9025e0c18c67049d01e65e9892e803f0c2417082c50a36007c00d812d00a60fb426980c900df00ac3e789e90fa5007e00d830905c20b1428d8079012e007c037802b01af0f8c42a8c031049025e056801b07da04140158743012e101a03cc00b014a0c2400d82c501e20e1c06b8079003d035e28d8105003600ac01b8bfe819304943eb40c78a3600ac06340c590661d6466c87da81671d1c3e78cd9103d02ae40e800712fd002e28e800a813f04943aa40978ad232e202cc4731931002e005896b00160162049c10d106101e602c806f90a20a443e1405980ae202a027c12510a1007e40d802b12f9004e277813d003e0a8411580928017004c0c4800a8027013c0408012809f015c009404d9046214c0da882e8087208c3eb8853105e04d440c401390121c140058b490bd62d9c0c48013003500de2f58b6700271fec5e187428017002c02781650026001c46040138fba002e0278307006e010c005800701f2006c0268731012e041c02c82e504e2004c4e9404d800e146c0374043801600dc027800701f2001c398809700b224bc182827d13e615e403c403782ca013a009c04d0086027c009803713cd01ee055807a812f001c3c6406f97f20492005c04f01660314404880b02ca0b94382801b09a609bc10b8b4f0bd217b42fa857f0c1e152c3a18059012e0e9c056816107ba002c40189fb00de0eba062c51b101902ce0598808815731ec6138bc4809f013c09387dc80e70454039856c809f013c02b851b04ce03e4550407393e20b42027c0c50e86146c039813b05ca057c0568705009e025c428404f85ca09c40af85bd07ba02ac404805907ce101c2fa854b009e309c05680f701921c7406b40d582562042062c14700e7031428d80d50fda051403987ed028a0b8c05840d580ae1f74062c0c5125e015c3fe40c58286050406a851b027e03120a2c267061103163e287c30f4e0314480821704a21e620a1c0d51011050606a82ab05161e3209fc0f904fa2a7a06ac0570e860354405407385ce01ca09dc80902761c343ec885503da20c209dc3e7186904be49788790252272c4b640818a360492039c07300ae0202096c8ab00ae1f62029c8af115a014c3ed411b80ae049208cc11907ce2fdc08d412b903a2fdc3e6412780ae230208fc0070249046e3ed881d08d6209a08cc7db0f9a16643e741138eb21cf43a281350e8d043642a8825103616643ab4105824a2022080c3dd07b20d940ff8362816b02d43f640f984221cc207bc2110e0903d61ac835a81b70d843ef40d587ce311438240c78f9620343fe8b5d0e8502d63f8873f0f922d743ef40b390160f9c38287fd188a1d0a058c8e310b6232c3f685c311c102be015812481370f9c4054091822a0644203408f873a0e044f08c1480ff2a2c11c8a8c80af147401540538036015c029402b8036014c5f6801b00a6015c015406f80ba2c62029c01b00a601fc5a7808f012201bc3be40918036014c03f8b4f011e146c3c88bb70f01023e2f689f10bd6065c2f48b6f0252041c08a8b4b19a2050a03fc07f000e21b428d800700a603340b28cfb10f6001c02983e9080e01c42f4857f019a059418482c510fa2f4c437407f8036001c438819d10f5014e029801b17da006c0298001169e17ac63e8c9280a7147400d80010056001c02b886c8003014c000806f97f2006c5a785eb032e146c0378caf0f2101be5a785eb032e2fd4657877e80a7006c1f484070bda27c42f58b670bd2146c003875d020e014c5ce806f10ba0624435406f8232001c1fd84cf055a21d2029c00117f2001c437402b800e21ea000c51b000100a61228a4e800300a4000801b00562d3c2f58197195e1e02015c007169e17ac5b3875f11022f0c28e88988053000400d8029176e00ac057879a8053006c003802b10d9000628e801b0052250400d8007000200a45a785ed13e217ac5b381970bd22dbc03f83b107d20fec048889b0f5604a408a8b4b020e01bc0a1811f015a2e84047805307a6))) (q (q (ReplayFast.packedGroup 6 0x10c074802b03d212240e8801f0052029e2858ce10792029c3a44029803a010c3ac8847073a0a0a00fc01d0086189c31489cf0b66307417d827f0e9d006e28e82190a2e046c00f84ff018a1474076801b02d6338c030401b809a0074021801b059e047442781e90b25006e00e827f0e7a006c014874d07361d3a08ec1e10b12006a08dc11901da147408d80370f3e001c040c081111d046e08d851d0086063c4a6411b8a3a04343b087b1176e145c3da401f89fe031428e8043003e06e208cc51d1001007e038801d003e00743a180ed059e007428e804300e209fc28b8111192a212c165809b014e0184014884482231474076804300e2145c0dc8111009a1f6c0e987d1015a1cf208bc255100d04363a580070f6104264a6800710010186084801d0219008e0118060822b099c41d4113957e2aec2538aa0821304243874111803a06e415c410f800a30ea086c73902130424021810d000e00041528bed0e5d043611080010e11042628282670e15041e0008116820b083c400401b80361ebc00e87528207070403c40f7858e204a06ec28119d901e60008078815b0b2c26e827f0212040a055c517023d027e00e8532810304a41f48c0b008501be52e8a5f095a294a02ac85f168d005e00b804280a30d741aa404d803a201c0e8801d0086027c3a1404380e2010c000891480870bd40388078807b000402a40379322007441740298002147c0148041007a09841fb808100e213fc08f836706d60e1c19d8043009a01443aa80f7006d014608f840b0bea16cc03780510e9a055440a4051823e17a42fa85cf0b660eec24780508087010c41d8837106a07ec56b8bfe8103147c0148041020d01be3a88155102d014605581550eb1013610780f700a900de026884910861fb401b829e809b01344248393108501361d18395108100de429848f109100a628f852d07ee01fc009810501020dac1b3821d06760f741a283470a0603b408f8037023e0e1c01481950826013405680bd041a069c0d787f10fd21fb42fc87ea809b047c0b082c5009a16ac2d8857f139e102c4178853117a2122026c2fd041e015201bc043105220ec41f883707c62cfa014c175016a00dc014806f02b2013407580fb01a60684028406f817a038c07080d304be03ec06e82f0806f05c402680bd01c6043c01b404d823e0e1c0b08159058a03ac06e806f04ea060402640dd84d6076a040c3f700e2140c5dd8081043a037407481588087011c00389b4806f0bc412f402b808600ac256803680df208441f874b10261664414400b80de002a008c01100150406080800a82171c9400540f581ea002a083c29300150416646800a81fb32ac00540f997b2002a027c04f001503de0c2800a81db0acc00540db83ea002a06cc1f70015035e0f9800a81ab07ac00540c98306002a063c20b00150316103800a818311ec00540b5830e002a059c20300150286050800a8147028c00540b183ce002a052c151001501fe23e800a8027029400540118022004a03dc0110279015e00884e2809f004423a4029802210aa00bc4ff002d0096012823d00fd009652a8a57046e293a00bc011015e000411481fd0346025c116802503ba005c5b8813102d5005e0b380290372005c1248243156500a60148a62804b00040d1822903fa052c14b80af00e200641168515004a06b4613816102ce299a012c011015e01c400c8001045207f40d1822d0a2a025c2378057036601ec1d5810b004a1fac3f787ed0e7e1f943f3804f0379009600e802511b2235c06088d280af02c400e876d11b22324003805710b102c63f587ef01b61cfa012c01d11b200740128bed10b102be000851e814f09fc2c7409f969e27dc67c409b87422d2204bc097003a193204bc0010d35024e636800a81230814005408d8242002a040c3d717e501e608887fa800300040054073865a283a02cc209001723cc3f9801d001623a202bc27716f500ae015803680ab098c45d4053800e0862021c04316122c3c2508b108087010c25584a51625010e0468b0a806f29e425484af168900ae25384b1168500a60148a56803f1d0c08487fa8017147401587f300031474005851b0002099c404800b80b2007c000807100aa002a00fc01f0a3600041338809003f007c28d8001055601c400380930002146c00f8007055601c41f380430156204440784d305aa00dc40a4043803e001c3fe801f000e010c02985990e85014e28d801f000e2032021c001003e001c16f401f803e146c00082ab00e2099c021401f8a360004155807100ae007c42a87d9104a20c409a881a803f000428d82ab00ae01c400f80728003002c08e8000809f0e743f3403793d2203a000c05912d6000402c80530a36046c43c83910f1a23ec027856a800301644b5805910f2014c09480790002016428d803703960244269809f12b6020400d817f12be0ec40c5409180b2146c4b6408180160b8410f82570bfa0bfc0548be280f3014c04080598056014e0298808803f007c08c809b1065014e405851b006e20342698c8900b2201201bc09712d600dc0488097014e146c1c8800b00f2014a053c09712d600dc5fc851b012e04bc048409f8252055c497409780560246404851b0122146c01b874317f2025a01bc0370a3602ba01bc0371011025e3e58097101900de00d8037169d) (ReplayFast.packedGroup 6 0xd2026c0b1029d00fe001817d0a8500de2968158804b14b4012803701d203d4026403781e200962968025007e021401b403f804a14b401f8062804b14b407a8025007e14b4026c06f08720c72012c08d02f201cc296802501a601345a080bd018604ea026c52d009a016c03c4025812a0094111804d00f10096012812300f102565ab829b01f50236046803f00e614b4631806e811b01cc29680f5082901ce00680850a5a01cc050806e80e7021429680f500e50226296806e810b10e4042407380de00dc01f8072809f01bc01b804701be2f1c0a9402d809e025425884a90229001e003802c80db001c08b4055800e0152010c0070041000e003800280d7001c3a1405d800e201a02cc0070f95013e04a8089094e047200ac0070029003e22780ec8013003c027800901b623b407c4009800e00240a580f6809f001c07b8009029601fc00e800f07ee036c04e80b5064603e200bc0070285003e0078009000e03dc09f80158426050a007c07f00260182004c00707ee025c004808d046208bc00a800f01ee052400b804f064603e402c8013032a01ac62e4017801e005400b80b5087a00f407c801300da01742278102803b0f541ed8124800f001c00e815680a7056c0294007828a284c2f58197000e00740aa8caf04e502161ac832480e7021461840538056014c0e6807280bf017c65183a3089e17b430789f1066e037202bc01300ad01ae066806a80db0334036413b819a0eba078c0cd028d00a607880288027004c01440eb875200a2071c0e3005103a6074802881c3038401440e781d600a206fc0e70051019e033802880cb019401440bd817a00a205fc0bf005102ee05d802881430284014403381be00a2000c0010065015e03f8310809f015c027812481df03bc0144011827600420acc1dd028200f20a6c1d7029904a60218148808f011c013411f8a1e02ba08dc4ad004d011e023811b095a0452038c07100e60cc409440d5815a035407641198a2a02ba06ac3310255034606b80ed065a04aa04fc119023e0cc408a401f803e035465d403581a200d421b8577005a162c04f4049850a0562000c001009103de00080f680670004019415b8002059a0acc001128d055e000878282ab00044394153836205460ec803c829b06b401e4109821200740a6880a829f00041678934829b000400e87ff0ffa0c5c10c4055800201520a4c259000225120a3c00102d504260008108809b00040264145800208620a1c0011001011e251849f01d900260048046812b002404a404d80120132089c009022503e600480f881270024049400b8012002a008c0090021042e004810a81eb002407a41418012071209fc00906a104f60048cd480d30024034413b80120a7209cc009145d04d60048af082630024570412f801228aa096c009148104ae0048afe8253002455b412780122c9a092c0090a0504860048a42823f0024595411d80122cc208dc009160d04660048a08822b002459a411180122b92086c0091469041600482a28207002450240ed80122c0a072c00915a1035e0048b00819f002451640c780122722062c009144902ce0048ade815b00244fa40ab80122922053c009148902960048a1e8147002457a409b8012273204cc00915f102460048a3e81130024596408380122ae2040c00900c60d7c0484063801202ca02cc0090381014e0048aac8093014c0f7402780122af4000802702d500de00480908053000411d4027801200dc004802700922bcc5828029148e03345998083019e281c02281cf011228c40778059178e0ea41908b2906620204031402780122c1457180c71666070c55e80090052291c06680e501d2281c5978045004d020629b853b090a163416c8098809300245998009160a00a4523819b0b0a152402480cd157a02245188077016e05340404089801203a42588b2e805300240448009165e00a4599408981c62af2041c00915790206004800104a501ce0048aba80e300244ed406f8012031a030c00900b1015608287dc805b00b402a404d82ce064a023c41d082e015c0524027804e0222021c043141a2ce41988b3c8087010c50583331675010e1978072806f2c1459984a7166d00ae0048aa0805312ac2588b048037016c00bc1030013000400481670086005c037801b19822a9a00dc029048e006a014cac5095a2b1a00fc1f1093a219200dcaaf095a2ac2004c0530012010c00d821904d232242f58b670e86010c5e188068037043441e883b07ce101c2f58b671786011a004c517001200a4076851d0086046c026801f0fa21cf43ed811104fe0782004c50109fa03b400d80710086035c00483dd027207c4041814a805300dc00e80ed0a3a010c0388517024a00ac0308028806f01c4055401b8a2e006c28e8115003603b428e8043005200dc086874b00c31e7c5db8760806f006c28e80ed023200ae0218071023e063c04040298f6a26540c7883e803703b428e8043003a145c00d8061003e00a4015875880531474076851700c205ac0f4851d01da007c00e804300521d24015c27f013500a627f84dd042609745c4401f803a010c01b88530eaa02b4425401b8036145c076851d09fe028c009802b009a025c12e81d1003e09e401482c504bd007e026801d012e007c16282cb04be1f4200fc01d0086007c053402b803a)) (q (ReplayFast.packedGroup 5 0x6600a80250032052400e83310259007600a809b0033009400980010386129c06c801d013e052200ac0150022007c09040018022000400c401f8066020a00cc0d90165000600a8013094e03640738a97002a039c00080d91526007c00a80e7002607e406c8021150e0064510402181b2005407380e1146d007e00a80e70152144c0348016803b27b40a84019805e0a24010401381b203940fc8013002228a400c89c701ce288a00cc01303f200445148025144e0cc40e48c3b008a28740718a228027004406b8013085e03640128141015a0354095810f000d004e217801300ee001c0e380988027004404880e101ad004625880110026000409540138026005606c8158802712ac0134011865a0522000c001063d003e0008c22801b0004024400b827a053a004c9e5029d000e143849c8003000c00080150055000e07880018002002c057800d00020524001800901d60204027835906be01c41ae81ab0696003c0458019046a004401f80c4802304c407284a7023e0442007c17909d60004032806700f60142006c00d029100260a48009001b0154007803c8013032403c810700020e1c0a2805d00da1862001c00102920e1c0738025001a000c227803d01920024083801108de03640098145034a053c09e815a802700340a48003089e00f40648009015d004608d80d480070034000802501d2038c07380eb02920e1c1a580d5020604e405381270656000c03b80450a8614fc2a285270b7214e42c885470b1a004403080a308de01f405c81e508ba12ca008c547008a00bc03b80d9008e009c5e382f3026a06dc0b78023042a066405b80ff059a0e5a006c001004a038c07380e901d605240a98081178e003406a81410272029c0988035024d003606a84a7013d002e012801301f1000600e801300ae004401680130002002c02d80c10645002e0098001001a00ec020802900150006009800100c604cc01b8515002200e400f8c0f178e053201cc037002600445ab81a9006600a201bc0130022015c016c2ed05de0422000c01306ce0364000801105de04f4009805702110006009810106ce03640088093000200e40b0804b006602ec09b80d28003004409e801302660d9c02b80ef017e046411983ab000204a2008c013029200b400880ef0052053c085852d002e016416480428053016c275803702b2040406c81048023004c01681490022018c2968101026604140a780170a5a034402a80c900d6016423680788023004c02d80c1005a056c014801f0096021c5f480cb092600440338053007900b6289802c80af01fc02d401d815e015c03f801c80b702241b3403580ee) (q (ReplayFast.packedGroup 3 0xc07e8000800b017c00b40018002041a001c00d028a0174036839a8003000c000815a800700342788473004e000c00781128007003423980270876006a000c14509e202bc00682010006002c0048489001a11cc0478001004d000e00b800d073a0fc423982130b8217bc1008603096e12240044001800210bc00981c3000600140fc8011019e009409781490662031c07380c4800b01dc00340038026129c00a801901c2039c51e8019002a004c00081c3007a019c03280e1004a10bc0fc81790006013406980f3014a04b40038005015600c40864003803200540098001038610bc07380e103f2286c00380750005) (ReplayFast.packedGroup 0 0xd605140a48005007a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17863 : (runProg 6 (evenMask 217) (s17863,get4 s17863 0) p17863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h22 h23 h30 h56 h64 h74 h78 h87 h88 h92 h108 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u124 (R u108 (R u107 Z2271 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2274 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2276 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2278 107) 108) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have good : Claims4 f s17863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5105 u23 23) u78 78) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1141,(R (R Z6843 u92 92) u116 116),Z1141,Z1141⟩,(R u45 (R u43 Z2395 43) 45),Z3828⟩,⟨⟨(R u1 Z213 1),Z5236,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1430,(R (R (R Z7263 u30 30) u74 74) u122 122),Z1430,Z1430⟩,(R Z2782 u120 120),Z4245⟩,⟨⟨Z466,(R (R Z5455 u22 22) u100 100),Z466,Z466⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7654 u30 30) u88 88),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u128 Z3200 128),(R Z4750 u76 76)⟩,⟨⟨(R Z908 u22 22),Z5652,(R Z908 u22 22),(R Z908 u22 22)⟩,(R (R Z2044 u99 99) u111 111),Z3500,(R (R (R Z4968 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨Z35,(R Z5128 u78 78),Z35,Z35⟩,⟨Z1283,(R Z6917 u16 16),Z1283,Z1283⟩,(R u113 Z2515 113),Z3880⟩,⟨⟨Z276,(R Z5287 u112 112),Z276,Z276⟩,⟨Z1515,(R (R (R Z7334 u16 16) u30 30) u88 88),Z1515,Z1515⟩,(R u56 Z2843 56),(R (R Z4392 u23 23) u87 87)⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R Z5520 u23 23) u87 87),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1780 u100 100),(R Z7770 u30 30),(R Z1780 u100 100),(R Z1780 u100 100)⟩,Z3317,(R (R Z4804 u22 22) u100 100)⟩,⟨⟨Z972,Z5737,Z972,Z972⟩,(R u56 Z2065 56),Z3591,(R Z5004 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5158 u78 78) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1317,(R Z7138 u30 30),Z1317,Z1317⟩,(R u49 Z2576 49),(R Z4084 u76 76)⟩,⟨⟨Z341,(R (R (R Z5335 u23 23) u87 87) u112 112),Z341,Z341⟩,⟨(R Z1570 u78 78),(R Z7373 u16 16),(R Z1570 u78 78),(R Z1570 u78 78)⟩,Z2952,(R Z4452 u112 112)⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z5540 u23 23) u87 87),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1913,(R Z7834 u116 116),Z1913,Z1913⟩,Z3373,(R (R (R Z4906 u22 22) u76 76) u78 78)⟩,⟨⟨Z1000,(R (R Z5856 u106 106) u112 112),Z1000,Z1000⟩,(R u43 Z2223 43),Z3651,(R (R Z5046 u76 76) u106 106)⟩⟩,⟨⟨⟨Z162,(R Z5210 u22 22),Z162,Z162⟩,⟨Z1365,(R (R Z7185 u16 16) u74 74),Z1365,Z1365⟩,(R u113 Z2712 113),(R (R Z4168 u78 78) u106 106)⟩,⟨⟨Z386,(R Z5410 u112 112),Z386,Z386⟩,⟨Z1599,(R (R Z7456 u30 30) u116 116),Z1599,Z1599⟩,(R u109 Z3137 109),Z4588⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R (R Z5570 u23 23) u87 87),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,Z1989,Z3454,(R Z4927 u76 76)⟩,⟨⟨(R (R Z1063 u22 22) u23 23),(R Z6781 u88 88),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3716,(R Z5077 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R (R Z5110 u23 23) u78 78) u87 87) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1145 u88 88),(R Z6853 u30 30),(R Z1145 u88 88),(R Z1145 u88 88)⟩,(R (R Z2459 u16 16) u64 64),Z3842⟩,⟨⟨(R u65 Z233 65),(R Z5252 u106 106),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1477,(R (R Z7295 u16 16) u88 88),Z1477,Z1477⟩,Z2787,(R Z4320 u22 22)⟩,⟨⟨Z475,(R (R Z5480 u22 22) u100 100),Z475,Z475⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z7673 u88 88) u116 116),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,(R Z3234 u64 64),(R Z4758 u78 78)⟩,⟨⟨Z924,(R (R Z5693 u106 106) u112 112),Z924,Z924⟩,Z2050,Z3521,(R (R (R Z4972 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5138 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1296,(R Z6976 u88 88),Z1296,Z1296⟩,(R u113 Z2519 113),Z3886⟩,⟨⟨(R Z297 u78 78),(R Z5302 u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1546,(R (R Z7343 u16 16) u92 92),Z1546,Z1546⟩,(R u56 Z2850 56),(R (R (R Z4400 u23 23) u87 87) u106 106)⟩,⟨⟨(R u45 Z622 45),(R (R Z5524 u23 23) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1807,(R Z7778 u30 30),Z1807,Z1807⟩,Z3324,(R (R Z4814 u23 23) u87 87)⟩,⟨⟨(R Z988 u87 87),(R Z5746 u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,Z2079,Z3613,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5173 u78 78) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1327,(R (R Z7143 u30 30) u122 122),Z1327,Z1327⟩,(R u49 Z2588 49),(R Z4120 u76 76)⟩,⟨⟨(R Z349 u87 87),Z5353,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1575,(R Z7399 u88 88),Z1575,Z1575⟩,(R Z2970 u60 60),Z4484⟩,⟨⟨(R Z696 u30 30),(R (R Z5544 u23 23) u87 87),(R Z696 u30 30),(R Z696 u30 30)⟩,Z1939,Z3388,(R (R Z4910 u76 76) u78 78)⟩,⟨⟨Z1005,(R Z6722 u30 30),Z1005,Z1005⟩,(R u45 Z2300 45),Z3672,(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5220 u22 22),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1385,(R (R Z7193 u30 30) u74 74),Z1385,Z1385⟩,(R u113 Z2719 113),(R Z4196 u22 22)⟩,⟨⟨Z394,(R (R (R Z5421 u22 22) u23 23) u87 87),Z394,Z394⟩,⟨Z1610,(R (R Z7502 u88 88) u92 92),Z1610,Z1610⟩,(R u109 Z3145 109),Z4644⟩,⟨⟨(R (R Z827 u78 78) u112 112),(R (R (R Z5576 u23 23) u87 87) u106 106),(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,Z1993,Z3460,(R Z4936 u76 76)⟩,⟨⟨Z1077,(R Z6794 u88 88),Z1077,Z1077⟩,(R u45 Z2333 45),Z3758,(R Z5081 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5116 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u56 Z1220 56),Z6863,(R u56 Z1220 56),(R u56 Z1220 56)⟩,(R u49 Z2505 49),Z3866⟩,⟨⟨Z249,(R Z5259 u100 100),Z249,Z249⟩,⟨Z1492,(R Z7299 u16 16),Z1492,Z1492⟩,Z2804,(R (R Z4372 u23 23) u87 87)⟩,⟨⟨Z484,(R (R Z5509 u23 23) u87 87),Z484,Z484⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7679 u88 88) u116 116),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u128 Z3241 128),(R Z4769 u22 22)⟩,⟨⟨Z931,(R Z5712 u112 112),Z931,Z931⟩,Z2054,Z3555,(R (R (R Z4978 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5146 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1305,(R Z7005 u30 30),Z1305,Z1305⟩,(R u49 Z2527 49),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨Z309,(R (R (R Z5313 u22 22) u23 23) u87 87),Z309,Z309⟩,⟨Z1552,(R (R Z7358 u16 16) u92 92),Z1552,Z1552⟩,(R u56 Z2859 56),(R (R Z4413 u23 23) u87 87)⟩,⟨⟨(R u45 Z631 45),(R (R Z5530 u23 23) u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1853,(R Z7784 u30 30),Z1853,Z1853⟩,Z3337,(R (R (R Z4821 u23 23) u87 87) u112 112)⟩,⟨⟨Z992,(R Z5768 u106 106),Z992,Z992⟩,(R u45 (R u43 Z2103 43) 45),Z3618,(R (R Z5016 u76 76) u112 112)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R (R Z5185 u78 78) u112 112),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨(R (R (R Z1356 u74 74) u92 92) u122 122),(R (R Z7174 u16 16) u74 74),(R (R (R Z1356 u74 74) u92 92) u122 122),(R (R (R Z1356 u74 74) u92 92) u122 122)⟩,(R Z2652 u60 60),(R Z4140 u78 78)⟩,⟨⟨Z356,(R Z5368 u112 112),Z356,Z356⟩,⟨Z1582,(R (R Z7425 u30 30) u88 88),Z1582,Z1582⟩,Z3105,Z4524⟩,⟨⟨(R Z747 u16 16),(R (R Z5550 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,Z1964,Z3417,(R (R Z4914 u76 76) u78 78)⟩,⟨⟨Z1009,(R (R Z6748 u16 16) u74 74),Z1009,Z1009⟩,(R u45 Z2311 45),Z3682,(R Z5062 u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5224 u23 23) u87 87),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R Z7246 u74 74) u122 122),(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,(R u56 Z2745 56),Z4208⟩,⟨⟨(R Z403 u88 88),(R (R (R (R Z5425 u22 22) u23 23) u87 87) u106 106),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R Z1620 u87 87),(R (R Z7534 u30 30) u116 116),(R Z1620 u87 87),(R Z1620 u87 87)⟩,Z3158,(R (R Z4676 u106 106) u112 112)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5602 u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z2017,Z3465,(R Z4951 u76 76)⟩,⟨⟨(R Z1094 u87 87),Z6812,(R Z1094 u87 87),(R Z1094 u87 87)⟩,(R u45 Z2337 45),Z3762,(R Z5087 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5122 u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1255,(R Z6872 u122 122),Z1255,Z1255⟩,(R u113 Z2509 113),Z3875⟩,⟨⟨(R Z268 u22 22),Z5266,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1499,(R (R Z7308 u16 16) u88 88),Z1499,Z1499⟩,(R (R Z2836 u87 87) u120 120),(R (R Z4380 u23 23) u87 87)⟩,⟨⟨(R u43 Z522 43),(R (R Z5514 u23 23) u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1754,(R Z7697 u30 30),Z1754,Z1754⟩,(R u128 Z3294 128),(R (R Z4785 u23 23) u87 87)⟩,⟨⟨(R Z957 u23 23),(R Z5723 u100 100),(R Z957 u23 23),(R Z957 u23 23)⟩,(R u56 Z2059 56),Z3579,(R (R Z4986 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5151 u78 78) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1310,(R (R Z7059 u16 16) u30 30),Z1310,Z1310⟩,(R u113 Z2554 113),(R (R (R Z4068 u23 23) u76 76) u87 87)⟩,⟨⟨(R Z323 u23 23),(R (R Z5329 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1560,(R (R Z7364 u16 16) u30 30),Z1560,Z1560⟩,(R (R u56 Z2865 56) u64 64),Z4424⟩,⟨⟨(R u109 Z659 109),(R (R Z5534 u23 23) u87 87),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1863 u44 44),Z7797,(R Z1863 u44 44),(R Z1863 u44 44)⟩,Z3353,Z4867⟩,⟨⟨Z996,(R Z5778 u106 106),Z996,Z996⟩,(R Z2178 u44 44),Z3635,(R Z5034 u76 76)⟩⟩,⟨⟨⟨Z158,Z5198,Z158,Z158⟩,⟨Z1360,(R (R (R Z7179 u16 16) u30 30) u74 74),Z1360,Z1360⟩,(R u49 Z2688 49),(R (R Z4156 u78 78) u100 100)⟩,⟨⟨(R Z379 u16 16),(R Z5377 u112 112),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1591,(R (R Z7444 u30 30) u92 92),Z1591,Z1591⟩,(R u45 Z3117 45),(R Z4556 u100 100)⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R (R (R Z5560 u23 23) u87 87) u106 106),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,Z1981,Z3434,(R (R Z4920 u76 76) u78 78)⟩,⟨⟨(R (R Z1038 u88 88) u116 116),(R Z6761 u74 74),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,(R u109 Z2317 109),Z3708,(R Z5071 u78 78)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R (R Z5230 u23 23) u87 87) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1418,(R (R (R Z7255 u74 74) u92 92) u122 122),Z1418,Z1418⟩,Z2778,Z4224⟩,⟨⟨(R u65 Z449 65),(R Z5433 u22 22),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R (R Z7643 u30 30) u88 88) u92 92),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R (R Z3182 u30 30) u64 64),Z4732⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5641 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2025,Z3491,(R (R (R Z4960 u22 22) u76 76) u106 106)⟩,⟨⟨Z1131,(R (R Z6824 u88 88) u116 116),Z1131,Z1131⟩,(R (R (R Z2381 u78 78) u106 106) u112 112),Z3767,(R (R Z5101 u22 22) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R (R Z5106 u23 23) u78 78) u87 87) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1142 u88 88),(R Z6850 u30 30),(R Z1142 u88 88),(R Z1142 u88 88)⟩,(R (R Z2456 u44 44) u64 64),Z3829⟩,⟨⟨(R u65 Z221 65),(R Z5241 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1435 u60 60),(R Z7272 u74 74),(R Z1435 u60 60),(R Z1435 u60 60)⟩,(R Z2784 u120 120),Z4247⟩,⟨⟨Z470,(R (R Z5458 u22 22) u106 106),Z470,Z470⟩,⟨(R u128 Z1655 128),(R (R (R Z7655 u30 30) u88 88) u116 116),(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R Z3209 u122 122),(R Z4751 u78 78)⟩,⟨⟨Z920,Z5664,Z920,Z920⟩,(R Z2046 u111 111),Z3501,(R (R (R Z4969 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5133 u78 78) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1286,(R (R Z6920 u16 16) u88 88),Z1286,Z1286⟩,(R u113 Z2516 113),Z3881⟩,⟨⟨Z285,Z5296,Z285,Z285⟩,⟨Z1516,(R (R (R Z7338 u16 16) u88 88) u116 116),Z1516,Z1516⟩,(R u56 Z2844 56),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R Z5521 u23 23) u87 87),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R (R Z1781 u100 100) u106 106),(R Z7773 u30 30),(R (R Z1781 u100 100) u106 106),(R (R Z1781 u100 100) u106 106)⟩,Z3318,(R Z4811 u22 22)⟩,⟨⟨(R Z983 u87 87),(R (R Z5738 u106 106) u112 112),(R Z983 u87 87),(R Z983 u87 87)⟩,(R u56 Z2066 56),Z3606,(R Z5005 u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5160 u78 78) u100 100) u112 112),Z88,Z88⟩,⟨Z1321,(R Z7139 u30 30),Z1321,Z1321⟩,(R u49 Z2577 49),(R (R Z4100 u76 76) u106 106)⟩,⟨⟨Z344,(R (R Z5338 u23 23) u87 87),Z344,Z344⟩,⟨(R Z1571 u78 78),(R (R Z7388 u16 16) u116 116),(R Z1571 u78 78),(R Z1571 u78 78)⟩,Z2963,Z4464⟩,⟨⟨(R Z693 u16 16),(R (R Z5541 u23 23) u87 87),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u109 Z1918 109),Z7837,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3375,(R (R (R (R Z4907 u23 23) u76 76) u78 78) u87 87)⟩,⟨⟨Z1002,(R Z5862 u106 106),Z1002,Z1002⟩,(R u43 Z2224 43),Z3654,(R (R Z5049 u76 76) u112 112)⟩⟩,⟨⟨⟨Z164,(R Z5211 u22 22),Z164,Z164⟩,⟨Z1371,(R (R (R Z7186 u16 16) u74 74) u122 122),Z1371,Z1371⟩,(R u113 Z2713 113),(R (R Z4172 u78 78) u112 112)⟩,⟨⟨Z388,(R Z5411 u112 112),Z388,Z388⟩,⟨Z1601,(R Z7457 u30 30),Z1601,Z1601⟩,(R u109 Z3139 109),(R (R Z4604 u100 100) u112 112)⟩,⟨⟨Z811,(R (R Z5571 u23 23) u87 87),Z811,Z811⟩,Z1990,Z3455,(R Z4930 u76 76)⟩,⟨⟨(R (R Z1064 u22 22) u23 23),(R Z6784 u30 30),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,(R u45 Z2330 45),Z3733,(R Z5078 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5113 u23 23) u78 78) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u88 88),Z6856,(R Z1147 u88 88),(R Z1147 u88 88)⟩,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3847⟩,⟨⟨(R u65 Z237 65),(R Z5253 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1489 u30 30),(R Z7296 u16 16),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u56 Z2789 56),(R Z4321 u22 22)⟩,⟨⟨Z477,(R (R (R Z5494 u22 22) u106 106) u112 112),Z477,Z477⟩,⟨Z1678,(R Z7674 u88 88),Z1678,Z1678⟩,(R Z3235 u64 64),(R (R Z4763 u78 78) u112 112)⟩,⟨⟨Z926,(R Z5700 u112 112),Z926,Z926⟩,Z2051,Z3546,(R (R (R (R Z4973 u23 23) u76 76) u87 87) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5139 u78 78) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1299,(R Z7002 u30 30),Z1299,Z1299⟩,(R u113 Z2521 113),Z3906⟩,⟨⟨(R Z299 u78 78),(R Z5305 u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1547,(R Z7349 u16 16),Z1547,Z1547⟩,(R u56 Z2852 56),(R (R (R Z4401 u23 23) u87 87) u112 112)⟩,⟨⟨(R u45 Z625 45),(R (R Z5525 u23 23) u87 87),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1841,(R Z7779 u30 30),Z1841,Z1841⟩,Z3325,(R (R Z4815 u23 23) u87 87)⟩,⟨⟨Z989,Z5752,Z989,Z989⟩,(R (R (R Z2096 u100 100) u112 112) u120 120),Z3614,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5178 u78 78) u106 106) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1338,Z7159,Z1338,Z1338⟩,(R u49 Z2591 49),(R Z4124 u78 78)⟩,⟨⟨(R Z352 u87 87),(R Z5358 u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1576,(R Z7401 u92 92),Z1576,Z1576⟩,(R u43 Z3011 43),(R Z4492 u106 106)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z5545 u23 23) u87 87) u106 106),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1943,Z3399,(R (R Z4911 u76 76) u78 78)⟩,⟨⟨Z1006,Z6725,Z1006,Z1006⟩,(R u45 Z2301 45),Z3675,(R (R (R Z5059 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R Z5221 u22 22),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1397,(R (R Z7200 u74 74) u122 122),Z1397,Z1397⟩,(R u113 Z2720 113),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨Z397,(R (R (R (R Z5422 u22 22) u23 23) u87 87) u100 100),Z397,Z397⟩,⟨Z1611,(R (R Z7503 u30 30) u88 88),Z1611,Z1611⟩,(R u109 Z3147 109),Z4648⟩,⟨⟨(R (R (R Z829 u76 76) u78 78) u112 112),(R (R (R Z5579 u23 23) u87 87) u112 112),(R (R (R Z829 u76 76) u78 78) u112 112),(R (R (R Z829 u76 76) u78 78) u112 112)⟩,Z1994,Z3462,(R (R (R Z4938 u23 23) u76 76) u87 87)⟩,⟨⟨Z1078,(R Z6796 u92 92),Z1078,Z1078⟩,(R u45 Z2334 45),Z3759,(R (R Z5082 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5117 u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u56 Z1221 56),(R Z6869 u116 116),(R u56 Z1221 56),(R u56 Z1221 56)⟩,(R u113 Z2506 113),Z3868⟩,⟨⟨Z256,Z5260,Z256,Z256⟩,⟨Z1493,(R Z7300 u16 16),Z1493,Z1493⟩,Z2830,(R (R Z4373 u23 23) u87 87)⟩,⟨⟨(R u43 Z516 43),(R (R Z5510 u23 23) u87 87),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7682 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u128 Z3246 128),Z4771⟩,⟨⟨Z932,Z5715,Z932,Z932⟩,(R u56 Z2055 56),Z3557,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5147 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1306,Z7024,Z1306,Z1306⟩,(R u49 Z2528 49),(R (R Z4052 u76 76) u78 78)⟩,⟨⟨Z315,(R (R Z5321 u22 22) u106 106),Z315,Z315⟩,⟨Z1554,(R (R (R Z7360 u16 16) u92 92) u122 122),Z1554,Z1554⟩,(R (R u56 Z2861 56) u64 64),(R (R Z4414 u23 23) u87 87)⟩,⟨⟨(R u45 Z633 45),(R (R Z5531 u23 23) u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1856,(R (R Z7787 u30 30) u116 116),Z1856,Z1856⟩,Z3339,(R (R Z4824 u23 23) u87 87)⟩,⟨⟨Z993,Z5772,Z993,Z993⟩,(R u45 (R u43 Z2115 43) 45),Z3619,(R Z5019 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5186 u78 78) u112 112),Z141,Z141⟩,⟨(R (R (R Z1357 u74 74) u92 92) u122 122),(R (R (R Z7176 u16 16) u74 74) u88 88),(R (R (R Z1357 u74 74) u92 92) u122 122),(R (R (R Z1357 u74 74) u92 92) u122 122)⟩,Z2681,(R Z4142 u78 78)⟩,⟨⟨Z369,(R Z5373 u100 100),Z369,Z369⟩,⟨Z1584,(R (R Z7429 u88 88) u116 116),Z1584,Z1584⟩,(R u45 Z3108 45),Z4548⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5553 u23 23) u87 87) u100 100) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1967,Z3418,(R (R (R Z4915 u76 76) u78 78) u106 106)⟩,⟨⟨Z1018,(R (R Z6752 u74 74) u88 88),Z1018,Z1018⟩,(R u45 Z2312 45),Z3684,(R (R Z5064 u78 78) u100 100)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5225 u23 23) u87 87),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1412 u75 75) u123 123),(R (R (R Z7248 u30 30) u74 74) u92 92),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,(R u56 Z2748 56),Z4212⟩,⟨⟨Z406,(R (R (R (R Z5426 u22 22) u23 23) u87 87) u112 112),Z406,Z406⟩,⟨(R Z1622 u87 87),(R Z7535 u30 30),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R Z3179 u64 64),(R Z4692 u106 106)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5603 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2018,Z3467,(R (R (R (R Z4952 u22 22) u23 23) u76 76) u87 87)⟩,⟨⟨Z1126,(R (R Z6819 u88 88) u92 92),Z1126,Z1126⟩,(R u45 Z2338 45),Z3763,(R (R (R (R Z5088 u22 22) u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5125 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1278,(R Z6885 u16 16),Z1278,Z1278⟩,(R u113 Z2511 113),Z3876⟩,⟨⟨(R Z270 u22 22),Z5267,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1503,(R Z7316 u16 16),Z1503,Z1503⟩,(R (R Z2837 u87 87) u120 120),(R (R Z4382 u23 23) u87 87)⟩,⟨⟨(R u43 Z525 43),(R (R (R Z5515 u23 23) u87 87) u106 106),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1756,(R (R Z7733 u30 30) u92 92),Z1756,Z1756⟩,(R u128 (R u124 Z3297 124) 128),(R (R (R Z4799 u22 22) u23 23) u87 87)⟩,⟨⟨(R Z959 u23 23),Z5730,(R Z959 u23 23),(R Z959 u23 23)⟩,Z2060,Z3581,(R Z4990 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5152 u78 78) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1311,(R Z7062 u16 16),Z1311,Z1311⟩,(R u113 Z2555 113),(R Z4072 u76 76)⟩,⟨⟨Z328,(R (R Z5330 u23 23) u87 87),Z328,Z328⟩,⟨Z1563,(R (R (R Z7365 u16 16) u30 30) u116 116),Z1563,Z1563⟩,(R u49 Z2902 49),Z4432⟩,⟨⟨(R u109 Z660 109),(R (R Z5535 u23 23) u87 87),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1890,(R Z7798 u116 116),Z1890,Z1890⟩,Z3357,Z4903⟩,⟨⟨Z997,(R Z5830 u112 112),Z997,Z997⟩,(R u43 Z2218 43),Z3637,(R Z5041 u76 76)⟩⟩,⟨⟨⟨Z159,(R Z5203 u112 112),Z159,Z159⟩,⟨Z1361,(R (R Z7180 u16 16) u74 74),Z1361,Z1361⟩,(R u49 Z2694 49),(R (R Z4165 u78 78) u106 106)⟩,⟨⟨Z381,Z5380,Z381,Z381⟩,⟨(R Z1593 u23 23),(R (R Z7448 u92 92) u116 116),(R Z1593 u23 23),(R Z1593 u23 23)⟩,(R u45 Z3119 45),Z4560⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R (R (R Z5561 u23 23) u87 87) u112 112),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,Z1982,Z3439,(R (R Z4922 u22 22) u76 76)⟩,⟨⟨(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R Z6770 u16 16) u30 30),(R (R (R Z1040 u88 88) u92 92) u116 116),(R (R (R Z1040 u88 88) u92 92) u116 116)⟩,(R u109 Z2325 109),Z3710,(R Z5072 u78 78)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5233 u23 23) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1419,(R (R Z7257 u30 30) u74 74),Z1419,Z1419⟩,Z2779,(R Z4229 u106 106)⟩,⟨⟨(R (R (R Z455 u74 74) u75 75) u105 105),(R (R Z5445 u22 22) u100 100),(R (R (R Z455 u74 74) u75 75) u105 105),(R (R (R Z455 u74 74) u75 75) u105 105)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z7647 u88 88) u92 92) u116 116),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R (R Z3184 u30 30) u64 64),(R Z4734 u76 76)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5642 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2032,Z3493,(R (R Z4965 u22 22) u76 76)⟩,⟨⟨Z1138,Z6833,Z1138,Z1138⟩,(R u45 (R u43 Z2383 43) 45),Z3773,(R (R (R Z5102 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5107 u23 23) u78 78) u87 87),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1143 u88 88),(R (R Z6851 u30 30) u116 116),(R Z1143 u88 88),(R Z1143 u88 88)⟩,(R (R Z2457 u16 16) u44 44),Z3830⟩,⟨⟨(R u65 Z226 65),(R Z5242 u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1437 u60 60),(R Z7280 u74 74),(R Z1437 u60 60),(R Z1437 u60 60)⟩,Z2785,Z4248⟩,⟨⟨Z471,(R Z5463 u22 22),Z471,Z471⟩,⟨(R u128 Z1661 128),(R (R Z7656 u30 30) u88 88),(R u128 Z1661 128),(R u128 Z1661 128)⟩,Z3211,(R (R (R Z4754 u23 23) u78 78) u87 87)⟩,⟨⟨Z921,(R Z5666 u106 106),Z921,Z921⟩,(R (R Z2048 u99 99) u111 111),Z3505,(R (R (R (R Z4970 u23 23) u76 76) u87 87) u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5136 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1292,(R (R Z6923 u16 16) u30 30),Z1292,Z1292⟩,(R u113 Z2517 113),Z3882⟩,⟨⟨Z289,(R (R Z5298 u106 106) u112 112),Z289,Z289⟩,⟨Z1517,(R (R Z7339 u16 16) u88 88),Z1517,Z1517⟩,(R u56 Z2846 56),(R (R (R Z4397 u23 23) u87 87) u106 106)⟩,⟨⟨(R (R Z591 u16 16) u44 44),(R (R Z5522 u23 23) u87 87),(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1782 u106 106),(R (R Z7774 u30 30) u122 122),(R Z1782 u106 106),(R Z1782 u106 106)⟩,Z3321,(R Z4812 u22 22)⟩,⟨⟨(R Z984 u87 87),(R Z5741 u106 106),(R Z984 u87 87),(R Z984 u87 87)⟩,Z2067,Z3608,(R (R Z5006 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5166 u78 78) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1322,(R (R Z7140 u30 30) u116 116),Z1322,Z1322⟩,(R u49 Z2578 49),(R (R Z4104 u76 76) u112 112)⟩,⟨⟨(R Z347 u87 87),(R (R Z5339 u23 23) u87 87),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1572,(R (R (R Z7390 u16 16) u116 116) u122 122),Z1572,Z1572⟩,Z2965,Z4476⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R (R Z5542 u23 23) u87 87) u100 100),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u109 Z1924 109),(R Z7843 u116 116),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z3378,(R (R Z4908 u76 76) u78 78)⟩,⟨⟨Z1003,Z6007,Z1003,Z1003⟩,(R (R u43 Z2225 43) u44 44),Z3665,(R (R Z5050 u76 76) u112 112)⟩⟩,⟨⟨⟨Z173,(R (R Z5213 u22 22) u100 100),Z173,Z173⟩,⟨Z1383,(R Z7191 u74 74),Z1383,Z1383⟩,(R u113 Z2714 113),(R Z4184 u78 78)⟩,⟨⟨Z390,(R (R (R Z5418 u22 22) u23 23) u87 87),Z390,Z390⟩,⟨Z1604,(R Z7458 u30 30),Z1604,Z1604⟩,(R u109 Z3141 109),(R Z4616 u100 100)⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R (R Z5572 u23 23) u87 87) u106 106) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112),(R (R (R Z825 u76 76) u78 78) u112 112)⟩,Z1991,Z3456,(R (R Z4931 u76 76) u106 106)⟩,⟨⟨(R (R Z1065 u22 22) u23 23),Z6787,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,(R u45 Z2331 45),Z3735,(R (R Z5079 u78 78) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5114 u23 23) u78 78) u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1218,Z6857,Z1218,Z1218⟩,(R u49 Z2497 49),Z3854⟩,⟨⟨(R u65 Z239 65),Z5256,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1490 u30 30),(R (R Z7297 u16 16) u92 92),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u56 Z2792 56),(R Z4325 u22 22)⟩,⟨⟨Z478,(R (R Z5498 u22 22) u106 106),Z478,Z478⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z7675 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z3236 u64 64),(R Z4766 u78 78)⟩,⟨⟨Z927,(R Z5701 u112 112),Z927,Z927⟩,(R u56 Z2052 56),Z3550,(R (R (R (R Z4974 u23 23) u76 76) u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5142 u78 78) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1301,(R Z7003 u30 30),Z1301,Z1301⟩,(R u49 Z2524 49),(R (R Z3918 u23 23) u87 87)⟩,⟨⟨Z300,(R Z5306 u112 112),Z300,Z300⟩,⟨Z1549,(R (R (R Z7353 u16 16) u30 30) u92 92),Z1549,Z1549⟩,(R u56 Z2853 56),(R (R (R Z4403 u23 23) u87 87) u112 112)⟩,⟨⟨(R u45 Z627 45),(R (R (R Z5526 u23 23) u87 87) u106 106),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1849,(R (R Z7782 u30 30) u116 116),Z1849,Z1849⟩,Z3326,(R (R Z4816 u23 23) u87 87)⟩,⟨⟨Z990,Z5766,Z990,Z990⟩,(R (R Z2099 u112 112) u120 120),Z3615,(R Z5014 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5181 u78 78) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z7160,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,(R u113 Z2614 113),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨Z353,Z5363,Z353,Z353⟩,⟨Z1578,(R Z7406 u116 116),Z1578,Z1578⟩,(R u43 Z3016 43),Z4508⟩,⟨⟨Z724,(R (R (R Z5546 u23 23) u87 87) u112 112),Z724,Z724⟩,Z1950,Z3403,(R (R (R Z4912 u76 76) u78 78) u100 100)⟩,⟨⟨Z1007,(R Z6739 u30 30),Z1007,Z1007⟩,(R u45 Z2309 45),Z3677,(R Z5060 u78 78)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z5222 u23 23) u87 87),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1407 u75 75) u92 92),(R (R (R Z7229 u30 30) u74 74) u88 88),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,(R u113 Z2726 113),Z4204⟩,⟨⟨(R Z400 u88 88),(R (R (R Z5423 u22 22) u23 23) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1614,(R (R Z7507 u88 88) u116 116),Z1614,Z1614⟩,(R u109 Z3150 109),(R (R Z4673 u106 106) u112 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5580 u23 23) u87 87) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1995,Z3463,(R Z4942 u76 76)⟩,⟨⟨(R Z1091 u87 87),Z6800,(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u45 Z2335 45),Z3760,(R (R Z5083 u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5118 u78 78) u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1222 u22 22) u23 23),Z6870,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,(R u113 Z2507 113),Z3873⟩,⟨⟨Z258,Z5261,Z258,Z258⟩,⟨Z1497,(R (R Z7302 u16 16) u116 116),Z1497,Z1497⟩,(R Z2834 u120 120),(R (R Z4376 u23 23) u87 87)⟩,⟨⟨(R u43 Z519 43),(R (R Z5511 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1731,(R (R Z7688 u30 30) u92 92),Z1731,Z1731⟩,(R (R Z3263 u111 111) u123 123),Z4774⟩,⟨⟨Z933,Z5716,Z933,Z933⟩,(R u56 Z2057 56),Z3560,(R Z4981 u76 76)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5148 u78 78) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1307,(R (R Z7044 u30 30) u74 74),Z1307,Z1307⟩,(R u49 Z2530 49),(R Z4056 u76 76)⟩,⟨⟨Z318,(R (R Z5327 u23 23) u87 87),Z318,Z318⟩,⟨Z1556,(R (R Z7362 u16 16) u30 30),Z1556,Z1556⟩,(R (R u56 Z2862 56) u64 64),(R (R Z4416 u23 23) u87 87)⟩,⟨⟨(R u45 Z634 45),(R (R Z5532 u23 23) u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1858 u44 44),(R (R Z7788 u30 30) u116 116),(R Z1858 u44 44),(R Z1858 u44 44)⟩,Z3341,(R (R Z4825 u23 23) u87 87)⟩,⟨⟨Z994,(R (R Z5774 u106 106) u112 112),Z994,Z994⟩,Z2175,Z3620,(R Z5020 u76 76)⟩⟩,⟨⟨⟨Z146,(R Z5192 u78 78),Z146,Z146⟩,⟨(R (R Z1358 u74 74) u122 122),(R (R Z7177 u16 16) u74 74),(R (R Z1358 u74 74) u122 122),(R (R Z1358 u74 74) u122 122)⟩,(R u49 Z2682 49),(R Z4144 u78 78)⟩,⟨⟨(R Z377 u16 16),Z5374,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1585,(R Z7434 u92 92),Z1585,Z1585⟩,(R u45 Z3113 45),Z4549⟩,⟨⟨(R Z749 u16 16),(R (R (R (R Z5554 u23 23) u87 87) u100 100) u112 112),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1972,Z3432,(R (R (R Z4916 u76 76) u78 78) u112 112)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z6755 u30 30) u74 74),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u109 Z2315 109),Z3686,(R (R Z5067 u78 78) u106 106)⟩⟩,⟨⟨⟨Z194,(R (R (R Z5226 u23 23) u87 87) u100 100),Z194,Z194⟩,⟨Z1414,(R (R Z7251 u74 74) u92 92),Z1414,Z1414⟩,Z2769,Z4216⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5429 u22 22) u23 23) u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1625,(R (R Z7600 u30 30) u116 116),Z1625,Z1625⟩,(R (R Z3180 u30 30) u64 64),(R Z4704 u112 112)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5611 u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2020,Z3488,(R (R Z4954 u22 22) u76 76)⟩,⟨⟨Z1127,(R (R Z6820 u30 30) u88 88),Z1127,Z1127⟩,(R u45 Z2339 45),Z3764,(R (R Z5090 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5126 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1279,(R Z6889 u88 88),Z1279,Z1279⟩,(R u113 Z2512 113),Z3878⟩,⟨⟨(R Z271 u22 22),(R Z5271 u106 106),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1513,(R Z7328 u16 16),Z1513,Z1513⟩,(R (R Z2838 u87 87) u120 120),(R (R Z4384 u23 23) u87 87)⟩,⟨⟨(R u43 Z531 43),(R (R (R Z5516 u23 23) u87 87) u112 112),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1778 u100 100) u106 106),(R (R (R Z7736 u30 30) u92 92) u116 116),(R (R Z1778 u100 100) u106 106),(R (R Z1778 u100 100) u106 106)⟩,(R u128 (R u124 Z3303 124) 128),(R Z4801 u22 22)⟩,⟨⟨Z970,Z5731,Z970,Z970⟩,(R u56 Z2063 56),Z3583,(R (R Z4997 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5155 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1315,(R Z7065 u16 16),Z1315,Z1315⟩,(R u113 Z2558 113),(R Z4076 u76 76)⟩,⟨⟨Z331,(R (R (R Z5331 u23 23) u87 87) u100 100),Z331,Z331⟩,⟨(R Z1568 u78 78),(R (R Z7366 u16 16) u30 30),(R Z1568 u78 78),(R Z1568 u78 78)⟩,(R u113 Z2937 113),Z4440⟩,⟨⟨(R u109 Z663 109),(R (R (R Z5536 u23 23) u87 87) u106 106),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u45 Z1892 45),(R Z7803 u116 116),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3359,(R (R Z4904 u76 76) u78 78)⟩,⟨⟨Z998,Z5852,Z998,Z998⟩,(R u43 Z2221 43),Z3639,(R (R (R Z5042 u76 76) u106 106) u112 112)⟩⟩,⟨⟨⟨Z160,Z5207,Z160,Z160⟩,⟨Z1362,(R (R (R Z7183 u16 16) u74 74) u116 116),Z1362,Z1362⟩,(R u49 Z2700 49),(R (R Z4166 u78 78) u106 106)⟩,⟨⟨Z383,(R (R Z5403 u106 106) u112 112),Z383,Z383⟩,⟨(R Z1594 u23 23),(R (R Z7451 u92 92) u122 122),(R Z1594 u23 23),(R Z1594 u23 23)⟩,(R u45 Z3121 45),(R Z4568 u106 106)⟩,⟨⟨(R Z774 u111 111),(R (R (R Z5566 u23 23) u87 87) u106 106),(R Z774 u111 111),(R Z774 u111 111)⟩,Z1983,Z3451,(R (R (R Z4923 u23 23) u76 76) u87 87)⟩,⟨⟨(R (R (R Z1041 u88 88) u92 92) u116 116),(R Z6773 u16 16),(R (R (R Z1041 u88 88) u92 92) u116 116),(R (R (R Z1041 u88 88) u92 92) u116 116)⟩,(R u109 Z2326 109),Z3712,(R (R (R Z5074 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5234 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1421,(R (R Z7259 u30 30) u74 74),Z1421,Z1421⟩,Z2780,(R Z4231 u106 106)⟩,⟨⟨Z460,(R Z5452 u22 22),Z460,Z460⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7652 u30 30) u88 88),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u128 Z3188 128),(R (R (R Z4737 u23 23) u76 76) u87 87)⟩,⟨⟨(R Z904 u22 22),(R Z5645 u112 112),(R Z904 u22 22),(R Z904 u22 22)⟩,Z2038,Z3495,(R (R (R Z4966 u23 23) u76 76) u87 87)⟩,⟨⟨Z1139,(R (R Z6839 u30 30) u92 92),Z1139,Z1139⟩,(R u45 (R u43 Z2393 43) 45),Z3800,(R (R (R Z5103 u23 23) u78 78) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5109 u23 23) u78 78) u87 87) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1144 u88 88),(R Z6852 u30 30),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R (R (R Z2458 u16 16) u44 44) u64 64),Z3831⟩,⟨⟨(R u65 Z232 65),Z5247,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1466,(R Z7293 u16 16),Z1466,Z1466⟩,(R Z2786 u120 120),Z4252⟩,⟨⟨Z472,(R (R Z5479 u22 22) u100 100),Z472,Z472⟩,⟨(R u128 Z1667 128),(R (R Z7657 u30 30) u88 88),(R u128 Z1667 128),(R u128 Z1667 128)⟩,(R Z3232 u64 64),(R Z4757 u78 78)⟩,⟨⟨Z922,Z5670,Z922,Z922⟩,Z2049,Z3517,(R (R (R Z4971 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5137 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1293,(R Z6975 u88 88),Z1293,Z1293⟩,(R u113 Z2518 113),Z3885⟩,⟨⟨(R Z295 u78 78),(R Z5301 u106 106),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1518,(R (R (R Z7341 u16 16) u88 88) u122 122),Z1518,Z1518⟩,(R u56 Z2847 56),(R (R (R Z4399 u23 23) u87 87) u106 106)⟩,⟨⟨Z618,(R (R (R Z5523 u23 23) u87 87) u100 100),Z618,Z618⟩,⟨(R u43 Z1789 43),(R (R Z7777 u30 30) u116 116),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z3322,(R (R Z4813 u23 23) u87 87)⟩,⟨⟨(R Z985 u87 87),(R Z5742 u106 106),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u56 Z2069 56),Z3609,(R (R Z5007 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5171 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1323,(R Z7141 u30 30),Z1323,Z1323⟩,(R u49 Z2579 49),(R Z4116 u76 76)⟩,⟨⟨Z348,Z5352,Z348,Z348⟩,⟨Z1573,(R (R Z7393 u16 16) u122 122),Z1573,Z1573⟩,(R Z2968 u60 60),(R Z4480 u100 100)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5543 u23 23) u87 87),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u109 Z1925 109),Z3382,(R (R Z4909 u76 76) u78 78)⟩,⟨⟨Z1004,(R Z6719 u88 88),Z1004,Z1004⟩,(R u45 Z2299 45),Z3670,(R Z5056 u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z5216 u22 22) u106 106),Z179,Z179⟩,⟨Z1384,(R (R Z7192 u74 74) u92 92),Z1384,Z1384⟩,(R u113 Z2718 113),(R Z4188 u78 78)⟩,⟨⟨Z392,(R (R (R Z5420 u22 22) u23 23) u87 87),Z392,Z392⟩,⟨Z1608,(R (R Z7459 u30 30) u122 122),Z1608,Z1608⟩,(R u109 Z3143 109),(R Z4620 u100 100)⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z5575 u23 23) u87 87) u106 106),(R (R (R Z826 u76 76) u78 78) u112 112),(R (R (R Z826 u76 76) u78 78) u112 112)⟩,Z1992,Z3458,(R Z4935 u76 76)⟩,⟨⟨Z1076,(R Z6788 u116 116),Z1076,Z1076⟩,(R u45 Z2332 45),Z3756,(R Z5080 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5115 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u56 Z1219 56),(R Z6858 u116 116),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u49 Z2499 49),Z3861⟩,⟨⟨Z247,Z5258,Z247,Z247⟩,⟨(R Z1491 u30 30),(R (R Z7298 u16 16) u30 30),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u56 Z2795 56),(R (R Z4333 u22 22) u100 100)⟩,⟨⟨Z483,(R Z5508 u22 22),Z483,Z483⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7678 u88 88) u116 116),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u128 Z3239 128),(R Z4767 u78 78)⟩,⟨⟨Z930,(R Z5711 u106 106),Z930,Z930⟩,Z2053,Z3553,(R (R (R Z4977 u23 23) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5143 u78 78) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1302,(R (R Z7004 u30 30) u116 116),Z1302,Z1302⟩,(R u49 Z2526 49),(R Z3980 u78 78)⟩,⟨⟨Z307,Z5312,Z307,Z307⟩,⟨Z1550,(R (R (R Z7357 u16 16) u92 92) u116 116),Z1550,Z1550⟩,(R u56 Z2856 56),(R (R (R Z4404 u23 23) u87 87) u112 112)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5527 u23 23) u87 87) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1850,(R Z7783 u30 30),Z1850,Z1850⟩,Z3327,(R (R (R Z4820 u23 23) u87 87) u106 106)⟩,⟨⟨Z991,Z5767,Z991,Z991⟩,(R (R (R Z2100 u100 100) u112 112) u120 120),Z3616,(R (R Z5015 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5182 u78 78) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z7173 u16 16) u74 74),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,(R u56 Z2647 56),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨Z354,(R Z5367 u106 106),Z354,Z354⟩,⟨Z1579,(R (R Z7424 u88 88) u92 92),Z1579,Z1579⟩,(R u43 Z3018 43),Z4512⟩,⟨⟨(R Z746 u16 16),(R (R Z5549 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1962,Z3412,(R (R Z4913 u76 76) u78 78)⟩,⟨⟨Z1008,Z6742,Z1008,Z1008⟩,(R u45 Z2310 45),Z3680,(R Z5061 u78 78)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R (R Z5223 u23 23) u87 87),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R Z7238 u74 74) u92 92),(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,Z2734,Z4206⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5424 u22 22) u23 23) u87 87),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1617,(R (R Z7526 u92 92) u116 116),Z1617,Z1617⟩,(R u109 Z3151 109),(R (R Z4675 u106 106) u112 112)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5586 u23 23) u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1996,Z3464,(R (R Z4946 u76 76) u106 106)⟩,⟨⟨Z1093,(R Z6801 u116 116),Z1093,Z1093⟩,(R u45 Z2336 45),Z3761,(R Z5086 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5120 u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,Z6871,Z1254,Z1254⟩,(R u113 Z2508 113),Z3874⟩,⟨⟨Z262,(R Z5262 u106 106),Z262,Z262⟩,⟨Z1498,(R Z7304 u16 16),Z1498,Z1498⟩,(R (R Z2835 u87 87) u120 120),(R (R Z4377 u23 23) u87 87)⟩,⟨⟨(R u43 Z521 43),(R (R (R Z5512 u23 23) u87 87) u100 100),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1742,(R (R Z7695 u92 92) u122 122),Z1742,Z1742⟩,(R u128 (R u124 Z3291 124) 128),Z4782⟩,⟨⟨Z934,(R (R Z5720 u100 100) u112 112),Z934,Z934⟩,Z2058,Z3572,(R (R Z4985 u76 76) u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5150 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1309,(R Z7053 u16 16),Z1309,Z1309⟩,(R u49 Z2532 49),(R (R Z4064 u22 22) u76 76)⟩,⟨⟨(R Z321 u23 23),(R (R Z5328 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1558,(R (R Z7363 u16 16) u30 30),Z1558,Z1558⟩,(R (R u56 Z2864 56) u64 64),(R (R Z4420 u23 23) u87 87)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5533 u23 23) u87 87) u100 100),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1862 u44 44),(R Z7791 u30 30),(R Z1862 u44 44),(R Z1862 u44 44)⟩,Z3352,Z4849⟩,⟨⟨Z995,(R Z5777 u106 106),Z995,Z995⟩,(R Z2177 u44 44),Z3632,(R (R Z5031 u76 76) u112 112)⟩⟩,⟨⟨⟨Z150,(R (R Z5194 u23 23) u87 87),Z150,Z150⟩,⟨(R (R (R Z1359 u74 74) u92 92) u122 122),(R (R (R Z7178 u16 16) u74 74) u92 92),(R (R (R Z1359 u74 74) u92 92) u122 122),(R (R (R Z1359 u74 74) u92 92) u122 122)⟩,(R u49 Z2687 49),(R Z4152 u78 78)⟩,⟨⟨(R Z378 u16 16),(R Z5376 u106 106),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1588,(R Z7442 u122 122),Z1588,Z1588⟩,(R u45 Z3115 45),Z4551⟩,⟨⟨Z758,(R (R (R Z5557 u23 23) u87 87) u100 100),Z758,Z758⟩,Z1979,Z3433,(R (R Z4919 u76 76) u78 78)⟩,⟨⟨(R (R (R Z1037 u88 88) u92 92) u116 116),(R Z6758 u74 74),(R (R (R Z1037 u88 88) u92 92) u116 116),(R (R (R Z1037 u88 88) u92 92) u116 116)⟩,(R u109 Z2316 109),Z3707,(R (R Z5068 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z5229 u23 23) u87 87) u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1416,(R (R Z7254 u74 74) u92 92),Z1416,Z1416⟩,Z2770,(R Z4220 u100 100)⟩,⟨⟨Z429,(R (R (R Z5430 u22 22) u23 23) u87 87),Z429,Z429⟩,⟨Z1630,(R (R Z7634 u30 30) u88 88),Z1630,Z1630⟩,(R (R Z3181 u30 30) u64 64),(R Z4708 u112 112)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5638 u106 106) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2021,Z3489,(R (R Z4955 u22 22) u76 76)⟩,⟨⟨Z1128,(R Z6823 u88 88),Z1128,Z1128⟩,(R u109 Z2363 109),Z3765,(R (R Z5091 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5127 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1281,(R Z6892 u30 30),Z1281,Z1281⟩,(R u113 Z2513 113),Z3879⟩,⟨⟨(R Z273 u22 22),Z5276,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1514,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1514,Z1514⟩,(R u56 Z2841 56),(R (R (R Z4388 u23 23) u87 87) u100 100)⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R Z5519 u23 23) u87 87),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R (R Z1779 u100 100) u106 106),(R (R (R Z7739 u30 30) u92 92) u122 122),(R (R Z1779 u100 100) u106 106),(R (R Z1779 u100 100) u106 106)⟩,(R u128 (R (R Z3314 u112 112) u120 120) 128),(R Z4802 u22 22)⟩,⟨⟨Z971,Z5736,Z971,Z971⟩,Z2064,Z3589,(R Z5002 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5156 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1316,(R (R Z7109 u30 30) u88 88),Z1316,Z1316⟩,Z2575,(R Z4077 u76 76)⟩,⟨⟨Z335,(R (R (R Z5334 u23 23) u87 87) u106 106),Z335,Z335⟩,⟨(R Z1569 u78 78),(R (R Z7367 u16 16) u30 30),(R Z1569 u78 78),(R Z1569 u78 78)⟩,(R (R (R Z2942 u105 105) u122 122) u123 123),(R Z4448 u106 106)⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5537 u23 23) u87 87) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u45 Z1904 45),(R Z7833 u116 116),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z3372,(R (R Z4905 u76 76) u78 78)⟩,⟨⟨Z999,(R (R Z5855 u106 106) u112 112),Z999,Z999⟩,(R u43 Z2222 43),Z3641,(R (R Z5045 u76 76) u106 106)⟩⟩,⟨⟨⟨Z161,(R Z5209 u22 22),Z161,Z161⟩,⟨Z1364,(R (R Z7184 u16 16) u74 74),Z1364,Z1364⟩,(R u113 Z2708 113),(R (R Z4167 u78 78) u106 106)⟩,⟨⟨Z384,(R Z5407 u106 106),Z384,Z384⟩,⟨(R Z1598 u23 23),(R Z7455 u30 30),(R Z1598 u23 23),(R Z1598 u23 23)⟩,(R u109 Z3134 109),(R Z4572 u112 112)⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R (R (R Z5567 u23 23) u87 87) u112 112),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,Z1985,Z3452,(R Z4926 u76 76)⟩,⟨⟨Z1042,Z6779,Z1042,Z1042⟩,(R u109 Z2327 109),Z3713,(R Z5076 u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5235,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1425,(R (R Z7262 u30 30) u74 74),Z1425,Z1425⟩,(R Z2781 u120 120),(R Z4232 u106 106)⟩,⟨⟨Z463,(R Z5453 u22 22),Z463,Z463⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z7653 u30 30) u88 88),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u128 Z3199 128),(R Z4749 u76 76)⟩,⟨⟨(R Z906 u22 22),(R Z5646 u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,(R (R Z2043 u99 99) u111 111),Z3498,(R (R (R Z4967 u23 23) u76 76) u87 87)⟩,⟨⟨Z1140,(R Z6842 u92 92),Z1140,Z1140⟩,(R u45 (R u43 Z2394 43) 45),Z3823,(R (R (R Z5104 u23 23) u78 78) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17863 ok17863)

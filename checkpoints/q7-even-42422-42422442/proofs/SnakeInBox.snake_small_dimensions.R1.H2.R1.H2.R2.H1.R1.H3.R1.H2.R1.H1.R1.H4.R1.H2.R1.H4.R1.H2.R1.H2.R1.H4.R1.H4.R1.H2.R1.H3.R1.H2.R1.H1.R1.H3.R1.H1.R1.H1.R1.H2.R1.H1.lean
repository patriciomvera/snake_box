import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s29639 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539327) (lf 1062952876890751036) (lf 77978150488493595035746308)) (node (lf 1044931881915957384) (lf 136347495268380) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 113813078204559) (lf 1080980466318344238) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507192090831) (lf 936836692550746120) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 900812294652502150) (lf 107214597963820) (lf 8560226090190170095654) (lf 900812294652502150)) (node (lf 12886352040) (lf 86866519228446) (lf 12886352040) (lf 12886352040)) (node (lf 1827033) (lf 7822257256844736544822) (lf 1827033) (lf 1827033)) (node (lf 8523800631) (lf 846758103201841172) (lf 8523800631) (lf 8523800631))) (node (node (lf 10268893319) (lf 1080969474624847936) (lf 8707800054874742849596) (lf 10268893319)) (node (lf 9224227824150620029098) (lf 123156577386536) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 794719) (lf 8855392028460266979400) (lf 794719) (lf 794719)) (node (lf 3178761) (lf 107761535320120) (lf 3178761) (lf 3178761))) (node (node (lf 123156108132504) (lf 900803493190025240) (lf 123156108132504) (lf 123156108132504)) (node (lf 55530505183301) (lf 109959619084332) (lf 55530505183301) (lf 55530505183301)) (node (lf 16040911015) (lf 116008409301012) (lf 16040911015) (lf 16040911015)) (node (lf 3342663) (lf 882793497827508244) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 107212584878104) (lf 765702100364902436) (lf 1089541)) (node (lf 33538124898341) (lf 12885426204) (lf 33538124898341) (lf 33538124898341)) (node (lf 53331750395977) (lf 131953610063926) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129722695761) (lf 6494019600652427411464) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 9463480452) (lf 123156241842222) (lf 7010609518202224869418) (lf 9463480452)) (node (lf 34638441930791) (lf 109961766567966) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973385289) (lf 8855301948771138011194) (lf 5973385289) (lf 5973385289)) (node (lf 136905708437720) (lf 114359947853904) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88520954929289) (lf 123158389325900) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356211759) (lf 1008898681950797864) (lf 35738356211759) (lf 35738356211759)) (node (lf 876645) (lf 1117005965742243918) (lf 876645) (lf 876645)) (node (lf 3375389) (lf 936856484028481604) (lf 3375389) (lf 3375389))) (node (node (lf 1026913085091496068) (lf 136349643374616) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503843527) (lf 131949851967532) (lf 15503843527) (lf 15503843527)) (node (lf 136904835915945) (lf 950356289807319082) (lf 136904835915945) (lf 136904835915945)) (node (lf 3539279) (lf 855765297222058004) (lf 3539279) (lf 3539279)))) (node (node (node (lf 7231862348606289805445) (lf 116559171977244) (lf 1044925280483213348) (lf 7231862348606289805445)) (node (lf 34637904994319) (lf 105558217064476) (lf 34637904994319) (lf 34637904994319)) (node (lf 131956429430990) (lf 123158187999296) (lf 131956429430990) (lf 131956429430990)) (node (lf 132506789224625) (lf 936823494652919816) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 927828394254614662) (lf 15033172035) (lf 7231970450385677025328) (lf 927828394254614662)) (node (lf 66524279136297) (lf 7822320294045380313118) (lf 66524279136297) (lf 66524279136297)) (node (lf 14564270233) (lf 1080966173606936634) (lf 14564270233) (lf 14564270233)) (node (lf 16443613373) (lf 765703205513674790) (lf 16443613373) (lf 16443613373))) (node (node (lf 10671579275) (lf 1117024662070427760) (lf 10671579275) (lf 10671579275)) (node (lf 106115691405495) (lf 136347495284780) (lf 106115691405495) (lf 106115691405495)) (node (lf 1990851) (lf 14966587532) (lf 1990851) (lf 1990851)) (node (lf 3211559) (lf 855771899660582926) (lf 3211559) (lf 3211559))) (node (node (lf 22542605918217) (lf 8855392002071987912728) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 1008906378532012078) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315742763) (lf 1062965523287736382) (lf 7315742763) (lf 7315742763)) (node (lf 3408225) (lf 91270202982438) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 954870333990141982) (lf 7010528451209908797478) (lf 1122313)) (node (lf 1450033) (lf 1080987063388209180) (lf 1450033) (lf 1450033)) (node (lf 134704470204565) (lf 116562057658446) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675403390463279188) (lf 8781587002582412951560) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 1220629) (lf 864793393975787578) (lf 8781496953679609561138) (lf 1220629)) (node (lf 94902964506261946789871642) (lf 11274649640) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2056403) (lf 8265096213702441074752) (lf 2056403) (lf 2056403)) (node (lf 8523751489) (lf 1098971776962953258) (lf 8523751489) (lf 8523751489))) (node (node (lf 86441664369572064459407374) (lf 7822176175558769311768) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115691421857) (lf 927841584031383596) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443613413) (lf 127557509939304) (lf 16443613413) (lf 16443613413)) (node (lf 3359035) (lf 7010609502809062080526) (lf 3359035) (lf 3359035))) (node (node (lf 57727649128457) (lf 86869874556956) (lf 57727649128457) (lf 57727649128457)) (node (lf 1053955576127045770) (lf 105561572507694) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175177963) (lf 1071933686255829000) (lf 16175177963) (lf 16175177963)) (node (lf 3285391) (lf 855780696961564720) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 107215269134371) (lf 936856485370658884) (lf 1335429)) (node (lf 25841543503883) (lf 102258474074140) (lf 25841543503883) (lf 25841543503883)) (node (lf 8781650092566125297806) (lf 1117015860944044078) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1080995317913796814) (lf 6493992579054663139336) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10403029131) (lf 10939777068) (lf 8560081977201117233194) (lf 10403029131)) (node (lf 63225610002451) (lf 1116979577059901470) (lf 63225610002451) (lf 63225610002451)) (node (lf 1728711) (lf 900819986133090358) (lf 1728711) (lf 1728711)) (node (lf 16577880247) (lf 1044916486806503444) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671546503) (lf 109964249628744) (lf 8781713131959281877052) (lf 10671546503)) (node (lf 1548349) (lf 819747499614322728) (lf 1548349) (lf 1548349)) (node (lf 1843423) (lf 1008916276150272072) (lf 1843423) (lf 1843423)) (node (lf 3375377) (lf 134149814779960) (lf 3375377) (lf 3375377))) (node (node (lf 303139) (lf 1080947480969199640) (lf 303139) (lf 303139)) (node (lf 97926681115941660810297348) (lf 8456339500) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1908841) (lf 122606553661476) (lf 1908841) (lf 1908841)) (node (lf 3457353) (lf 1098966279941685268) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483200005) (lf 1116999920173121560) (lf 8707628904894762926116) (lf 2483200005)) (node (lf 59926672416805) (lf 14227767324) (lf 59926672416805) (lf 59926672416805)) (node (lf 7583965261) (lf 109963645616186) (lf 7583965261) (lf 7583965261)) (node (lf 7584161873) (lf 8781415865796572561416) (lf 7584161873) (lf 7584161873))) (node (node (lf 5301723143) (lf 13087260718) (lf 8781496949281563050026) (lf 5301723143)) (node (lf 105015642841255) (lf 123155906297886) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510288921) (lf 900822188511789114) (lf 6510288921) (lf 6510288921)) (node (lf 2056315) (lf 134151157153908) (lf 2056315) (lf 2056315))) (node (node (lf 7969714099905612644488) (lf 136352529055820) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823350956079) (lf 9150539916047970631720) (lf 69823350956079) (lf 69823350956079)) (node (lf 106994141370981130044981282) (lf 9150666047623862812768) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490077) (lf 1071971069919608912) (lf 3490077) (lf 3490077))) (node (node (lf 88859811084653856798556166) (lf 7822257240352062128152) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 12885426222) (lf 44535120453701) (lf 44535120453701)) (node (lf 136904835899593) (lf 950357389721616432) (lf 136904835899593) (lf 136904835899593)) (node (lf 3473749) (lf 765702107344224292) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4764803079) (lf 136352529055772) (lf 7231970443788607258660) (lf 4764803079)) (node (lf 25841409253391) (lf 1116998268757737500) (lf 25841409253391) (lf 25841409253391)) (node (lf 942163) (lf 13422395464) (lf 942163) (lf 942163)) (node (lf 1085498367919390896) (lf 7231970428395444469768) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5436219401) (lf 16644333688) (lf 8781496952580097933360) (lf 5436219401)) (node (lf 66524816023577) (lf 7822347315643144585246) (lf 66524816023577) (lf 66524816023577)) (node (lf 761883) (lf 7822320312737077985344) (lf 761883) (lf 761883)) (node (lf 137455329968316) (lf 855775198061248550) (lf 137455329968316) (lf 137455329968316))) (node (node (lf 837756402512576650) (lf 83565836730392) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144299327646) (lf 12885426220) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315726437) (lf 122606956150826) (lf 7315726437) (lf 7315726437)) (node (lf 3375405) (lf 7010501416418004992014) (lf 3375405) (lf 3375405))) (node (node (lf 57727649128487) (lf 9150593950447406153752) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906121) (lf 927843783054671918) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 639588122027474952) (lf 16040960235) (lf 16040960235)) (node (lf 3539297) (lf 1098969579281874982) (lf 3539297) (lf 3539297)))) (node (node (node (lf 4899151881) (lf 1116999920575774750) (lf 8560081975002093977638) (lf 4899151881)) (node (lf 3288719401) (lf 131949851967516) (lf 3288719401) (lf 3288719401)) (node (lf 9002984002601856041108) (lf 13825458254) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712114405) (lf 747675612864626702) (lf 16712114405) (lf 16712114405))) (node (node (lf 83572884127876) (lf 954865386523361338) (lf 1044938474622779448) (lf 83572884127876)) (node (lf 105016045559979) (lf 864783491727212584) (lf 105016045559979) (lf 105016045559979)) (node (lf 2056347) (lf 9150593972437638709312) (lf 2056347) (lf 2056347)) (node (lf 8120967233) (lf 855780695619387440) (lf 8120967233) (lf 8120967233))) (node (node (lf 105014032031887) (lf 819738698689380376) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115624304800) (lf 100064014286892) (lf 106115624304800) (lf 106115624304800)) (node (lf 16443547813) (lf 122606285078542) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 7231979438893234110478) (lf 3506491) (lf 3506491))) (node (node (lf 128104447402149) (lf 954855485616750620) (lf 128104447402149) (lf 128104447402149)) (node (lf 12249124497688531386436) (lf 1080973869248479278) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 69826572574799) (lf 6936615357632695353352) (lf 69826572574799) (lf 69826572574799)) (node (lf 3195253) (lf 1098975076840013872) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1335431) (lf 878294296514854936) (lf 1071986464424575084) (lf 1335431)) (node (lf 102266058326154) (lf 113254932529180) (lf 102266058326154) (lf 102266058326154)) (node (lf 44535523156041) (lf 136347898544174) (lf 44535523156041) (lf 44535523156041)) (node (lf 1974385) (lf 8707601867903835865096) (lf 1974385) (lf 1974385))) (node (node (lf 11476787339) (lf 107214597963822) (lf 801734195918815274) (lf 11476787339)) (node (lf 133603213631667) (lf 837756396002197534) (lf 133603213631667) (lf 133603213631667)) (node (lf 2023647) (lf 7822347328837284118582) (lf 2023647) (lf 2023647)) (node (lf 8121131113) (lf 91270203670566) (lf 8121131113) (lf 8121131113))) (node (node (lf 31337759301653) (lf 1080973874818842696) (lf 9003083069142965534782) (lf 31337759301653)) (node (lf 35738221912093) (lf 8265006128515753967656) (lf 35738221912093) (lf 35738221912093)) (node (lf 12986944728738600517712) (lf 1117005965339246668) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522833) (lf 1044938477039059004) (lf 3522833) (lf 3522833))) (node (node (lf 1351843) (lf 102264782405656) (lf 1351843) (lf 1351843)) (node (lf 954873085387358340) (lf 113258154016812) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108807456308923179341512744) (lf 129757338665068) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3440973) (lf 7010510426915794632724) (lf 3440973) (lf 3440973)))) (node (node (node (lf 11074084997) (lf 1335324) (lf 7674638258362913259556) (lf 11074084997)) (node (lf 11068532865974057410602) (lf 1032220) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 7584096337) (lf 123157785346106) (lf 7584096337) (lf 7584096337)) (node (lf 132507192107217) (lf 7674638242969750470664) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 43433863667727) (lf 12886237248) (lf 9003083058147849257002) (lf 43433863667727)) (node (lf 855784546461073558) (lf 6863008537417445982238) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272277) (lf 102263037722682) (lf 15101272277) (lf 15101272277)) (node (lf 2056427) (lf 801730903021076516) (lf 2056427) (lf 2056427))) (node (node (lf 972865490711117960) (lf 1008922877850550356) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 69823216705591) (lf 1008898683964227624) (lf 69823216705591) (lf 69823216705591)) (node (lf 1876163) (lf 76974941429768) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 1099008060846669932) (lf 3440927) (lf 3440927))) (node (node (lf 819747502366670982) (lf 8265042148516679974936) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 57729796874249) (lf 14227767342) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 1004407182319927344) (lf 132506789159081) (lf 132506789159081)) (node (lf 3473751) (lf 882795697656070180) (lf 3473751) (lf 3473751)))) (node (node (node (lf 10134560903) (lf 107212987285534) (lf 8781496945983028166692) (lf 10134560903)) (node (lf 61026049810447) (lf 1117002666804314140) (lf 61026049810447) (lf 61026049810447)) (node (lf 1990867) (lf 136352864600136) (lf 1990867) (lf 1990867)) (node (lf 16577896691) (lf 8781496930589865377800) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023082331226120) (lf 878307492667850806) (lf 9002866888664269963312) (lf 1225023082331226120)) (node (lf 1531963) (lf 9150539910550412492830) (lf 1531963) (lf 1531963)) (node (lf 614427) (lf 927847081589702720) (lf 614427) (lf 614427)) (node (lf 134156258083004) (lf 801734201555959850) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10478164998020038606868) (lf 954846689523630104) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4362592313) (lf 14227767340) (lf 4362592313) (lf 4362592313)) (node (lf 7852630117) (lf 14161117240) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 6936741461720796839950) (lf 3457327) (lf 3457327))) (node (node (lf 31339370061861) (lf 1116976278928293912) (lf 31339370061861) (lf 31339370061861)) (node (lf 8560262138234951729288) (lf 1116994970222805038) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846282987) (lf 792710509358350344) (lf 16846282987) (lf 16846282987)) (node (lf 3178857) (lf 855777398426681386) (lf 3178857) (lf 3178857)))) (node (node (node (lf 110511187370119) (lf 864783498371137576) (lf 1044926379994841126) (lf 110511187370119)) (node (lf 3288703017) (lf 6715371534432717832222) (lf 3288703017) (lf 3288703017)) (node (lf 729111) (lf 14228111444) (lf 729111) (lf 729111)) (node (lf 1117027414004498644) (lf 846754804666957838) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 116558434312324) (lf 102265521160250) (lf 1062953972912341048) (lf 116558434312324)) (node (lf 138001394393259) (lf 1116985074618056744) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321741) (lf 1116998269160849472) (lf 6510321741) (lf 6510321741)) (node (lf 1729448235124916288) (lf 1062946278478807088) (lf 1729448235124916288) (lf 1729448235124916288))) (node (node (lf 8191210140627843104910) (lf 927825091356885016) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1597507) (lf 1080966172666970156) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 122605076414478) (lf 7047274535) (lf 7047274535)) (node (lf 3506497) (lf 8781587005880947834894) (lf 3506497) (lf 3506497))) (node (node (lf 97318121808009) (lf 360476) (lf 97318121808009) (lf 97318121808009)) (node (lf 61028331806735) (lf 123151745384494) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438291535) (lf 7674512142180183867400) (lf 69826438291535) (lf 69826438291535)) (node (lf 3449251) (lf 103364830920760) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1597579) (lf 878301993096364056) (lf 7010510435711887654948) (lf 1597579)) (node (lf 1053944578863022218) (lf 136347495284764) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62127843434569) (lf 12214435894) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 7010510420318724866056) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9463480452) (lf 107215269134382) (lf 882798990016839722) (lf 9463480452)) (node (lf 1089973376418857106) (lf 86869874688030) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 2023575) (lf 9150593966940080570422) (lf 2023575) (lf 2023575)) (node (lf 136905775554793) (lf 10738565176) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10330573028832560988180) (lf 109964250038344) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1564735) (lf 900812289551695912) (lf 1564735) (lf 1564735)) (node (lf 1013431976714764448) (lf 8855392031758801862734) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3408153) (lf 1044939576550686782) (lf 3408153) (lf 3408153))) (node (node (lf 1351717) (lf 113259898847256) (lf 1351717) (lf 1351717)) (node (lf 5302198343) (lf 1080987063388209196) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803303) (lf 1004407181514620964) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359055) (lf 6936768486617095995412) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13221601413) (lf 107214866432028) (lf 801730897383931940) (lf 13221601413)) (node (lf 61026184060971) (lf 100064014286876) (lf 61026184060971) (lf 61026184060971)) (node (lf 132506252353737) (lf 109964048269376) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507191877809) (lf 6936777487219280986120) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927828394254614662) (lf 13826023502) (lf 855780690384846896) (lf 927828394254614662)) (node (lf 1107989974220062870) (lf 837756400565698590) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15101272265) (lf 9150539925943575281722) (lf 15101272265) (lf 15101272265)) (node (lf 16846332141) (lf 936838891842437156) (lf 16846332141) (lf 16846332141))) (node (node (lf 1946378251) (lf 1080987068958376032) (lf 1946378251) (lf 1946378251)) (node (lf 34638307647519) (lf 376876) (lf 34638307647519) (lf 34638307647519)) (node (lf 1892547) (lf 116008007335950) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 747685508603494414) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981061849222) (lf 1116976278525280280) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485861384) (lf 1032238) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8855486620552901755048) (lf 1099000916437008432) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3440987) (lf 1071946882005975076) (lf 3440987) (lf 3440987)))) (node (node (node (lf 11208351879) (lf 878301993499017246) (lf 8560226089090658467876) (lf 11208351879)) (node (lf 61027123585039) (lf 1008922871206674460) (lf 61027123585039) (lf 61027123585039)) (node (lf 64327135043605) (lf 15033172044) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315699) (lf 7674728314962298044424) (lf 16846315699) (lf 16846315699))) (node (node (lf 82814444134824463330082835) (lf 1008913531129298998) (lf 9003083061446384140336) (lf 82814444134824463330082835)) (node (lf 33539064487963) (lf 1008893186406088734) (lf 33539064487963) (lf 33539064487963)) (node (lf 1810643) (lf 105561572606016) (lf 1810643) (lf 1810643)) (node (lf 8523817073) (lf 936842190377320490) (lf 8523817073) (lf 8523817073))) (node (node (lf 10551960965571011592206) (lf 8264852997332330070040) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575921) (lf 1032236) (lf 4362575921) (lf 4362575921)) (node (lf 15906709733) (lf 116011228561470) (lf 15906709733) (lf 15906709733)) (node (lf 3424567) (lf 6936777490517815869454) (lf 3424567) (lf 3424567))) (node (node (lf 57728185999397) (lf 900806791724777500) (lf 57728185999397) (lf 57728185999397)) (node (lf 5302231115) (lf 954868679756480558) (lf 5302231115) (lf 5302231115)) (node (lf 15772246187) (lf 882782501905924104) (lf 15772246187) (lf 15772246187)) (node (lf 3309929) (lf 1071950180540858410) (lf 3309929) (lf 3309929)))) (node (node (node (lf 756688309476966532) (lf 1080971124227833896) (lf 8560136018197622521894) (lf 756688309476966532)) (node (lf 7583703081) (lf 756691607272882206) (lf 7583703081) (lf 7583703081)) (node (lf 581655) (lf 136355548954736) (lf 581655) (lf 581655)) (node (lf 8121147447) (lf 87970863480852) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691192343) (lf 107215269232704) (lf 8707718990081450033212) (lf 3691192343)) (node (lf 138001528610987) (lf 109962437656616) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241755165) (lf 1117002666804346952) (lf 6241755165) (lf 6241755165)) (node (lf 3293443) (lf 846774595876257842) (lf 3293443) (lf 3293443))) (node (node (lf 123705863954585) (lf 1116976278525018136) (lf 123705863954585) (lf 123705863954585)) (node (lf 1630403) (lf 927851479636181036) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1071979316391034894) (lf 16040927463) (lf 16040927463)) (node (lf 3260741) (lf 801728704534691860) (lf 3260741) (lf 3260741))) (node (node (lf 792726454291169416) (lf 113254932512796) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929432590) (lf 954876376337989678) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 110621361578709332567834670) (lf 792721504474628104) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (node (lf 3359103) (lf 134151156957240) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 1106053) (lf 3178881) (lf 1071960076145508412) (lf 1106053)) (node (lf 1044931881915941000) (lf 8456077340) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405532717199) (lf 1117009263874179118) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507192058063) (lf 1062937482117349384) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 900812294652502148) (lf 13086851116) (lf 792726996664057898) (lf 900812294652502148)) (node (lf 16107577512) (lf 927828389891768350) (lf 16107577512) (lf 16107577512)) (node (lf 1777863) (lf 9150422830154240180278) (lf 1777863) (lf 1777863)) (node (lf 16712130803) (lf 855765302456598548) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282175639) (lf 1080971125838446656) (lf 8781587031169715273788) (lf 12282175639)) (node (lf 9224227824150620029082) (lf 131952670539816) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 9150539933640156676168) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 127552744915000) (lf 3211529) (lf 3211529))) (node (node (lf 1008911880453079192) (lf 83567984361496) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 42336097181701) (lf 116553870311468) (lf 42336097181701) (lf 42336097181701)) (node (lf 16577781927) (lf 950363984912433172) (lf 16577781927) (lf 16577781927)) (node (lf 3375433) (lf 1044923084413141012) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1409359877) (lf 954870333587488792) (lf 6936741473815424745508) (lf 1409359877)) (node (lf 59926403964965) (lf 13422362652) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843418185) (lf 136351656640566) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129722695729) (lf 6936741458422261956616) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1155204) (lf 123158389325870) (lf 7231970447087142141994) (lf 1155204)) (node (lf 93696104730989123407855638) (lf 10603823134) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973385241) (lf 900822185156345914) (lf 5973385241) (lf 5973385241)) (node (lf 1121531563521933528) (lf 127554087387240) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88520954912905) (lf 131954482479180) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356211743) (lf 1116985074618302504) (lf 35738356211743) (lf 35738356211743)) (node (lf 876647) (lf 1008922873220038740) (lf 876647) (lf 876647)) (node (lf 3391773) (lf 1062957273595084868) (lf 3391773) (lf 3391773))) (node (node (lf 125355399856260) (lf 10201579544) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893165191) (lf 136347898544172) (lf 13893165191) (lf 13893165191)) (node (lf 136905372803301) (lf 122606955462698) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375445) (lf 8707718968091217477652) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1006706695) (lf 116561319460892) (lf 1062939679261130788) (lf 1006706695)) (node (lf 61027123601455) (lf 954868679756480540) (lf 61027123601455) (lf 61027123601455)) (node (lf 1080987069898670280) (lf 131954281152576) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1085498367919587536) (lf 1044909887320424456) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288457225) (lf 15033983072) (lf 7674692308155511570480) (lf 3288457225)) (node (lf 66524279136281) (lf 900806795349000222) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 1116994970625966138) (lf 16711884953) (lf 16711884953)) (node (lf 16443482301) (lf 792724803277946918) (lf 16443482301) (lf 16443482301))) (node (node (lf 12550660251) (lf 131952335110256) (lf 12550660251) (lf 12550660251)) (node (lf 106115691405471) (lf 8456093740) (lf 106115691405471) (lf 106115691405471)) (node (lf 1597603) (lf 116009483730980) (lf 1597603) (lf 1597603)) (node (lf 3326247) (lf 936836692953399310) (lf 3326247) (lf 3326247))) (node (node (lf 57727112241189) (lf 9150539907251877609496) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 1116992771199516718) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449960523) (lf 1062972120357503038) (lf 7449960523) (lf 7449960523)) (node (lf 3440993) (lf 846768000148668454) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1677795335) (lf 1008895937332641822) (lf 6936768496512700645414) (lf 1677795335)) (node (lf 3288719405) (lf 1117015860944044060) (lf 3288719405) (lf 3288719405)) (node (lf 9003002018649834406084) (lf 123159127523406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1675405039932047444) (lf 9002947931467330224136) (lf 1675405039932047444) (lf 1675405039932047444))) (node (node (lf 46730922074131) (lf 878307492936286266) (lf 8707718984583891894322) (lf 46730922074131)) (node (lf 94905178124558541550665770) (lf 11274666024) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1728667) (lf 8855392024062220468288) (lf 1728667) (lf 1728667)) (node (lf 8523620417) (lf 801737500090843184) (lf 8523620417) (lf 8523620417))) (node (node (lf 88521357615247) (lf 9150341748868272947224) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115691323553) (lf 954863182198259756) (lf 106115691323553) (lf 106115691323553)) (node (lf 15906676933) (lf 129751768203347) (lf 15906676933) (lf 15906676933)) (node (lf 3391803) (lf 7674692289463813898254) (lf 3391803) (lf 3391803))) (node (node (lf 57728185999369) (lf 92362064068636) (lf 57728185999369) (lf 57728185999369)) (node (lf 59928551710789) (lf 109956263641134) (lf 59928551710789) (lf 59928551710789)) (node (lf 16175177957) (lf 720654014831771656) (lf 16175177957) (lf 16175177957)) (node (lf 3342703) (lf 1044931881311469616) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 136352529055779) (lf 1062963872007028816) (lf 1597573)) (node (lf 58827831894059) (lf 105557411610652) (lf 58827831894059) (lf 58827831894059)) (node (lf 8781650092566125265038) (lf 123153758814254) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 131957436268750) (lf 738665109437841416) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 11476770955) (lf 13087260716) (lf 8707655929791062081578) (lf 11476770955)) (node (lf 11289920813158002606098) (lf 86869874671646) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 2023635) (lf 7600959378354602573878) (lf 2023635) (lf 2023635)) (node (lf 16577781943) (lf 1062930885316018196) (lf 16577781943) (lf 16577781943))) (node (node (lf 12282224791) (lf 927851487487967304) (lf 9003056047545201262654) (lf 12282224791)) (node (lf 35738222026797) (lf 837761898123837480) (lf 35738222026797) (lf 35738222026797)) (node (lf 1827023) (lf 1117002667207360584) (lf 1827023) (lf 1827023)) (node (lf 3408145) (lf 855787292689154108) (lf 3408145) (lf 3408145))) (node (node (lf 319523) (lf 1116976278525034520) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 954876376337989676) (lf 125908377215173) (lf 125908377215173)) (node (lf 66528037642313) (lf 122607358967856) (lf 66528037642313) (lf 66528037642313)) (node (lf 3539273) (lf 6493992585651732906004) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4630683653) (lf 107212585287704) (lf 792723698129174564) (lf 4630683653)) (node (lf 59927477755949) (lf 15033171996) (lf 59927477755949) (lf 59927477755949)) (node (lf 62128917192777) (lf 12482871354) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584161841) (lf 792708304966385672) (lf 7584161841) (lf 7584161841))) (node (node (lf 3154370575) (lf 12215148598) (lf 7674701312056231444522) (lf 3154370575)) (node (lf 105015642841239) (lf 131951999451166) (lf 105015642841239) (lf 105015642841239)) (node (lf 8120901705) (lf 927843783054819386) (lf 8120901705) (lf 8120901705)) (node (lf 8523833451) (lf 747687707492532260) (lf 8523833451) (lf 8523833451))) (node (node (lf 972865490711134356) (lf 10939777100) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 69823350956063) (lf 954855488435683368) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892581) (lf 1080987064327864416) (lf 1892581) (lf 1892581)) (node (lf 3522845) (lf 1062977064804384872) (lf 3522845) (lf 3522845))) (node (node (lf 88859811120682653817520134) (lf 837753102030815256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 13422362670) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835899561) (lf 116010288349232) (lf 136904835899561) (lf 136904835899561)) (node (lf 3539285) (lf 792723705108496420) (lf 3539285) (lf 3539285)))) (node (node (node (lf 2617368583) (lf 13087260700) (lf 7674692301558441803812) (lf 2617368583)) (node (lf 61026049810471) (lf 105561572507676) (lf 61026049810471) (lf 61026049810471)) (node (lf 679955) (lf 116561655005256) (lf 679955) (lf 679955)) (node (lf 1085498367650955440) (lf 7674692286165279014920) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 149536802717704) (lf 16644595832) (lf 7231979457584931782704) (lf 149536802717704)) (node (lf 66524279021593) (lf 9150512888952648220702) (lf 66524279021593) (lf 66524279021593)) (node (lf 778267) (lf 8265042170506912530496) (lf 778267) (lf 778267)) (node (lf 137455329837244) (lf 936839991354064934) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 33537051025429) (lf 83565970948120) (lf 33537051025429) (lf 33537051025429)) (node (lf 105565935550622) (lf 13422362668) (lf 105565935550622) (lf 105565935550622)) (node (lf 7852597349) (lf 116010289037360) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 7674584203072756809742) (lf 3457325) (lf 3457325))) (node (node (lf 31338833174537) (lf 1008889887871205400) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769540) (lf 954865381221548078) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16846266603) (lf 87970326577160) (lf 16846266603) (lf 16846266603)) (node (lf 3162467) (lf 792727003643379754) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4899282953) (lf 89620801896478) (lf 6936777503711955402790) (lf 4899282953)) (node (lf 4362477615) (lf 136347898544156) (lf 4362477615) (lf 4362477615)) (node (lf 9003002017000365523092) (lf 123159530176596) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114389) (lf 765690011374141454) (lf 16712114389) (lf 16712114389))) (node (node (lf 954846693886673028) (lf 954870335869190202) (lf 1062952873400696888) (lf 954846693886673028)) (node (lf 103916399648939) (lf 92364077383720) (lf 103916399648939) (lf 103916399648939)) (node (lf 9224371956932425629850) (lf 1008911878103760960) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 7584096321) (lf 882802293383659568) (lf 7584096321) (lf 7584096321))) (node (node (lf 105014031999119) (lf 837753097467297816) (lf 105014031999119) (lf 105014031999119)) (node (lf 869299194305052832) (lf 900822184887795756) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15369543845) (lf 1004392886386851854) (lf 15369543845) (lf 15369543845)) (node (lf 3178813) (lf 8781505941087655018510) (lf 3178813) (lf 3178813))) (node (node (lf 97318121824393) (lf 1008898681950502940) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249124504285802504266) (lf 1117002666804314158) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 69826572574767) (lf 7674485120582419595272) (lf 69826572574767) (lf 69826572574767)) (node (lf 3277173) (lf 97867272749106) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597575) (lf 89620398571544) (lf 6494001601647080685604) (lf 1597575)) (node (lf 128655344099490) (lf 116553870065692) (lf 128655344099490) (lf 128655344099490)) (node (lf 53331750412365) (lf 102266795671606) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584211053) (lf 6272640657369000624136) (lf 7584211053) (lf 7584211053))) (node (node (lf 13624270987) (lf 102265520603182) (lf 7010564482205951082538) (lf 13624270987)) (node (lf 837769598262853778) (lf 954849988058660894) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1826967) (lf 9150539923744552026166) (lf 1826967) (lf 1826967)) (node (lf 8121131065) (lf 93469226926122) (lf 8121131065) (lf 8121131065))) (node (node (lf 31337759285257) (lf 1117002666804314147) (lf 31337759285257) (lf 31337759285257)) (node (lf 1423172670715281452) (lf 8855301938875533361192) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 123709890961617) (lf 1080987063388209228) (lf 123709890961617) (lf 123709890961617)) (node (lf 3358995) (lf 1062952875548573756) (lf 3358995) (lf 3358995))) (node (node (lf 1368227) (lf 105563317338136) (lf 1368227) (lf 1368227)) (node (lf 1026930679425286276) (lf 1008922871206674476) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751456828358694338600) (lf 116009483042852) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3457357) (lf 765693304271880212) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 1597468) (lf 8560081973902582349860) (lf 13221568645)) (node (lf 26941189349415) (lf 837769590141796380) (lf 26941189349415) (lf 26941189349415)) (node (lf 123709085573321) (lf 131953878499386) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192107185) (lf 8560081958509419560968) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113810124955787) (lf 13087801408) (lf 801737494453698608) (lf 113810124955787)) (node (lf 1107989974220161190) (lf 7822239229252087496734) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368585) (lf 7822347331036307374138) (lf 14564368585) (lf 14564368585)) (node (lf 2056379) (lf 90169349177380) (lf 2056379) (lf 2056379))) (node (node (lf 1269787) (lf 1080980471888609364) (lf 1269787) (lf 1269787)) (node (lf 34638576082975) (lf 9150666016837537234984) (lf 34638576082975) (lf 34638576082975)) (node (lf 1876131) (lf 1004380791356112904) (lf 1876131) (lf 1876131)) (node (lf 3473695) (lf 720657313769357326) (lf 3473695) (lf 3473695))) (node (node (lf 1035927981128999074) (lf 9150485864056349065240) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 99135754527527676485877828) (lf 15033172014) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 136904835670185) (lf 1071972721602969648) (lf 136904835670185) (lf 136904835670185)) (node (lf 3539287) (lf 936838893184614436) (lf 3539287) (lf 3539287)))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 8560145024297365651492) (lf 11208302727)) (node (lf 34637770711055) (lf 136347495530524) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728659) (lf 13422805064) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 7674701293364533772296) (lf 16443662515) (lf 16443662515))) (node (node (lf 149538950479880) (lf 900827140072210486) (lf 8781532981377116962864) (lf 149538950479880)) (node (lf 34638710399019) (lf 954849990877544478) (lf 34638710399019) (lf 34638710399019)) (node (lf 1007643) (lf 1008911876090331200) (lf 1007643) (lf 1007643)) (node (lf 8523833455) (lf 93467884060714) (lf 8523833455) (lf 8523833455))) (node (node (lf 1279072875734867994) (lf 711652306961285144) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 4362592305) (lf 15033172012) (lf 4362592305) (lf 4362592305)) (node (lf 7315693637) (lf 14966423608) (lf 7315693637) (lf 7315693637)) (node (lf 3211569) (lf 7010528438015769264142) (lf 3211569) (lf 3211569))) (node (node (lf 26940786647049) (lf 756691601501437980) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 102263037575214) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943819) (lf 76974941208584) (lf 16040943819) (lf 16040943819)) (node (lf 3211625) (lf 882798996190953514) (lf 3211625) (lf 3211625)))) (node (node (node (lf 92919001325701) (lf 878307491728326696) (lf 1062940778772758566) (lf 92919001325701)) (node (lf 4362477613) (lf 6862945487022662680606) (lf 4362477613) (lf 4362477613)) (node (lf 680007) (lf 131956428636256) (lf 680007) (lf 680007)) (node (lf 2023543) (lf 936826797214531598) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 107214866989114) (lf 1071986461069115448) (lf 1237015)) (node (lf 105015911276715) (lf 92367432826920) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 927851479636213832) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 1071953477733564464) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843072142) (lf 954846689523761176) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 565315) (lf 1116994970222805036) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 1004407180038225934) (lf 7449927751) (lf 7449927751)) (node (lf 3547567) (lf 738678309751390228) (lf 3547567) (lf 3547567))) (node (node (lf 128104984289445) (lf 100059182366748) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465414) (lf 131948912148526) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 69826438291503) (lf 738678308946083848) (lf 69826438291503) (lf 69826438291503)) (node (lf 3187075) (lf 104464342564920) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335443) (lf 878304192119652376) (lf 7674593222366639472676) (lf 1335443)) (node (lf 26941055131685) (lf 8456093724) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465225) (lf 113261912113206) (lf 5436465225) (lf 5436465225)) (node (lf 7584211025) (lf 7674593206973476683784) (lf 7584211025) (lf 7584211025))) (node (node (lf 9463480452) (lf 109964249595950) (lf 1062942977796014122) (lf 9463480452)) (node (lf 8929061901273685835922) (lf 100066161770526) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9076798002143725928598) (lf 1008906380545622070) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 136905641238745) (lf 103364831576124) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 84628054252196339615170568) (lf 113262784528460) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 35738356244527) (lf 7822320299542938452008) (lf 35738356244527) (lf 35738356244527)) (node (lf 1013431976714698912) (lf 9150539936938691559502) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3424537) (lf 1062953975060201534) (lf 3424537) (lf 3424537))) (node (node (lf 10773348921001831055364) (lf 116558433779736) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 98531217785703672605851654) (lf 1117015860944044076) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 950356289538883622) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408207) (lf 7010555462912068419604) (lf 3408207) (lf 3408207)))) (node (node (node (lf 11074183301) (lf 107215269134364) (lf 7010564478907416199204) (lf 11074183301)) (node (lf 34637904994343) (lf 1116994970222805020) (lf 34637904994343) (lf 34637904994343)) (node (lf 1080987069898670280) (lf 12885524544) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057856721) (lf 7010564463514253410312) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 113259295359110) (lf 14228676692) (lf 1062946276330897456) (lf 113259295359110)) (node (lf 35737953558569) (lf 864777994974527518) (lf 35737953558569) (lf 35737953558569)) (node (lf 16711950553) (lf 954865384040333370) (lf 16711950553) (lf 16711950553)) (node (lf 16846332093) (lf 1044925282899525668) (lf 16846332093) (lf 16846332093))) (node (node (lf 3959660571) (lf 1117015865977405536) (lf 3959660571) (lf 3959660571)) (node (lf 69823216672815) (lf 100059182383148) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990891) (lf 122605077102606) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 765699907113009166) (lf 3260709) (lf 3260709))) (node (node (lf 1384489) (lf 83571340050456) (lf 1384489) (lf 1384489)) (node (lf 128107132035271) (lf 837769590141796398) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150634525732254580904) (lf 104459175182392) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3539291) (lf 1098968479770247204) (lf 3539291) (lf 3539291)))) (node (node (node (lf 13355835527) (lf 878307491057238046) (lf 6494019617145101828134) (lf 13355835527)) (node (lf 91276186993368266130636814) (lf 1080980466318344220) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 102762974726248130400632900) (lf 16107044940) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056519836713138) (lf 8560172030501967134728) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 1080963977066709046) (lf 1062947375842525234) (lf 10403094675)) (node (lf 67624059232307) (lf 9150666011339979096094) (lf 67624059232307) (lf 67624059232307)) (node (lf 1810635) (lf 7822347334334842257472) (lf 1810635) (lf 1810635)) (node (lf 8523817057) (lf 1044928581434409002) (lf 8523817057) (lf 8523817057))) (node (node (lf 10551960982613777399830) (lf 711652312464211992) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362543153) (lf 837769590141796396) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 122608298328126) (lf 16443580645) (lf 16443580645)) (node (lf 3211577) (lf 846754799298215950) (lf 3211577) (lf 3211577))) (node (node (lf 57727112224777) (lf 954849988058529820) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302214667) (lf 1008911876090232878) (lf 5302214667) (lf 5302214667)) (node (lf 1941613) (lf 936825697434468360) (lf 1941613) (lf 1941613)) (node (lf 3342697) (lf 1098971778305130538) (lf 3342697) (lf 3342697)))) (node (node (node (lf 900803497552822404) (lf 1335340) (lf 8707709970787567370278) (lf 900803497552822404)) (node (lf 7583834161) (lf 10603560990) (lf 7583834161) (lf 7583834161)) (node (lf 974871) (lf 16107159664) (lf 974871) (lf 974871)) (node (lf 8523800691) (lf 765693309909024788) (lf 8523800691) (lf 8523800691))) (node (node (lf 3691241495) (lf 954868685058244672) (lf 8781505966376422457404) (lf 3691241495)) (node (lf 102816351084699) (lf 11274911784) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 109959619117128) (lf 15101305045) (lf 15101305045)) (node (lf 3326211) (lf 855781795131015218) (lf 3326211) (lf 3326211))) (node (node (lf 123708011454623) (lf 83571339788312) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663171) (lf 954873077803057196) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 116009215361044) (lf 16577798375) (lf 16577798375)) (node (lf 3293509) (lf 87970862792724) (lf 3293509) (lf 3293509))) (node (node (lf 1044931881915957412) (lf 116553870049308) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100949364644899552838074382) (lf 1080977167783411758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 110620845065368920025317422) (lf 87970057486344) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3383707) (lf 882808891795603516) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 1138821) (lf 3244417) (lf 1062953976402378814) (lf 1138821)) (node (lf 1400875) (lf 376860) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 116556688949294) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080995317913796814) (lf 1098966279136378888) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 2885804043) (lf 116559171977260) (lf 6936768498711723900970) (lf 2885804043)) (node (lf 16107700401) (lf 954849988058644510) (lf 16107700401) (lf 16107700401)) (node (lf 2023641) (lf 837769594705231926) (lf 2023641) (lf 2023641)) (node (lf 16712130791) (lf 882786900220870676) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671546515) (lf 1116999922857476160) (lf 8707908141265799938108) (lf 10671546515)) (node (lf 9224227824150619963546) (lf 136350717116456) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1040479) (lf 954873080621727816) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 129751768203320) (lf 3293449) (lf 3293449))) (node (node (lf 123158188531870) (lf 927825091356901400) (lf 123158188531870) (lf 123158188531870)) (node (lf 46734412128261) (lf 131948912148524) (lf 46734412128261) (lf 46734412128261)) (node (lf 15503777959) (lf 90170691575844) (lf 15503777959) (lf 15503777959)) (node (lf 3408201) (lf 1062937482922655764) (lf 3408201) (lf 3408201)))) (node (node (node (lf 2483101701) (lf 1008913529116033048) (lf 7010528450110397169700) (lf 2483101701)) (node (lf 59927477723179) (lf 622620) (lf 59927477723179) (lf 59927477723179)) (node (lf 5436448841) (lf 12214845494) (lf 5436448841) (lf 5436448841)) (node (lf 7584194641) (lf 7010528434717234380808) (lf 7584194641) (lf 7584194641))) (node (node (lf 1171471) (lf 131954482479150) (lf 8560136020396645777450) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 113260301500446) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 6510288969) (lf 7822320309438543102010) (lf 6510288969) (lf 6510288969)) (node (lf 136905708339416) (lf 129753110642796) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 119307817394313) (lf 136347495530531) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823350956087) (lf 92367433072680) (lf 69823350956087) (lf 69823350956087)) (node (lf 942183) (lf 1080980467258097748) (lf 942183) (lf 942183)) (node (lf 3440925) (lf 1044949472155336784) (lf 3440925) (lf 3440925))) (node (node (lf 30239724216359) (lf 6863008534118911098904) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 12214255662) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 1004417077522071594) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391829) (lf 7674728321559367811092) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1543577607) (lf 123158389325852) (lf 1071946878650089508) (lf 1543577607)) (node (lf 61026184060943) (lf 1008911876090232860) (lf 61026184060943) (lf 61026184060943)) (node (lf 131956429430984) (lf 136352327729216) (lf 131956429430984) (lf 131956429430984)) (node (lf 1085498367919587504) (lf 1062924286098341896) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5435940873) (lf 16107044899) (lf 8560136023695180660784) (lf 5435940873)) (node (lf 35737953443865) (lf 1116979577060163614) (lf 35737953443865) (lf 35737953443865)) (node (lf 761931) (lf 900825483691229248) (lf 761931) (lf 761931)) (node (lf 15906611389) (lf 91268860805158) (lf 15906611389) (lf 15906611389))) (node (node (lf 12550627475) (lf 131954482593904) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372703) (lf 12214255660) (lf 106115691372703) (lf 106115691372703)) (node (lf 8929278100447367282850) (lf 122606553497636) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 1071944681774759950) (lf 3162411) (lf 3162411))) (node (node (lf 31339370061863) (lf 954846692342661144) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595131529) (lf 900822184887795758) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960491) (lf 1071979319612260414) (lf 7449960491) (lf 7449960491)) (node (lf 3473761) (lf 855775199403425830) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1677795333) (lf 1008913529518686238) (lf 7010555472807673069606) (lf 1677795333)) (node (lf 62125695688749) (lf 123153758814236) (lf 62125695688749) (lf 62125695688749)) (node (lf 8117540287063797563540) (lf 131955220676686) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712114419) (lf 87970460827662) (lf 16712114419) (lf 16712114419))) (node (node (lf 46731190542357) (lf 900827140340645946) (lf 855787287454646328) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 819747494782418984) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056395) (lf 9150539929242110165056) (lf 2056395) (lf 2056395)) (node (lf 8121098337) (lf 96766418944048) (lf 8121098337) (lf 8121098337))) (node (node (lf 105014166282383) (lf 83565971079192) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557105825) (lf 1008906378532012076) (lf 106115557105825) (lf 106115557105825)) (node (lf 15906676901) (lf 129757338501228) (lf 15906676901) (lf 15906676901)) (node (lf 3440955) (lf 8560136005003482988558) (lf 3440955) (lf 3440955))) (node (node (lf 97318121824421) (lf 11274616860) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162629) (lf 927851479636181038) (lf 59928820162629) (lf 59928820162629)) (node (lf 131957302051044) (lf 6051171642093026263048) (lf 131957302051044) (lf 131957302051044)) (node (lf 3482023) (lf 1062946279820984368) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 107212584484888) (lf 1071971071261786192) (lf 1138823)) (node (lf 90068884532267570048622626) (lf 109955994992668) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092016033906830) (lf 1117024657037197358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 131957436235982) (lf 6936714436824497684488) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 13624254603) (lf 1335342) (lf 8781442906086034505770) (lf 13624254603)) (node (lf 11289920815357025861650) (lf 10603577374) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728663) (lf 900819989488533558) (lf 1728663) (lf 1728663)) (node (lf 1117028513516142774) (lf 1071938084570775572) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 12282159239) (lf 954873085252239432) (lf 8781713133058793504830) (lf 12282159239)) (node (lf 35738222026781) (lf 7379562412976084877352) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826975) (lf 1008919572671742028) (lf 1826975) (lf 1826975)) (node (lf 3440913) (lf 882808890453426236) (lf 3440913) (lf 3440913))) (node (node (lf 352291) (lf 83571339804696) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 1080977167783411756) (lf 117111478853765) (lf 117111478853765)) (node (lf 66527500509225) (lf 10738098232) (lf 66527500509225) (lf 66527500509225)) (node (lf 3375437) (lf 738671706507608084) (lf 3375437) (lf 3375437)))) (node (node (node (lf 9463472261) (lf 107212987154460) (lf 6936768495413189017636) (lf 9463472261)) (node (lf 59927477723173) (lf 16107044892) (lf 59927477723173) (lf 59927477723173)) (node (lf 6510223433) (lf 113262180548666) (lf 6510223433) (lf 6510223433)) (node (lf 7583965233) (lf 6936768480020026228744) (lf 7583965233) (lf 7583965233))) (node (node (lf 5301854223) (lf 12483584058) (lf 8707718980185845383210) (lf 5301854223)) (node (lf 135802505322675) (lf 136350046027806) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973286937) (lf 1008908577555447866) (lf 5973286937) (lf 5973286937)) (node (lf 8523833403) (lf 765702106002047012) (lf 8523833403) (lf 8523833403))) (node (node (lf 972861642219094152) (lf 13087260748) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638576148527) (lf 8855446054063609479208) (lf 34638576148527) (lf 34638576148527)) (node (lf 1925349) (lf 1117015861346893920) (lf 1925349) (lf 1925349)) (node (lf 3359007) (lf 1099005861823414376) (lf 3359007) (lf 3359007))) (node (node (lf 127005875314855) (lf 8855301930079440338968) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 622638) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 122607358115888) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359063) (lf 90170691354660) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4765048839) (lf 89620801224734) (lf 8560136017098110894116) (lf 4765048839)) (node (lf 34637770743823) (lf 927851479636181020) (lf 34637770743823) (lf 34637770743823)) (node (lf 1745107) (lf 123158724870216) (lf 1745107) (lf 1745107)) (node (lf 1085497268139327664) (lf 8560136001704948105224) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 149538950201352) (lf 1335422) (lf 8560145030894435418160) (lf 149538950201352)) (node (lf 11511308769138242404392) (lf 927828393113272350) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 680011) (lf 8855337980866691924032) (lf 680011) (lf 680011)) (node (lf 137454792966332) (lf 1071947980175425574) (lf 137454792966332) (lf 137454792966332))) (node (node (lf 1279055281468424212) (lf 10200776728) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 105015844192414) (lf 622636) (lf 105015844192414) (lf 105015844192414)) (node (lf 7047258181) (lf 122607358804016) (lf 7047258181) (lf 7047258181)) (node (lf 3506477) (lf 6936723447322287325198) (lf 3506477) (lf 3506477))) (node (node (lf 57728185999399) (lf 9150666008041444212760) (lf 57728185999399) (lf 57728185999399)) (node (lf 7969930299079227113608) (lf 1008908577555300398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726091) (lf 738667313829806088) (lf 15906726091) (lf 15906726091)) (node (lf 3309923) (lf 93469226237994) (lf 3309923) (lf 3309923)))) (node (node (node (lf 40134926082057) (lf 107212987940894) (lf 846767993437749286) (lf 40134926082057)) (node (lf 7583703087) (lf 756691601904173086) (lf 7583703087) (lf 7583703087)) (node (lf 729171) (lf 131955623329876) (lf 729171) (lf 729171)) (node (lf 136905641205973) (lf 792711609138413582) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 116558434312338) (lf 1008913531397734458) (lf 1071960072789655608) (lf 116558434312338)) (node (lf 103916399648923) (lf 954855485616799784) (lf 103916399648923) (lf 103916399648923)) (node (lf 1810525) (lf 9150666030031676768320) (lf 1810525) (lf 1810525)) (node (lf 1729451534196801600) (lf 936845488912203824) (lf 1729451534196801600) (lf 1729451534196801600))) (node (node (lf 8191075032088930599054) (lf 900803493190008856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115624206496) (lf 954865381221548076) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892455) (lf 1004396184921784334) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9002866869972572291086) (lf 3350935) (lf 3350935))) (node (node (lf 128104984289447) (lf 1116985074618007580) (lf 128104984289447) (lf 128104984289447)) (node (lf 12249124504285802504260) (lf 109959619084334) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 62129856700463) (lf 6493920521460625080328) (lf 62129856700463) (lf 62129856700463)) (node (lf 3342709) (lf 846774597218435122) (lf 3342709) (lf 3342709))))) (node (node (node (node (lf 1204363) (lf 107212584615960) (lf 747687701855387684) (lf 1204363)) (node (lf 128654337392778) (lf 123151745138716) (lf 128654337392778) (lf 128654337392778)) (node (lf 5436465229) (lf 105565330604086) (lf 5436465229) (lf 5436465229)) (node (lf 62129856946225) (lf 6494001586253917896712) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11476885643) (lf 107214866432046) (lf 846770192461004842) (lf 11476885643)) (node (lf 1089973376620322978) (lf 1080950779504082974) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 2023623) (lf 954863185017077814) (lf 2023623) (lf 2023623)) (node (lf 66528306077753) (lf 96767761809456) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10330428896601853558792) (lf 1117002666804314179) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 12953559227) (lf 9150449844055423057960) (lf 12953559227) (lf 12953559227)) (node (lf 123709890896033) (lf 131949851967564) (lf 123709890896033) (lf 123709890896033)) (node (lf 3391763) (lf 1071960074803331132) (lf 3391763) (lf 3391763))) (node (node (lf 1400995) (lf 109961363914776) (lf 1400995) (lf 1400995)) (node (lf 1026937276495052932) (lf 1080980466318344236) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 108807751488355205487591464) (lf 122606552809508) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3490125) (lf 7010528441314304147476) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 100066497314844) (lf 8707655926492527198244) (lf 10000375941)) (node (lf 34637904994347) (lf 954863182198259740) (lf 34637904994347) (lf 34637904994347)) (node (lf 132505178595529) (lf 136351925076026) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192074449) (lf 8707655911099364409352) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 113810124955783) (lf 1335372) (lf 7010564485504485965872) (lf 113810124955783)) (node (lf 1107989974220161174) (lf 819742002056183838) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885013) (lf 8265096210403906191418) (lf 16711885013) (lf 16711885013)) (node (lf 16846315707) (lf 846766899294863396) (lf 16846315707) (lf 16846315707))) (node (node (lf 2080612379) (lf 116561319805012) (lf 2080612379) (lf 2080612379)) (node (lf 69823216705583) (lf 1080956278002286632) (lf 69823216705583) (lf 69823216705583)) (node (lf 1925351) (lf 950373879711924232) (lf 1925351) (lf 1925351)) (node (lf 3490079) (lf 7010429358823966933006) (lf 3490079) (lf 3490079))) (node (node (lf 1035920284480454790) (lf 900803496814116888) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 99135164195684672269221896) (lf 16107044910) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9150666052579048063176) (lf 1071979318672736304) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359067) (lf 1044925284241702948) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 8707718976887310499876) (lf 13355786375)) (node (lf 61027123585063) (lf 8456339484) (lf 61027123585063) (lf 61027123585063)) (node (lf 1744981) (lf 13825065036) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 8781505937789120135176) (lf 16846348531) (lf 16846348531))) (node (node (lf 3422724115) (lf 107214598144054) (lf 8560226095687728234544) (lf 3422724115)) (node (lf 67624193466427) (lf 8855446048566051340318) (lf 67624193466427) (lf 67624193466427)) (node (lf 104576584825608356753915930) (lf 1080969471202000960) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523735103) (lf 846770197829746730) (lf 8523735103) (lf 8523735103))) (node (node (lf 1279072875734867988) (lf 86871619387416) (lf 1279072875734867988) (lf 1279072875734867988)) (node (lf 35738222010417) (lf 16107044908) (lf 35738222010417) (lf 35738222010417)) (node (lf 7852564549) (lf 116011094343740) (lf 7852564549) (lf 7852564549)) (node (lf 3162419) (lf 6936768483318561112078) (lf 3162419) (lf 3162419))) (node (node (lf 57727649128485) (lf 86864505847836) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 900825483422728238) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040943787) (lf 846753704886894600) (lf 16040943787) (lf 16040943787)) (node (lf 3228009) (lf 1044928582776586282) (lf 3228009) (lf 3228009)))) (node (node (node (lf 110511187370117) (lf 900827139132686376) (lf 7010609516003201613862) (lf 110511187370117)) (node (lf 7583703085) (lf 7822176178857304195102) (lf 7583703085) (lf 7583703085)) (node (lf 679959) (lf 136354475212896) (lf 679959) (lf 679959)) (node (lf 8121147507) (lf 1062927586781134862) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910035) (lf 900827140743299136) (lf 7231979464182001549372) (lf 1677910035)) (node (lf 105015911276699) (lf 102265856147496) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820749) (lf 1008916274136842312) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 1098975075497836592) (lf 3187075) (lf 3187075))) (node (node (lf 8191210140077751713934) (lf 1008889885857513496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 581699) (lf 102263037575212) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 1004417075643023374) (lf 7449927719) (lf 7449927719)) (node (lf 3178821) (lf 765699907515662356) (lf 3178821) (lf 3178821))) (node (node (lf 128104447385737) (lf 109955994976284) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 136347495530542) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438094895) (lf 747685508200841224) (lf 69826438094895) (lf 69826438094895)) (node (lf 3219847) (lf 127554087092280) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597587) (lf 878307490654584856) (lf 8560036937906308562980) (lf 1597587)) (node (lf 33538393350187) (lf 12214255644) (lf 33538393350187) (lf 33538393350187)) (node (lf 6510223439) (lf 116560447045686) (lf 6510223439) (lf 6510223439)) (node (lf 7584210993) (lf 8560036922513145774088) (lf 7584210993) (lf 7584210993))) (node (node (lf 9463480452) (lf 13086851118) (lf 1071950177184972842) (lf 9463480452)) (node (lf 1499191) (lf 102265185058846) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1116992771602710582) (lf 1777753) (lf 1777753)) (node (lf 1121531563521933528) (lf 104464343203902) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10330573028832560988168) (lf 116559171977292) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356244511) (lf 8265042157312772997160) (lf 35738356244511) (lf 35738356244511)) (node (lf 1013431976446263456) (lf 954876379156611150) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3473689) (lf 1071961174314958910) (lf 3473689) (lf 3473689))) (node (node (lf 92370051022980) (lf 123155503644696) (lf 92370051022980) (lf 92370051022980)) (node (lf 13893181639) (lf 123153758814252) (lf 13893181639) (lf 13893181639)) (node (lf 132506789404841) (lf 1004399485067329574) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440975) (lf 8781442893991406600212) (lf 3440975) (lf 3440975)))) (node (node (node (lf 13221666949) (lf 109964249595932) (lf 846766893926121508) (lf 13221666949)) (node (lf 26941189316623) (lf 102263037575196) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159329751240) (lf 113262583201856) (lf 123159329751240) (lf 123159329751240)) (node (lf 132507057856689) (lf 7674647250169005228040) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 113260302033034) (lf 15033172003) (lf 1071953475719856176) (lf 113260302033034)) (node (lf 35737953558553) (lf 9150449838557864919070) (lf 35737953558553) (lf 35737953558553)) (node (lf 15101272217) (lf 1008908579568877626) (lf 15101272217) (lf 15101272217)) (node (lf 16846266557) (lf 1062939681409040420) (lf 16846266557) (lf 16846266557))) (node (node (lf 3959676955) (lf 123156242088032) (lf 3959676955) (lf 3959676955)) (node (lf 69823216672799) (lf 113254932529196) (lf 69823216672799) (lf 69823216672799)) (node (lf 1925315) (lf 116008409989140) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 792721504877281294) (lf 3326245) (lf 3326245))) (node (node (lf 26940786663461) (lf 7822347312344609701912) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614601) (lf 900819985864507438) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 116011227922488) (lf 1925227) (lf 1925227)) (node (lf 3318163) (lf 765703206855852070) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 900827138461597726) (lf 765703199876530214) (lf 11208417415)) (node (lf 91277957943850287122169870) (lf 1117009263874179100) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 102762089264516544363790356) (lf 16643981388) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2007157) (lf 8560226073697495678984) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 1080971125167358006) (lf 7010609522600271380530) (lf 12013707411)) (node (lf 34638576115755) (lf 1080950780444147742) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056413) (lf 9150512907644345892928) (lf 2056413) (lf 2056413)) (node (lf 8523817025) (lf 1062942979943923754) (lf 8523817025) (lf 8523817025))) (node (node (lf 10551960982613777399822) (lf 92369177608216) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11806208975238779568176) (lf 900819985864507436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 107761535443012) (lf 15638241477) (lf 15638241477)) (node (lf 3227961) (lf 855761998687174670) (lf 3227961) (lf 3227961))) (node (node (lf 31339370061833) (lf 1008893184392282140) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772278987) (lf 1080969471201902638) (lf 15772278987) (lf 15772278987)) (node (lf 62129722466349) (lf 1044912088491556872) (lf 62129722466349) (lf 62129722466349)) (node (lf 3195245) (lf 96767761121328) (lf 3195245) (lf 3195245)))) (node (node (node (lf 900812293645844612) (lf 1597484) (lf 8781496947082539794470) (lf 900812293645844612)) (node (lf 91882494649641645491191848) (lf 819741997224263710) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 103367511432038938879508502) (lf 16644030584) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7986896951) (lf 792714907673296916) (lf 7986896951) (lf 7986896951))) (node (node (lf 10268893331) (lf 954870336271843392) (lf 8781532987974186729532) (lf 10268893331)) (node (lf 138001260109995) (lf 113260972589096) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843421) (lf 7822347338732888768584) (lf 1843421) (lf 1843421)) (node (lf 3350935) (lf 103363488743480) (lf 3350935) (lf 3350935))) (node (node (lf 123708011454617) (lf 10200924184) (lf 123708011454617) (lf 123708011454617)) (node (lf 1613893) (lf 1080973869248479276) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 87970863112212) (lf 15638257831) (lf 15638257831)) (node (lf 3342661) (lf 846764700808478740) (lf 3342661) (lf 3342661))) (node (node (lf 8560081976655523119240) (lf 123151745122332) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 114912858300559) (lf 1117005965339246638) (lf 114912858300559) (lf 114912858300559)) (node (lf 110621361578709332567638062) (lf 846764700003172360) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3408255) (lf 936852087324147772) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 1204357) (lf 3277185) (lf 1071961175657136190) (lf 1204357)) (node (lf 32438747504683) (lf 100059182383132) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 1080987063388209198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 131957436268774) (lf 6125057697579801018376) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 9597722763) (lf 116561319460908) (lf 7010555475006696325162) (lf 9597722763)) (node (lf 131954281685160) (lf 1080950779504066590) (lf 131954281685160) (lf 131954281685160)) (node (lf 1777815) (lf 864791189114060854) (lf 1777815) (lf 1777815)) (node (lf 16712130743) (lf 936830095749414932) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 107215269642304) (lf 8781695117560772362300) (lf 12282159251)) (node (lf 9224218816401005428890) (lf 11275321384) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 778271) (lf 8855446071655795523656) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 130851279847480) (lf 3326217) (lf 3326217))) (node (node (lf 123158188531864) (lf 954846689523777560) (lf 123158188531864) (lf 123158188531864)) (node (lf 97926681079912863791333380) (lf 136347495530540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266164902) (lf 90170691674148) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424585) (lf 1071944682177413140) (lf 3424585) (lf 3424585)))) (node (node (node (lf 4630585349) (lf 1080971123154092056) (lf 8560054952304818077732) (lf 4630585349)) (node (lf 33538393350181) (lf 13825064988) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510223437) (lf 105565599039546) (lf 6510223437) (lf 6510223437)) (node (lf 7584194609) (lf 7674611221371986198536) (lf 7584194609) (lf 7584194609))) (node (node (lf 5301723147) (lf 10939777070) (lf 8707709972986590625834) (lf 5301723147)) (node (lf 93696104730989123407757334) (lf 116558836432926) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8120967257) (lf 9150485882748046737466) (lf 8120967257) (lf 8120967257)) (node (lf 136905574121688) (lf 130852622270574) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 720660063086346376) (lf 136347495530563) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 35738356146207) (lf 7822347321140702724136) (lf 35738356146207) (lf 35738356146207)) (node (lf 942115) (lf 1117009264277127252) (lf 942115) (lf 942115)) (node (lf 3473693) (lf 1062963870664851536) (lf 3473693) (lf 3473693))) (node (node (lf 56628540203047) (lf 7379535382582227583000) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646665) (lf 12482723886) (lf 1646665) (lf 1646665)) (node (lf 132506789388457) (lf 1071979318270083114) (lf 132506789388457) (lf 132506789388457)) (node (lf 3424597) (lf 747687708834709540) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2617319431) (lf 131954482479132) (lf 7010609514903689986084) (lf 2617319431)) (node (lf 34637770743847) (lf 1080969471201902620) (lf 34637770743847) (lf 34637770743847)) (node (lf 696403) (lf 12885934144) (lf 696403) (lf 696403)) (node (lf 8892402629997261095088) (lf 7010609499510527197192) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219407) (lf 16107044931) (lf 8707709976285125509168) (lf 5436219407)) (node (lf 66524816023593) (lf 86869874933790) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007709) (lf 7600959383852160712768) (lf 1007709) (lf 1007709)) (node (lf 137455329968348) (lf 846767998806491174) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 12550627467) (lf 136352529105016) (lf 12550627467) (lf 12550627467)) (node (lf 105015911309471) (lf 12482723884) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 116009886384170) (lf 1876069) (lf 1876069)) (node (lf 3195179) (lf 6936714440123032567822) (lf 3195179) (lf 3195179))) (node (node (lf 26940786663433) (lf 8855446045267516456984) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107132035209) (lf 102259682132014) (lf 128107132035209) (lf 128107132035209)) (node (lf 7181262891) (lf 1071979320820219984) (lf 7181262891) (lf 7181262891)) (node (lf 3514795) (lf 1071947981517602854) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2751668233) (lf 1080971123556745246) (lf 7674638259462424887334) (lf 2751668233)) (node (lf 35737416622121) (lf 1117024657037197340) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834406036) (lf 136353267253326) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 738668413609869326) (lf 16443662549) (lf 16443662549))) (node (node (lf 117108257235077) (lf 107214866579514) (lf 936852081955274808) (lf 117108257235077)) (node (lf 94905178124558541550600218) (lf 837761893560336424) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1663131) (lf 8855446067257749012544) (lf 1663131) (lf 1663131)) (node (lf 8121098305) (lf 846773496364630064) (lf 8121098305) (lf 8121098305))) (node (node (lf 105014032031895) (lf 10200907800) (lf 105014032031895) (lf 105014032031895)) (node (lf 106115624304816) (lf 1116992771199516716) (lf 106115624304816) (lf 106115624304816)) (node (lf 16443547845) (lf 130856850129006) (lf 16443547845) (lf 16443547845)) (node (lf 3473723) (lf 8781496933888400261134) (lf 3473723) (lf 3473723))) (node (node (lf 92919941079177) (lf 864783491727163420) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493458500) (lf 954873077803057198) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1957999) (lf 6493893499862860808200) (lf 1957999) (lf 1957999)) (node (lf 3178869) (lf 1071953479075741744) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204359) (lf 878288798956634136) (lf 1099005863165591656) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 5100650524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 131949851967534) (lf 1712209) (lf 1712209)) (node (lf 131407344877774) (lf 8560027915313891016712) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10403045515) (lf 1597486) (lf 9002803834970951778346) (lf 10403045515)) (node (lf 102816619585683) (lf 819741997224280094) (lf 102816619585683) (lf 102816619585683)) (node (lf 1827015) (lf 100064014467126) (lf 1827015) (lf 1827015)) (node (lf 2039929) (lf 90170692042788) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 1008916280780783688) (lf 9003074061943710777406) (lf 1253401)) (node (lf 33539064438813) (lf 7822284270745919422504) (lf 33539064438813) (lf 33539064438813)) (node (lf 1843297) (lf 1080977167783411788) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 936852085981970492) (lf 3457297) (lf 3457297))) (node (node (lf 417827) (lf 100065759117336) (lf 417827) (lf 417827)) (node (lf 1026937276696404162) (lf 1117005965339246636) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 108807751488355205487820840) (lf 104464342736958) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3391821) (lf 6494001592850987663380) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10000343173) (lf 107213658325020) (lf 7010555471708161441828) (lf 10000343173)) (node (lf 11068316686594672508964) (lf 16643981340) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 7583965257) (lf 116560715481146) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 7010555456314998652936) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 5301985295) (lf 13087752250) (lf 9002866885365735079978) (lf 5301985295)) (node (lf 100617327796375) (lf 10604232734) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901657) (lf 1116994970222952506) (lf 8120901657) (lf 8120901657)) (node (lf 2056435) (lf 792723703766319140) (lf 2056435) (lf 2056435))) (node (node (lf 972865490711134344) (lf 1008919579315667022) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 34638576148511) (lf 9150593959243499175976) (lf 34638576148511) (lf 34638576148511)) (node (lf 1990885) (lf 1117024657439916144) (lf 1990885) (lf 1990885)) (node (lf 3408159) (lf 1071986463082397804) (lf 3408159) (lf 3408159))) (node (node (lf 127005875298439) (lf 7822320290746845429784) (lf 127005875298439) (lf 127005875298439)) (node (lf 57729259970569) (lf 13825065006) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 950363986791481392) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424599) (lf 846766900637040676) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 107212987269150) (lf 8707709969688055742500) (lf 9597689991)) (node (lf 61027123585067) (lf 954873077803057180) (lf 61027123585067) (lf 61027123585067)) (node (lf 1728707) (lf 131954818023496) (lf 1728707) (lf 1728707)) (node (lf 7852679219) (lf 8707709954294892953608) (lf 7852679219) (lf 7852679219))) (node (node (lf 149538950479886) (lf 1597566) (lf 8707718983484380266544) (lf 149538950479886)) (node (lf 94300641436780481776779288) (lf 8855392005370522796062) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 1007691) (lf 900825487046672448) (lf 1007691) (lf 1007691)) (node (lf 1126034063100707004) (lf 792727002301202474) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1279072873654468628) (lf 900803493189877784) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1581121) (lf 13825065004) (lf 1581121) (lf 1581121)) (node (lf 7047258149) (lf 9395920952) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 7010510423617259749390) (lf 3408175) (lf 3408175))) (node (node (lf 57727112241161) (lf 1080947481909264408) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560226109437932765320) (lf 1080966172666970158) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726059) (lf 765688911594078216) (lf 15906726059) (lf 15906726059)) (node (lf 3342691) (lf 846770199171924010) (lf 3342691) (lf 3342691)))) (node (node (node (lf 79791760605869319544422404) (lf 878301994170105896) (lf 855775192826708006) (lf 79791760605869319544422404)) (node (lf 35737416605737) (lf 92369580261406) (lf 35737416605737) (lf 35737416605737)) (node (lf 729159) (lf 136353669906516) (lf 729159) (lf 729159)) (node (lf 16443547861) (lf 78074721271822) (lf 16443547861) (lf 16443547861))) (node (node (lf 116558232961156) (lf 1080971125435793466) (lf 882809985133166648) (lf 116558232961156)) (node (lf 103916399583387) (lf 1008898681950552104) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 1080969472141819968) (lf 6510321749) (lf 6510321749)) (node (lf 14167666968140198969408) (lf 1044931879969292336) (lf 14167666968140198969408) (lf 14167666968140198969408))) (node (node (lf 8191210140627843104918) (lf 83567984345112) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115489988768) (lf 1008908577555300396) (lf 106115489988768) (lf 106115489988768)) (node (lf 7449944167) (lf 1004399483456716814) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 7674728318260832927758) (lf 3375425) (lf 3375425))) (node (node (lf 128104447402121) (lf 92367432777756) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 113254932774958) (lf 1695823) (lf 1695823)) (node (lf 69826438324303) (lf 7010429355525432049672) (lf 69826438324303) (lf 69826438324303)) (node (lf 3252619) (lf 855781796473192498) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335435) (lf 13087473688) (lf 6936723459416915230756) (lf 1335435)) (node (lf 1053944578863022218) (lf 131948911902748) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412361) (lf 109963377180726) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211049) (lf 6936723444023752441864) (lf 7584211049) (lf 7584211049))) (node (node (lf 13624500363) (lf 105564055535662) (lf 855777391849963562) (lf 13624500363)) (node (lf 1089971177395601554) (lf 1116979577059917854) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1630359) (lf 8855446061760190873654) (lf 1630359) (lf 1630359)) (node (lf 8121032761) (lf 97867273437234) (lf 8121032761) (lf 8121032761))) (node (node (lf 10330573011789929414664) (lf 1117002671837872200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12886450362) (lf 864783495888109608) (lf 12886450362) (lf 12886450362)) (node (lf 1013431976714764496) (lf 136347898544204) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375385) (lf 1098981672567603260) (lf 3375385) (lf 3375385))) (node (node (lf 1466531) (lf 10201169944) (lf 1466531) (lf 1466531)) (node (lf 1630279) (lf 116556688949292) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 950363985986175012) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3539277) (lf 792714902036152340) (lf 3539277) (lf 3539277)))) (node (node (node (lf 11074117765) (lf 107214597963804) (lf 8781442902787499622436) (lf 11074117765)) (node (lf 26941189349391) (lf 1116992771199516700) (lf 26941189349391) (lf 26941189349391)) (node (lf 132506252353743) (lf 12483280954) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074417) (lf 8781442887394336833544) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 86871016292486) (lf 1597516) (lf 846773490995888176) (lf 86871016292486)) (node (lf 1107986125593821334) (lf 7822257243650597011486) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368537) (lf 8855392020763685584954) (lf 14564368537) (lf 14564368537)) (node (lf 16846250171) (lf 855774098549620772) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378259) (lf 1080987066810892384) (lf 1946378259) (lf 1946378259)) (node (lf 69823216705567) (lf 1116985075021316136) (lf 69823216705567) (lf 69823216705567)) (node (lf 1990887) (lf 1004417075240370184) (lf 1990887) (lf 1990887)) (node (lf 3522847) (lf 738678309348737038) (lf 3522847) (lf 3522847))) (node (node (lf 8486322021408760414342) (lf 1008889885857775640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 16643981358) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579048063144) (lf 1098994319367241776) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3391835) (lf 1062939682751217700) (lf 3391835) (lf 3391835)))) (node (node (node (lf 10134610055) (lf 819744752982736926) (lf 8781505953182282924068) (lf 10134610055)) (node (lf 61026049777679) (lf 1117005965339246620) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 14227767372) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577880243) (lf 9002866866674037407752) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422773267) (lf 954870335600754742) (lf 8781713125362212110384) (lf 3422773267)) (node (lf 33539064487979) (lf 9150593953745941037086) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827037) (lf 1116998268757835840) (lf 1827037) (lf 1827037)) (node (lf 115457101795695841518534718) (lf 855777397084504106) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1302559) (lf 7822131139562495524888) (lf 1302559) (lf 1302559)) (node (lf 4362575929) (lf 16643981356) (lf 4362575929) (lf 4362575929)) (node (lf 7852564517) (lf 122608164110396) (lf 7852564517) (lf 7852564517)) (node (lf 3359031) (lf 7010555459613533536270) (lf 3359031) (lf 3359031))) (node (node (lf 31338833158153) (lf 10603446300) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 105558217064494) (lf 1663051) (lf 1663051)) (node (lf 16846250155) (lf 855760904141651976) (lf 16846250155) (lf 16846250155)) (node (lf 3260777) (lf 1062942981286101034) (lf 3260777) (lf 3260777)))) (node (node (node (lf 110512261243017) (lf 1008913530189774888) (lf 7674692302657953431590) (lf 110512261243017)) (node (lf 4362477609) (lf 9150341752166807830558) (lf 4362477609) (lf 4362477609)) (node (lf 974919) (lf 15033417824) (lf 974919) (lf 974919)) (node (lf 8523817079) (lf 1071934786035892238) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080579607) (lf 105564055633984) (lf 8560145037491505184828) (lf 2080579607)) (node (lf 105015911211163) (lf 105564391079976) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 1080973869248512072) (lf 6241820701) (lf 6241820701)) (node (lf 3219847) (lf 97865930571826) (lf 3219847) (lf 3219847))) (node (node (lf 106113677910169) (lf 1080947480969183256) (lf 106113677910169) (lf 106113677910169)) (node (lf 1614019) (lf 109956263641132) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 1044957718626762766) (lf 6912794663) (lf 6912794663)) (node (lf 3195205) (lf 792721505279934484) (lf 3195205) (lf 3195205))) (node (node (lf 128104984289417) (lf 5100634140) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929465358) (lf 8456339502) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110621361578709332567834702) (lf 765699906710355976) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3416479) (lf 129753110380600) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 7158066364012550996100) (lf 900827138058944536) (lf 6494019616045590200356) (lf 7158066364012550996100)) (node (lf 59926672416811) (lf 12482723868) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965263) (lf 123157516910646) (lf 7583965263) (lf 7583965263)) (node (lf 7584194665) (lf 8707610875103090622472) (lf 7584194665) (lf 7584194665))) (node (node (lf 1155210) (lf 116561319460910) (lf 1098971775351849002) (lf 1155210)) (node (lf 31339772796967) (lf 105563719991326) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288981) (lf 864793388137316410) (lf 6510288981) (lf 6510288981)) (node (lf 136905708437736) (lf 107762878087236) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10330573028832560971784) (lf 116561319460940) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 69823350956091) (lf 900812292907139112) (lf 69823350956091) (lf 69823350956091)) (node (lf 843877) (lf 8855446074954330406990) (lf 843877) (lf 843877)) (node (lf 3522841) (lf 1098982772079231038) (lf 3522841) (lf 3522841))) (node (node (lf 125355601207458) (lf 131951596797976) (lf 125355601207458) (lf 125355601207458)) (node (lf 15503794375) (lf 1117024657037197356) (lf 15503794375) (lf 15503794375)) (node (lf 136904835915977) (lf 1004407181648838694) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457359) (lf 7010564470111323176980) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221798021) (lf 13086851100) (lf 855774093315080228) (lf 13221798021)) (node (lf 61026184060967) (lf 900825483422728220) (lf 61026184060967) (lf 61026184060967)) (node (lf 131955422773448) (lf 116561118134336) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507057660081) (lf 846751500763332616) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 113260302033030) (lf 15033720928) (lf 7010609521500759752752) (lf 113260302033030)) (node (lf 31339772715033) (lf 864777998329970718) (lf 31339772715033) (lf 31339772715033)) (node (lf 16711885001) (lf 9150666026733141884986) (lf 16711885001) (lf 16711885001)) (node (lf 16443613405) (lf 1071946880663797796) (lf 16443613405) (lf 16443613405))) (node (node (lf 10671579283) (lf 123158389571680) (lf 10671579283) (lf 10671579283)) (node (lf 69823216607263) (lf 116553870065708) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925283) (lf 10738565203) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 846764700405825550) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174565) (lf 927825094578389016) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 954863182198259758) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 122608297689144) (lf 7449976939) (lf 7449976939)) (node (lf 3375457) (lf 792724804620124198) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13356032135) (lf 107212987531294) (lf 6936741474914936373286) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 116556688949276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 102762974726248130400632852) (lf 1032268) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1675405039932162148) (lf 8707800026287440527368) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 12013756563) (lf 107214598553654) (lf 8560136024794692288562) (lf 12013756563)) (node (lf 67624193450027) (lf 1116979577463177246) (lf 67624193450027) (lf 67624193450027)) (node (lf 1810587) (lf 927847084810944576) (lf 1810587) (lf 1810587)) (node (lf 8523751521) (lf 1071950179198681130) (lf 8523751521) (lf 8523751521))) (node (node (lf 10551960982613777367054) (lf 756688305382555672) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115691421873) (lf 100060658843692) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638241445) (lf 116011631214660) (lf 15638241445) (lf 15638241445)) (node (lf 3277113) (lf 936826793187803150) (lf 3277113) (lf 3277113))) (node (node (lf 57728186064937) (lf 1116979577059786780) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893197963) (lf 1116998268757737518) (lf 13893197963) (lf 13893197963)) (node (lf 13429734148749317144652) (lf 1062926487001071624) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3162479) (lf 846773497706807344) (lf 3162479) (lf 3162479)))) (node (node (node (lf 7379454317793297612932) (lf 100066497314860) (lf 7231979452087373643814) (lf 7379454317793297612932)) (node (lf 132504104607913) (lf 900806791724892190) (lf 132504104607913) (lf 132504104607913)) (node (lf 1777875) (lf 7379535399074901999670) (lf 1777875) (lf 1777875)) (node (lf 8523800679) (lf 81373256155156) (lf 8523800679) (lf 8523800679))) (node (node (lf 10671562903) (lf 1008913531800387648) (lf 8560226102284798001212) (lf 10671562903)) (node (lf 7010609527555859234970) (lf 116559507521576) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1810645) (lf 8855365006862502707272) (lf 1810645) (lf 1810645)) (node (lf 3547567) (lf 104463000387640) (lf 3547567) (lf 3547567))) (node (node (lf 105563922088088) (lf 837753097467314200) (lf 105563922088088) (lf 105563922088088)) (node (lf 46734412161093) (lf 1117002666804314156) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040911047) (lf 122606285127700) (lf 16040911047) (lf 16040911047)) (node (lf 3293511) (lf 855771900063236116) (lf 3293511) (lf 3293511))) (node (node (lf 1044928033423917192) (lf 131948911886364) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 131405666967695) (lf 113258154016814) (lf 131405666967695) (lf 131405666967695)) (node (lf 110621361578709332299202606) (lf 882793497022201864) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3473791) (lf 1044938478381236284) (lf 3473791) (lf 3473791)))))))
set_option maxRecDepth 524288 in
private def p29639 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47668d48718a34704d407b91a302b5020e1808118810302040018082a3af13f436551d581ca46c622391b0a3a7130c09551d18ff61efa8e7c72d02b5473628683452397042c0b751ad898646b28e4c50d02f2469a8e0c509238146de2518447236d471e34391c5897e16b435247f98ff61fe28e1c3470216448a8e0c4b509f614628dfc509236546f6283831d027a056a8ddc0691b951e963d291b98fee1e128d7c4c3235d1e9e3f887a6a36f117c08c91b58f4a1fdc38c51b38976469a8d8c45f0f4e1fc43928150a35f05dc07f812aa35b040c09551ab8cca19a42a247358f8e1cd28d4c7f70e45469e27e8518a34b04d489291a382a2468639687fb0e41467e25a86a0a33b12a4288519b828205ba8afc08b22bd46662c285830935465e2ea8606841b064c2c2820ca32b14fc29a80530369464e01a80a0a32315642db518d8ab217928b9c19522e5460636a86170bf145ce0458216a2d715f48b551538d2e163a8a8c5810c0d445e04a84ea81471584365409f813e00140514e61897e126a72fc4c30259394e2c085d522e606e2720c5cf042538f60cb91809c6315f40f691869c4f0374149c19705250a660cb82989c0313ec2334d35812208523f6c08d01411dee3de877a8fd72bdc57a830d13c91f5604591528dfb15ec2a246478fc21fac32f454786e611641c444618966126a106c05f036d082e01e84608347454472086471c4e34d42a38e31032208342e085c51cbe39842b285810346000c0dc8b39041608d45a38e5306820d6c5a446a78dfa1fb234fc69f090a1a9a106c5471c62083472986471c4e08d488b420d841a392c72085471c620d6c69a8e0116910d563f787d48553051c0a2801e841b151c71891511c820d5418486471c4e34d40c88b49041a38f416b8b4705fe0d048c68b38841b151c7188e4106aa191c713818d1a6a0aa4729823505a60832154d1510c8e389c69a85471c62064459c82a9231b08e411b8e611bd616048b5c05903710c4e2af8e58841b0c4c10651618a76181a8a8c6470a8e454488bcd351671386e2e485e48de71bcc0004e0186c2380269bc059042a14d40dc46479a6a45ac2a381911a6e386c0f49161042a173c2ea91170c8d45860458dda9a6f34d42a38e310322458459c46478c8e2d520b5c16b016d34d62a38e31032234d4725821d0456376c7138e5f011645e269ac5471c6246346ed80371a6a34dc050918f8d8a1af404647e98fd21fd43e951138322444a8c6ce5f043e376c7138755806e453238fc7f30ea91bfe08e86d18dfe1c7a364c6c909ba1b428c5c7790e8b1f843f543138e8a0c4a1cac377072946260c880370339461e02c81b4843306c40d9800d0a6a08628c2c569033f06440cf5183801e03ba8b1c19122c545760c8915ca30303748b6473f8fe61cfa3e7c5290dfa1f3a8bfc5cb0b9a13aa8bec1910ad2194c0d18007052d1d1e3fa87468a8f151c0f2916aa2eb07940c8917b034214ac2969174a2f7000c00281b50a6a08528b5c19122d606728bcc5cf0429398e0c8800503451dae2b486f783221bda3a2c7450ed539762b48e598322068a2a3c5471cc615a40c88ddb0def00dc0d145479c3606442a38e5d03e6157c8b581a08a8f390434a854b039a15c42a386f70b1d37c61bb803f0ad60e4a37bc6f70c3e397a37bc6110aca17942e486171cc1151e72086950a96151c6f887d30dee1fa4331845508b239648bbc377007e15ac1ca51158322157c0cf47458fe61d1237ac5cf0bc9151e6ed803b1c8206440d1819d0a8e157c2b481e51cba386c88a8e271cc61a540dd80990ae200540438deb22b61cfc37a87e701de11543315115832244546ed808b042945d60da9173801a08528b8c487057145be27f8466a2db194c14c516b806e376a8b4c191007e15ac0d05167806e02728b2c5d9012e085a8b1c5690ca60a6400381a2a2c308f411f8deb1cc202448afc5d5042945761498295000e14bc0d1515b831a012c12481a8a2b31c2472ac7fb0e5902fe2b186c6817b02f400680be99ff194c3384cf39caa33cc67b841519fd33ce214841f19e5395621784250836343a71bc0470ae206a2714ce291caa38bc1278e369cab08e411a8e549c53388471482431c49384e8ac8e131c4208ec7125159a2b2386411a8e14a2b3091c1198e2ea2af120423f808f012613aa8aac09122a7173c10c47898fca1e228a8ce1b1c6208cc713514f839206f470751298a1644a28a6c08b0131452e2ea8608a29335646ad849aa28f175c10a5145a28218128a1c3070d6f1adc35a854487ab050400f43cf87aa120c1e7446186ee11842b38394a283174c2e884eaa27f1304096513d898204ba2cbc7c10b2b1fdc3d2451f8b2e147c2ca513b89ee117489cc14f226f1e9c89ac7f10e4944ce279814f0a2244c639187f70f8144be1ec83e6a25b0f7c206512b8322064c0ff46cf8972142421986cf09b6145a894c39d08151b3e1ce85090866101a306c6b30d9d182e30685350c150c0639687fb0e2d04c6261812e824f04c4243812685df0bbc04a821685ff0c0427482fea24f041409f817496df0c341888b6ea24b141c09a911ca247050c0b75121892a121488fc07707a1232646588c90a894476191911b81f6056a88cc4f1084e0f9a88bce611cbe1854718408d8112023427551158a7e14b4889c03b0345) (ReplayFast.packedGroup 6 0x42c8fb47f58a0e468a3f9c4f723a91fc6223913a8fdf140489947e58d0244d23f1c4a9239d1f862b791808fbf14048f947dd8326390210cc19504311f6e0ca8d368f9b065472047cb832a394a3e3c1c7229d1ef60e78e368daf06548bd42138326084a0aec50702b90a2e0c7828a851b063c14641a9831606a2107c18d041d0e1e1b9838687130dcc1c443f58a060fd222fc44708bd116e223845a82c3141c0b041598a0e05620afc50702bd0fee28286d687f3140c1fd43f78a060fe21f9c50307e5066e28183f6831306240cd47298f8e1ca23aec7ef0eb91dde3fa87768e731fd439c47af8fea1f723c9c7e50f251d2e3f2874a8e1f1f9438747158fe21c523c0c7f70f011bee3fb86fa8f1f1fdc3c7476d8ff61eba06cc7fb01b11d863fd87608e271db438947bb8eda1f8a3dcc76d0fb51df63b6877c87371ef41cd47058f7a1c123dbc7e1100d1d7e3f0875e8a531fcc29446f38fe61bca3dac7f30fbd14a63e585288f671f3429444d58f7613523d8c7b909a91ebe3da84d48f031edc26a447d8f6211f23bfc7b308f91c563d7847c87371dfc1cd47138f020e6a06cc71301b11bee38a80d880031bec00052778ae206ae0c581aaa4eb03ec0adc50702b549ce25485118a021442938c0ff02dd4476283911ca44313fc910526f898648728cdc50d233545ae0c9916a9a6b065469a51878326461a8afc19522bd45560ca915499ff15a467f516d832e45b28a3c195228d44b6285912c871f0ddc1c7465b88a2196a177c19505dd06860c881a0833b06440ce41b7832606da0dcc193037108460ca82108a37142428d45198a12146228bc5090a2d06d60c981b48367064c0d941b1832606c2235c44d08d51196226846488d3113423443e186f60f821c8c37707210e4e1bb8392880f142c203451d8a1214721d2c379074949b60ca8212842f065410b4215832a0852204c50b0811101628584048817142c205440d8a16103214dc19705350a5e0cb8296852b065c14a4131820604c20b9c50d02e505b6286816c82df14340b741718a1a05c290cc34724311f560ca87d49c63064c7185165832a4592893c50d224d49ae2c4869ea3ff1a8434f92250d0647fa0bac50d02e90e7e1cf849aa3df056426883f4a33b03e42548501023a47bc8ce5269897e16b434e5267805a01e2910c44d0cde4882932cdd51d8e073c78852638ec61cba930c34702160ad23cac7c70f29497e32e869ea3730e6489783b523721e3a92ec1030259496e32e86a0a4b31e941d95257a3b6045292ac1792385494e28380f702b5494627b80e523b9493e4bb80e51729493635886af0a891e1e3f8878688bb111c07291dd226e1172925c06d058a492a924c54523561a0c34e47738bc64922395c7730e55492e27b80e5022a47648ee524589fa4912924c5e10a891c8e3fb872302a5491e27e920c84cf0aec13352418e4a47b408a521d8d0e1a928d9c7990f051cb606781dd0199118e223845c858f0b1c0ab921d0a121cb4920817f23650e2e231838b0bc949069208b58a48b14240bf8518a48349045a4524381ca46da920c6dd16ad1cb63968b58967b01ac069472d95c22d2490e82c70e5a1b845aa472d865612f427e85090a2e10dc13b81350a0e49043fd872d02ba02ac0568b3ca4831c245a78b4d015a48a291fc399076d48f63cc8708a47713e40a7516f896a45ba8d8c4f7236148e626186a0a45f48bc5a446f980021ef437c52378ab2151288dc507067a446a919c5070672446a8bcd1a90e150b1e90e82c714f51c463b98710858f14245708b49058e46cc0bc9179058a259a3ccc7fb0f3145e627e82c70a1246cc0bc8b4915c209dc8bc8287246545e6570920d010245e404f8dd2858f2d245709237058e2d5a91bcae1169209dc91ac2812467027c772517980ce01ac4b6411f832a45e208ac11f08e2045289ac33b226948c627e920f8a1205e4907522f8dc62d62916c4d3098e054285ec6d5217945be226916ea4571074279850107b248a4384870f0ff61f943cc87c507ea11bc2885229882a033a190c58d095601ac1cc841b076d099e133832106b9489e24384990d41489634285990d39488e24d869d0b5a0e92910c38b08c5487e0458ee4a43b2d6490e8b48a4371b2490d86a0a2df19ac8b7521d8dc62d4a902c4a32409486e2f185e123d544d60d282a68ea31f943a8471b8e3644d40a752198a1a042c0a181748567199c2a242b185621264159521789ba137c18151c38a1a470a90ac509241d472e26f84d723951d8e3fb8762a427111c1bf845aa42300b404e47578ff61d5a907c4bd0a311eb63fd87ad08f9483628484390972145a905c7ff0f3f1f943cf520980d20472903c0691ba548160728118a34f14248d3520388a213aa900c6870d4147fe2d191f90a8947a618a91e8a3fb1cb43fd8721029d47ee0348116a3f3178435886c6a247143489151f78a1a0d148fa804f02e547d62868345239a466c09f801ea3e712942168510a2470d0c8914e01889a380239bc7730e6d47c627486ca8eb31fc43ac51ef8f8647b63f8871aa3d71a143418544a3d31acc36551e7895a01a41cc8d31023a479623e87170ff61eb28e7c501027a14443df87fb01ee0ccc8e751d1a3a21cb28f1c2512191119e2268466a3c3113423151df8b9218bc8c651dd82760c340a851db82a2)) (q (ReplayFast.packedGroup 6 0x44e4034865d022e47a438b8e551685222692384a302f622244458a7d09fa03dc89c865d23d244d434992050e2e395495c930f16b5222e92384fd094605ec27b928d081e10dc4458a7f15022a0c03492c6911713f494684a301ca13dc09a80f72272197434f85af0c762b8436480670612476c08b4889a48e13f4251817b1112222c53eca7d151229fc07c82c322762a02445d1b71745222627e817b09764a3454591390cba489434f85a30c76222444592f4a25703940bd84f7150e04d489c865d09fa47a45b8912b174103c6078896697271ca43b44883a3a24cc2078cb9313e22d649b180f11105394e1658067022903c65a98b931ca503b6078800701d9394e72986db16ad44d607284f715122dcc09a912ba3fa4ae2729c687238a039427b91351695220e5a98b4911064d14729912b05862d5a9b5c4270fdd4d1607c912b8db62d9a729d3452409220e07284f7110603e489a8e530cba117c2ca87c10a22109c5af488381ca13dc89a8e530cba117c8f9859500c2019c3e08ae10a2209fc2d7840f084e44ac325864d040216042e488832355394e34f85af0b5a2b845ae80671ca6109c5bb53638e362d529a2d1ed0f864d1289ac0690fbe10b489a5357897e16b41e55319a4be46c288dc57d03711c6e38d8b50971f001403d471b96924d5c0bd89f122361c6c36c896714f62dfe25180e509fa13dc07b91390cba47a49b38b73171e4ae45bf93630e611c6e27b817b12f62a2c0729139026a03dc98c8ba30d261c6c90253698cba4d9e25d9200a27304d425180e509ee44e422f536583da0a0a9b1d1ed23f54d861ec935d8eda1c828fbc65d23ed446e88d8966a50f0dfc4b7511b82f64a1c53d84a301ca13f427b813501ee446c9ae8b5d26bf01a438d8116a23704d407284f723fa446a943c17b14f613f494391b796d203dc07284f705864aec8db87170cba39548f492cb16e94d7607b81350972145c219814f26ba2d82943c0f70946039427e84f726322d9c5c78b7f00d247cc08b865d0e2e47a472a92cb16e52e3e09a84b90a2e10cc9438b8ea6bb02b4942531981ee04d425180e509fa13dc9468b89029e1fc41bf872117023954219931902b14d6e8d481508fb702443ed5357a6ae2d4a9acc34106cd4d5e36f8b58a6ab1564364442b88562e029a9c26d01a11f3e3e7806300014d462d98444a69f175410a534d8c7e145a9a5c4db0a2d4d2699e86c892f325e44bd4b4396ea04f49298333168544d63e091350f8525e636d8978a68f1b6c5ba5345a662109c5c3cb890db62e1a9a1cb410db62d0a9a0c08b0429280650086db14054cfe3ab8716a67b18f434f533b884e10b45bb533980660e5299bc37b09d54cd613f8366a66702c40ac5327867e4c9a998c4ef0a214cbe72a87bf0fbd4cb632e91e8a6571b7c501532986724c9e055815e973b1b645ce532586660572991ce5525714c865ab931f8db62d623d9c7b30ef60e1a964c0ad2592066a98ec5b30d494c6e05680cca63302b45c85317815a056295cc13d25712e4e98b897309522e4a98bc4a3093e25d298ac0671ca54c4e23391e10d8e039c988c56307254c3e09a911aa61b04d40ad5287815a4a1a985c0ad2521116e22d87a907d94c2627a912f0f52116a983c37f1d3d4c163b6878ca6071c8472a8799259b4b340ac4615a45218541f553018ace0e3a7a1c0ad1e854bfe2f18392a5fb13fc33592e8a5f7038409652f9820604ba97bc39d08094bd692686c6a5e7133c1f552f1826a0542977c3d90ed94bb601c8390a5d7126409552e9898647fa973c0ad02b94b9626192e38b5e1a92970c05903714b7e8e88510a5bb176c363465b8522196a96dc483092e04b296cc5ab0a894b5e2138510a5ab126409752d381fe04ba967d2cf08bd4b4623192cf8b2a1f0428852cd88f20fd2965c32f027a49d2964c4d102b14b1e1bf91b8a58b014c0fd52c3897210e428e52c189fa479295fd1a9029d4af635986cca57703e41619204a5730cdc92952b780720e4a95ac0f7015a045c3ced1ed0f394a6621a9298a56716bc34f52b1873202b4958879ca3e747cc22f52b18f0e0eda8f2c4b90a31353e07c82c30cf24a4c6a791e4a55f0fac956c7930e4d47568ea8114a55701ec00780e8a5531e7c39952a7a2f60f42952c0a501994a8e27c91a90f1e053c1f3c4d107cd4a868da8114a53f11f43c483b6a53b050c0ba529b802a03a21dcc3b9100f1e9422d479d8e621e744034403a282100c1f05299873a101a94bd225252b4934365529381f20b0c08e529187320fd2947c033072134de04380a0821b043469b528d8976145a945c0f7026a0562944c6bd09d54a1e0a79285a34205621f9d20b07e51ea63c987a8a4b313d41bf925908c54a0e25891a6a503041400f527f8b121a8a93ec567072544d62ca878723da117c08b865d08f244d293dc4fd0a3549e625d851ca4d713441fa51f78bb61b2216dc2db0ed944ee27c80e5240a0dfc89d46f98df21eca8fac55d07250f3e2d883cea3e746d408b51ef89f612c428b51d58d26117a8e7c03f0ad639628d1c3d907e546762799272a30312d434f91e108ce16ac8a7517b892a1a928a7c03d072544ee8da8462a26b49ac1db5133873a0f2a729c2bf23393906017803308c938de02a849a9a6f041c00f48078a0647ba1c5c44d07151fee08591f48fef) (ReplayFast.packedGroup 6 0x514629a85e4850f18f41434dc5878e01f26daca4514921b6c5254d69815a35a26d3c57d00a606da107c5c1041d35de5ed8be10db62f7a6b8c581036535ae6088c0f0dca302a699c1bb1ae235ac0ec81d71aee35b46994bfb80b206c254ac50b0a1a2a540568bfa9af300bc03e4d7380a606d26b7c053036135b60298b098afa06d24f5c6db13d529c65388a7906722c22538c33f067629c2578caef15e61b6c57842db85b635b412c8da685b7093c1268d788483090416d82431add0b6e6b98db0848335e46e282411b690b6616c82daa88b129466450af8aae193c32f4d9f93d61b8c4f74d9d808e51126b7c25904aa35bc8578d9c9ae7091411f8d73215e367aa27c581036906ae02381aaa89b142c28680bca897142c286804f018151261e384428c17142c30554478096095ca224ae795ce2bcc19b8a6ca88b15d40d454438a16143454c9441815a2ffaa1fc5d50b02183aa1ec13509e6053aa1dc7bf2663127c99854398b2244463dc8742a16316048c350af8a16143404880590181423e26186a4846b08d4868908f049e436211ac235222208e48574235846a090c858543780be016420354358b9e34d2a19c3c31be1247648f891d003d50c625e817d025550be3298296a85b00b469b542b896a13fc33591e0a853180c1d08404a637105498d445b8942116aa13c0db011e007a838c0330aba0f141c950418b9e15942f24e43834a0cec8374e0f9c86410480e81cb1c1d390e72181bf03ae3872721ce43038241c2a12c4ff0729508e00480170131404e2b185670d911e4621087909c2b38540ea81c903c2381a70ad01303b6070c70a5013a0263822813d027214a413410d90c4a04f508c10e8227204d508e8198221211150867888eef044e3aeaa0fcf0f04423ae2a0ec0dd0535506e27f8670a8333c4c76a82231d69505e76e82211d7950560e181c9205946463179190a827058c04780b6a823006400580a0a81f3c2c78d82251dad50360a484eaa817048c03c5409a10e40bc11090bea80f501ca0490550456411aa04c227045243e2a03d02f219e08b485f492f8aca06822efc61f0a92177a20cc939121e106449752cf893e4b3aa02c6971df9500e38887c8a80305dc0b74883893e220a9ffc6330bc94ff60be91a6a7f74d142db53f981ca1fba9fbce9304423a3a9fac27115e94fce16e8c34a7e317548b953ef865e0cb454653eda02a41cc9d88ec4a7d740fc10d9096a7d340fc86dd0f127623bfa77bc21b043e40e486d93b11ded19be0469192817f13fc33780bf23c14f9e8d4814ca7cb1444898d13102a51c8e391872ea7c745942ea82ef09d54f861329086a7bf2ecc1038c30a027073c80953dd865a06947e253db83e206729ecc5d524d94f5e00a80eea7ab02349da80989d633ac410d8ee2a7a715940cf52e1806a03ba0aac58125c105360a684c902a94f4627f85e30cde1b1a9e7c19b279b131428853cb84c63f2a9e4c5b111154f1e03493bca78b1f642c853c38c9a0ffc32253c1807611aa304c03b007e1192152c5390a7a18220c7c18b031e0a929dfc197032a0bfc45644cd8e661e7c3988507015a0e6438a84cd07e94afe39784f9257d137626e84df06094ef621280cc87bf0f7c00f53bb827628aa9dcc237048a3f629dbc23d1f8d4ed601a803908c90fce2fa839907b20fcc1fd53b3a49a1b328fbd1f7054d0f56082817302e204241ea53b1806e476a9d7c08701751e461bf839909de1e429d6c34302860c0a9d5c487092e0f429d4c22920494e9e29d8670820b04fc082816ea74b0a5432c86530d954e8e1a18170a7430414891539f89e647f28fbc23f07f5273636f89cc8fdf127c27b84270a221fbc3e084d10f1e16541f591f708bd4e761ff8440a737022c908539987b2066a9cbc2631dcd273e36d86e5139d271e4e586d9138d3a161bf8e84a72b1acc1815393828a0a5a9c8c0f901ee2a6a9c7c659052d4a060849280a71b027c73c408381ca128c09a8082a71719e433b8a388f2344bc98487910f0e1a441d9529f8a060e6494f53898f1211f2921c4f701f2490a9c3c13524a54e1629d85e488b713d41bf845a810703ec0419274a7070e6495a5381890e14629bec32f155d2f365e686db17a54dee9bd937f26fa3b3a9bfc21b044e3b529bec2211dcd4dee7578c8399063ab2853c21b0452089c85353798442088c8634c83843a3ad2558c03b1cb92a3e547833f066a2ac2547ca8f066e2eea548d37906620cf45484bc3a6f6320c64e833517854dee9bc8bd1065e2a5a9bcc339065a0cec55c5377865e3fba9bac0f70106494a9b9c6af0d994dc64e086d913894ad603492b4a6df13bc22f536d893e128c25089b0a6c703dc041535fa68a493264bcc9b0db2325a963d2c726ab46dc63e86df18f14d162ad9354a5eb1b9456e52c798ee31cc36c8c74a3b7159472c51b7a36e1b9436d8c7aa36f31cc36c8c76a26b03e408c512b86fe118a5bfc33d067e2efa5b5c6770cf232525adc6770cf2326a5a1c303228e0bfa544c00504291d4e1bf93088e8f10dc28d427d84fa1d1c3a9488b873a10d41e94889894e1fba078c0f116a11c6e18a935881e3259c5a480f102f627c438d912b111229ec92384fd11162dfc89c80f7026a128c07284f70cba47a453e935f16d529f607b92b90e621a4c8f69204911703dc25180e51702))) (q (q (ReplayFast.packedGroup 6 0x113c99b555584e6033aaa9c42d08623332aa8c27304ee2b82aa7c5b1079555361618c84aa971ddc3e952c9815a4b2423c83f6a6a702ac9a95325827a4c92aa4c06901a14f363998e550f3e1efc9e683f4aa8f107427885110f7e39543cc9544a5af13c496b52038a8a1adc90144c989921442aa2c3d9259b02b496653cf8e6639543cf87bf279d4c960559324aa871b3436585e30ce10e861d0849aa4eb0ce409a9274a5ab121496a5541861e2d22a9fc0e508bd54f60728c3eaa77002400d80e8aa730c3c9bc553796221b6c58b553584463f3a06ec0dd007603baa99c37f12411eee3dd8742aa6300ec0ce52dd8cba4b721c6c4c101ce0e32a97c22b07d554b60e38d9ca37b39548de552b832e065417f5529a0260e52a93c03b297554961889378aa470e6420883b48ac7158c2b091e0aa431e8439b815887070e0c37c42ef8b9e0bba819c5db2065498e93182e6aa3f013c00f551d86fe1fc2a8dc025031113162628152aa3314a43f35517a2b20342a77d4ef02b9545621680d2923704f448d551380b202da1c6c38d1c824ed43048040aa2303848d85303815a0f649818152aa1f09dc4f1550d81e6056aa85c7110f554f2603b93c8a55302b41ec92a8aa1309dc59655079c8204b2a82c563071d540e21b91eea9db12e4a7652a982be4aa4a7d54f7a9ee0faaa80c5d907c153fe20a912ea9fb09ac06754fb882a0fd2985c42507b24c2a700c4b11c010e7625c839d08660f32a7cc437172153de06787978e221e5aa7ac70901a153ce25893b524f953c621485dd07d553be8ac80ce8a0f141c1ec80ad082a4bcc0ac84730f021cbaa76c4330a2d53ae2ac85b4a9d30f643cc876d08e6468aa73c1b907421604206468d8a72150434694aaa9cb14c429c85b4a9c707e48b582029c6714e41bc853d06f638caa70cb010582307aa6fc08729bb013c05b54db85720ac4344829892c301ac4b054d9a0260e3aa6bc5610de9535601d91daa9a7021c05b54d181ba0a62299c5330a7e179293ec4b11c0249f417154cf836a017415a4393878639041c954cd8bba09d477853858a5e4e121f6c5cf042d0fa61f484c507d9532e2428487056d47d61e091f4a99302ac13680cea98f0b0c61254c5890a121c15a54c3809e01e2a60c9c506fe26d2701ce031fed362e2b48d8a9c073e140898e02a97f0ac415c81070531517e2b3945e855b03dc98b42ab855a0aac24d4481890213aaa5ec5610ac611aaa5dc56903411186285839d08c1116e2ed845aa78b1c3c065439b87364f12962d2c5040552e61999456a96f12148b852c5a58a01ea46ec0ab04c6033a46dc8db11ba007aa5ac05300f952ce204840d073a11129d3c52d274d52c6055815ca95f081c173438b89660e2a094ce41025152b60018005016d4bce1ec80ad02b24aa41fa44c7898e4bca845d03525e2422aa55c379089e126aa54cef508b239f2a53c52d0a6a16ea975c48525d552969e9819f0ad21b1aa51c19703260adaa05c48b08a24e0614c82b690b3013c016807c9083111c27a8780906b2104421801e900f20dc41a801e8767201c1d9485790ae216400f537f82e205cc26f9380a25713d4895537989f2054a92cc4a124b14ca6017940aa59f13bc96752f184364de2641d37f19052a4607d9328951f2a445475293895e4a4a389c4f325e11bee22586fa81b3112c06c437586ea1c4a1cdc375073546462bc9190a80303fca0053db80624f6aa50c09104214b4624f84ef25a1527607f949c85c712c417153fd897a4ff2946c4fd251948862599220a863040ca1843df881610241d183dea93f05f4941549d82ee448a230c44d08c1100e27580930805521e21383ed290e4cc2a4dc14302d94d4e034935291230cbc1998890a9331b6c4675497896213ec8f0501d908620fc22d883c9c67181c2064e1d83e2068270ac4e90d9917b62f685e911511f1e70a8e330f8e40740e98e1ca92b0ddc1bc84c107a144f69d5913ca83f507c76c549384fe16bc1005323a6461e8aa48c2211b9d523e13f836ea91b0664a0c822d282d522e17b84eaa913109422d509ba912426c1149082a913086c11190baa23f13041bb83790b62447a973c6b309d5246e19b92e69217103c9ab891b08261084485491b9236105c48454878f261f12834d0690dd21b8c4a35069920a1b6c48350339dca3c1410f8ed29c6738547199033038241a29abc37706f24d5aa41c4ef22624cc2a3cd47929061512a42c4c3089e0de434381030935520e36f88cea90303fc8e948839106056aa3fc5950f821f7aa3ec377285551ee25f931ca8f3230c2a254778dca230aa3ac8f906fe23f2a39c92d12320dfc49a5133886a44ca171c4fb08c90b8617184d305c14b662d092d88fe7128c3f9547181224d3aa37c00328db003404e546b807251862b1839496eb241c47f86db12092dc65b886df16e935ae6b5946118121b6460354618db61b7c6064d65842249b400294609a8b355c6a2822d1ac951a6045811e8f7b065c0ca83068317062c3de54678a6a0852a32c195042e14f400f5463806e24baa30c52d0341517e01c8394a8bb022c1084d918abe362e01b81a09b1336246c882291b15123e2478491092612048a4545b9a9a355c1138d448d4f1a9c39e54598dc62cbaa2bc13d24a51e462558790a8ab157c0fa9453806206826d3c1ef1b4d) (ReplayFast.packedGroup 6 0xebc22c83892a96164aaccc23f0bf54e8e0bd93a2a53f0e64257929f0efe1a5c3689208ab2f1a1c15a5595a35a04c401780eeab270d0418a818106d1558613f9186825704ac0b9554582f646faaa0c0ef025952f6300843ca56f04ec18794aea4fb017c0da457b8d961a7c350857b2499046607c82c30231390627d8e4124f94a162ac869e8f670dcc3d9518b861a5502233d4bd08d6119c25992b6963715f48c34ad78aaa2b5a4b0c96100ce2c6a4b0c961135d33ae1f283ad070d0e3e1e0838e99d312f428e4ad788b2151c8c58662841b2b5c67492850dca1b64675405d841a06dc02e849aa76f31f462386e918ed40465dc8bb7201b1b6c5d94f45a01a3f9c9db8f44a01b403412282571f7d403679e823f1e71402e805861b0c4a4042805d00d0c26402a044c099011205b2a70c00d000a01f2a0cc6db1455097e12f8b04a82f0034002807885175064a0b82251d590626327828a8053155c0148188a8ef153c0c447fb853e1feaa1ec32b0fe944d615e9134a41312b4904542789e2109c939536f81c24dba9f6c04f275d4f760be9214a5434a8489553bb8f32395409a954480930124037531f897e12ec22252d587ba1032694c00f002a02ea56bcad71a521b843758d2c9a5334a43718d2ea50b33a467786db19cd33a636e86e70dd234aa56bd56119d12b5656b8ad50db22b6282ec0db02913faea3b89389f7704d4942943c966b2cb45998b2f0dbe2cda596cb3516621b645964b358db61b9459a4fb5a806033a5adc20303f6014c0dc47ff9f763ed23fdc73f0e3e06ac292828a85c319dc33c8c2484bf2c1c36d8b0084bb3fcc7e682dd1fd504ae261812f0256013c017942682ab157c0d0401f82aa007c12e82e10db6097a170c01f02aa09741708b528e9f05dc1b642e182ee527412f86db236e30c460f833106da09fca5093df0ff6418212fd49d02ee30948db836d1772097c13f8b0684bf4f7461b425d82aa007ca4e91b704ba0d7c13f94a104be1d3c17087fb0db630945dc81a5160d1fee60f8bb3034a2c023a7c74f0db653823a7cc2505822c1a170d06d20ba089411093ec84bf4c7c5a9425d86320554052801f02ee52743fd85e704be30945dc87ff1f7e30dc2f380a506de0c24a508b59040e0974841874f053e1d8c17047ff9772098c5ac425f8cee1b6c6188bb30d5a0fec3fe87ff0ec61d4496a93bb16b6097a9ddc23306de0c249dd82e6a5ab09745adc20716a51fee00f91b702ee52741b787fb094e1b6c5dc8c3716b2081c518813b16b645548b5c09f1d252d6e27983090c92103c9f247fb86120c646188bb316b631dc3568a2b16a604ec10382e70ec61ff41fd85f518c602cc1088263013e3b3a0aac059003e05540bb80ff0a1a46dc5fd827f06da0dbc0b481b922d6192c32287fb025604bc8cc80732513114c22680ee8ff7143423f84c1087a0ff4094c6c52511007e0bb949d01fe47341a28141027e05cca6d819300b204a43fd801f2b2600bc09792d5097a0ad414c853706da06d413f91b6ab2705dc8e68141027e03fc1a28173293a536c02c819302521fec00f92eb024e0ad403982990a6e461a3fdc54100160a6407792eb056904a607f8177068a05cc8e6813f293a536c02c819309be12dc09487fb119e469c36d88c2825312dc0738128ab23194c14a53d1827a03ec1978160856713fc9e882b30d8d563e213842d189118862a48571076218842c855878a9a062c1c387770e814c8e027807b000a02ea7f1d5871fc529f625184f714fa4c8ca9f45d78bae085aac6c0330ace19ac1ca555b8d0a1a0c2a291ab2ab5172e2e785cb06090e8e2028409074602daac5c00d03695626025823d03513ed67d58fad03be3ed2ac3d5872b12089c78955899de2561e11682291dcd3f8e75e8eaf04563ad27ddcfbb03aa07447fa4fbb9fc607647ee4fb19f763dcc22c8fb0854f1a0415355858bae49b2966c7991caa4b32aa4c3d9082a02bc0cd94c1a47a48a24ddd4c11375134e06d80e888f310b4aa443f9884e4b7c548415f82be057423c847b09a2134c1fc920b07f513263df84c88c2b0f6420a80ad09f204d40ac95210e5e1ccc3c7870f0c29560e1d78386aaa7554c665842f19cd560627f866b23d117662ec8214a6eb03949ba54cf856214dc34494ceaaff03943fa557d86320572a51c1030d0e528aabdc5ad24dd55e63758cc08993057c0ae847109914b263cc8e5525914f3e39993cf0f3e11bc1fb536f893e4dba32dc6890cb544ae250912aa44748949114d4f895e353a9eac44d27a94c4e27f9312899b106c26643f388220fca1dcc4a1077144ee251913aa3e7128c8f951b9882246e28b8d1710d494f3625293cc88ef11dc1fd53cd885a02b49e65577896a19ac900517b890645eaabacb7325722e8a5fec0ad01562ff2ab9c581232d55c620e943baade50eaa90c0ad2a42066a9e6c39927991a8e2d186a2aadf1074aac556d8b5a1a7aab5c6850d492c6e0348b1aaad3167c352556788a6114414b5565864e0cac5dc5519aa32197aab1cc470dbe310aab0ccf10dbe33b2aafc2bf0fc927364e689d0823b019c15f811caabb004c00c8379016e101aaadc5a30d3d55663cc8e55015a49ae0af815d08f249aaaabc0f702bd4eae03b93aaa9fb0b244d145a5815653f22cdc5a50b354eae26093ab0259166e2cd8544a66f)) (q (ReplayFast.packedGroup 6 0xe6c23e4621808e154c1b985930b2218842ee95830f661dd43be86750e7e1bcc38381ab00de03e414482c3019e0a8c3ac870c8aa3010c10f822522d6176caf195e51fbe00dc2a881bb03e207cc0f28dfd1ffe3f0c0c582491a6e3cfa0c5c571075e009c2a9958703161774a1c45518bb645ac38095e2805700ac56b451f8d2a154c01381e30aa20e1c2ee865f0fd2147a2a8c6470ef1010e7e68551008645ac7d48623033a067c01d80310abe3dd46fb913d1faa078c089895c8e034624af24623837615447e9855300860e9c8b58fa90bb615ac381959f27b607947ed8fd51bee3ef434a85710b26152c74987d31eea00dc311456b8bb64d2a2a8d16b239e3ea2189c70100dd035606a87fa808745ac7d483130bb645ac7d49589008615ac0dd81f31faa15240f28fbd0ae237dc1d78fcd0e063f6c2a886950076164c7498ff58fa6188e3bb95ea8ad7010c8b58fa90ad6567c7ea456ba2d63ea4a9895891bee45ac7d491691fa60ebc2a8cf751bee3f3409381131329010e8b58fa90bb64c7401b819d22d63ea42ed931d006e3f2c72e8fdb0aa256246fb81bb0086444c2af856b1faa3f4c1d786232bd61dec3ec8ff50a3d57ae01383af07121154af4c0ef002a464a021d16b1f5256246fb8f7500860c4e6f88fd28087008c0dd916b1f52176c98e803706261df43838fcd0226010c1d78fd50a8f157c37b4313804645ac7d485db263a00dc72e8fdb0aa2151c1d783131fa956268b58fa90bb600c4a2a8fd50a9257ac7e5931d0c4639747ed95ed0376079c7de8fcd0ae21a542c787d10e7e5624af455ed80620672af5d16b27b63ea28b5c22322d5010e03780432bd334dc79d4fad9f5a088c7e64703a30a2ac42b48e5d0dee008401f8031037639e498e8ea51d3e372cacf81e50aa63a8c7488e99075e15c4023811300de1c0c38395e78eee1ee41c385dd0b21579674d8e93044a3a92af1cfa91f6e08947d75535abc608b4a9a55e39fae088480054af8c7a4632a2cc5712b6138760188e1ca2231a9ca8d4ff9a222164a7fac6951f993aa67548ff90d2e403a754c6930d223fd2191c09f278252bc9a583230d823aa2191c09f27825784a5794590062372c01f8e9f269615948898e7908b24f4c0dd832304ea03247508c6d0c6218ec7538ea30ade1a442a543238cba1b1419155e19d26086c74754af9d3608747495459a3b64d2a9e0c09f1d294d2e04f931d9d2a3a9410f8e92a54f02b409a8273019e1316384870b259a46a4262430b861652ba935c4b908664d2c97b47cf8f361cbc93545f3a8b22cda271c4bf254d0c6e25f8687263902d618d8c41068a04140858173016a31cc63b91c30db231d4acb868722da0ae41b684619c621a7a18dc0b5020331cc3708c76816b2ecc05a83ef0216470c080826b18820d140b981052336536c02c80ba820331dc05a85f52a92316205ac0b518c5019603287ce816b31dc8e18c3102022ecc19a80b5068a2d4ca5093df1fa102d60808c4118ee02d408588bf118628ac36e8c750d0e138c4ce831b18d619ac25a84610d3a48942d1924d2ba5138e3438131235a4b948e28d78820331dc085850d02da05cc27184e7068a4a6462086dd18ea1a1c2f9899d026246b426192e5020235e22f9ca2b021e0c6c635916f285600f42694323807e4f0218dc10f08aa03b40728c41238630c418d813b01ca128c18691b109ee477439287a708c6155439087f90ec222f44608319176631dc35695c10dba0b9c17285c70c9e197c3f385290be619fc1fd431b9efe0c6c5d9408386460af404155df89ee039418e830d0fe95776034841b0199058607d8681067a058237dc39908360fda293c3730aaa0e1c3ba87790e8a197c293864f0df61bcaaedc6e30dba31d2aecc6db1889575e13180d2abab039423155d389fe45bc335942b0d8e00f498855d189ee54faae7c4fb09624de439291ed022e038472094f31ba94c6e9dd87092635448e0bd9123090e57220a7c4f701ca053aae6c5b314f1572e25c95c982f6469a8fad4971c0200f427d84b123ea145aae3c5f507f5571620791eeab8713e4a7f55c18a0a13dc223813b24a21ab49ae55bf89fe13aa976c4bd09fa145c335942b22de039c8fad1f50d3d40261d3837f084a3a849769008ab7b09c459e55bb815652c619f815c828b0bfc1828145285d1696a5891590b494c0e09a8415260556e69dd8720a25f0f64982912eab6f4c9421392dea9630c9ca58551580d25452adac47904c20dba585c3350bea1ab41fd4a79897e0f4a539ca7306660cd453c4a7394e60cfc5854197832e064c15855b384aa1b5457955838a9a560aad8c1a92222163aa60c3d929820fd2ad7c421266156b6ab384ea80db0b14072806d254156ae8b285cf222e085aad4caa106fe2a9aad3c4510531058626681609c6f09ac60643bd812602ea080c1011c6d01561de80550749546e2ab951aab4b13f428b527f8d0e4b928f9c4251bb519ce1cc8503095a111c07284f723e6045c32e87170e3a1eb43c4867324fe48fa90ac44724a21cac3bf4e6189fa48522dcc5b90b6e1a1c73052f1ab4a429c9789084ab4b40b4827821f204515ee25a84ff0af5568e0eb81cb202d568683b81bf2095567e0f99114ab3b10941dcc37f0771566e30092f6a37b11c48de872099d305e4674554b82ca02f22a5c0230a96) (ReplayFast.packedGroup 6 0x1fa222bc42b069e46fc9fe818d01e110ae5a984cb14f627c42158a0109862d4c5a58b5908ae2d4443d887d16ce4cc490d8b470f820c2409d91a926f22d3253dcb5916a61b7c5aa8b530dc62d24500866b0cba10ac5a88a7b01fe05dc8e980e116964b3a53dcb67168e29ec4f88b53093e13cc5a695b716712d9e5a989f10dc62d24215949d14f62d2c59c813526624744add4b4b881e28045a9842b16764cea59fc0ff15151c4e09a87132342056a59dc4c3238a16b424a869f079656341e94a01a6422d4a4f9c3c7088925ae248848b228213ac32183dd041610f24b4c103056e0d0471e4965820635cc09744c9815a4f34ab784c88b331a142cc86a491031c449de420b8932448403b820b227d1ece13f92e5256616bc3428ab116b5151e07c955e88572d4c917834f085603c422b8b52831b13fc226942b0cd645bc34f919f06ee157401e953b09221a1434184d30a8a49340c6445796b221ec43e93210dbe2d945aa442b96a6259c5ac84a908ae0c54184842b0dbe2d5499087b3057e2d1c43d887d13e22b845b2813b0b5e151c98c8b508f671b7c5aa887b10fa27c45b280ed0a8e3dea22bc45716a6132e5ac86df16a9115e1b7842b04fe259c59c8ae100ce2b840d282bf053a37ec6b78fc088572d145a9842b14f60d3c1a2810b099603c443f810506da05cca6d8e3100b21c0c0da827f08ae565c8b6869e8e0714dc345867b85320ad2265d577264111f601792aa88572d4c23e8b5908561b6c2658b57069e55dc8e380f112e62dec43f8b6d027a4ae4397873323521c3c33d8b3f015656d233dc30913f613cc2a381508997115cabb8b970dbe2e52215c34f08aa03c443f84cb08ae2dc433d842b06122d6427786df066e1eca33dc97b0dbe25da215c369063221fc5b8813d01ee515c441872f0b2a19ec32e9201097e10ac36f8b7d08422e12215c42b174119ee277849f2a7e4cac4ff44cb869e1154078887f09de127c440867b12ca0dbc9a189690cba132c277849f29721cbc2ca953f0e0525a6364863d170e3aa4adb8b7292cb0d3c22a80f109de0c2450080ed13fa04d40a88f7b0fe61c843498e552ae922068e3834f08aa03c443f84ef110225944b5896d265e4c92440c4ef16722d1c5a5842d0fc521fe18a834106d111f65b4847d10fe22044b486df01ee30845b28b63167627cc07280ab1f752d9627f84b50cd647fa56bc37f13ed27f607289f087f313c41fc497989e604d496f923292eb0af407c87fba4a2476490247e984da53ba3d9d57f13fd1df6ad18e168ef711c42884779a0c63d5412490848eef0dfc8dc4391807a0e423bad2c3241a13ec0784743826a128c9ba47418a8e27c208ec0f902391c1ea15866b09fe404c94b4703940227f2379c1b317f606c429c800307a91a5600c801d02924cda33ec43525ed11f623e8b648cf725e44ba462380d6188a33acb890db22e12339cb810db22df2323c4272629188e27a959c8c434f4c8c286c88b8305ec53d45939402280c4fe86d9248e27fa08dd1b5023516460bd91c28ad713dcabf455193fe2e145c6854b89f24c0a2a3c0e516a114a603486728a4b1b9c3708ba28a3f2e7c36e8ba089974d1c5b9447d96ce1b6c5b4445788ae2e8c5cd86df173d115e22b86e51739115e5cc86db17410f8e0bf9282874704d42d2439b84d602bc1cc94c0871313c4288438784d60a262fa9548841312ec922418da2fe1b1a0c5c417266103662e493fe811f05a404783a3017901be5ee8c070dc6303a010d16b0042132a024c6e3134501162b881cd00960924ad840218042473c04f8e9e8047044c011806e804345ac2658021008a027c75140458bb6151cacf931c808712dc8f04021a2d6132c01083af0bb64d2c9ed809f1b950086021821f22d600840228fab23123a52022c0210aa2010c06c8045231206749ed819f0006372c29581b51d22073c0c54045a31201240228e9c8093091c127824d1d223a9c8588e64808b0d7c1404021808645ac0228021004e132c02483e30ae206ec2a981f11cba37ec1448e0522b61a547fc40498376154c10f8fab1bf239740f382091fd23efc7ee86950ae23fe48ad40458086087c8b580450a4a15c40c68fab1d2a3efc01b81e71cba3f740248df8831b01142b8852522d60f8c06c81e51f823a4401b8e5d0a3e3f2206cd16b0995012628f8fe8808b06ec2a98043043e45ac1cd80451f563a541048037051239747ee8fe90d2a152c2c98ff51eed01161cd80d9008a079474880e31e7101168b5839b01b20f8c0dd85530086170410f818d1d1e3cdc7d380591f5a4ebc02283870ef61f6434b8592808b0fbc7478f37010e36146c3855306e60f942ee91931f6616447b983ff0fa21f4c3ec81131f721ed429487770e0a01242fb838900de033c33d8457008a1eb4384439b83760e6c021916b22b615ac23e81e50997027c747447d813e3a421f1c3e31bea07946f943e383d607c47d3439b8aa61d04af3874281b306ec06c818b0086087c8b5839a84133eac74a8f3d006234da06cc1bb0086170410f818d22d60824124824b048e03641cdc289278207c4747942d1e6d0a266f98dcb1bc6038e01b8d3681b3154c1b980470c421f443e987d90e7e14a437987770e0a06ac2248ceb2b060e2403780f9051219f42ee83e30946038c06787090e1e1e6406c819b0996)))) (q (q (q (ReplayFast.packedGroup 6 0x3bc007813f00fa05b46948949886a2cea443c0e1290203848b7897d110b03945d8484d8f3a0d0c44a88930e0e2f2c42680e101ca52044bf484d912a224c3838bcb0fff1fbc5e3479d86862e9c5028343068a1ffca408309174a1e744be47ff8ffe20560c680ec8fff03fc261812f005e0384279835f061220543e087df175601dc2d68ae3033a1ffa40ac13b09e64d6a409c5af0c891c1e25a87068fef1b7c5da479d89521fa40c68bb9174e2ec409d80e523621b7c32e879d17691fa65dc86db176d1e76959818d0f0b03b45d88ae301ca0afc7bd4783803a03ba3bacc050db6300a33ace0d038e405a339cb43042a14ec14b461583f2446c10145c18cba1b1a2c9d5d12baa1554a8c455181ca2dca292c6870855147e34392e288af1a2414882b4885712ec9714359882a4c6a163c78d07d5044621582c702222d6436e8b4927fa0d643ba89f5022210ac1638b590dba2d249fe83590eea115c9418b7b12da039428cc09f01da39e222bc42b058e2d6436e8b4927fa04441ac877512da13f45b68b770db2115c2a8851913e90d6621584fd02220b1c5ac86d90dba2d249fe8b6d08ae1a3c339897723ca0d642c985510a3303dc21944ab81ee1852088c2c70a321b74501842b058e1a3c28c85250a3e044436e8b912a062e5c25582c901ca01a49508b888a3310ac27e84ab021e0b1c5b685190db22d6228cc111169e10ac21b8b5489570444163842b09fa14644bd84ab0dba2db228cc2c70d1e10ac25e93dd0a2e2d2429286dd29f2147a255c2c7085625ec4b886d9086e25da1dac069095603dc95886970f3904461cc82c70956044428c841b00d20ed43c18799167202bc1fb83f50bea0f645c445518b8210aa28cc55102220b1c255842b0a32038433a84bd0fd2280c27c95c323721e340308799025a4c2c59f46758aa2027c1ec811107320b1c255842b12f6252436e86d909f2570c5a4897723721e34035879915c24c2ca7d827f0b82030c74a4519858e10ac28c867525061e144bd89530dba05ec5a4478588564a0c163949f02f22d2436e8a8a8ceb106c2a8811107320b1c25587850fd219d45cb47e9858e10ac36e93fd1691118e23187a92b851e1620d855102220e6416384ab12e619d692c86912611146608885190cea15462a8896e8ceb4c2c3cd878f0b2a570c89589fa8a33106c28c8a0312f604d45a585508a3310ac94191ef09f6106c08882c70dba14645a4930b27ba1e6c951894882230b1c215837d02224a0c27d91ef05c6103c070867516b21b745a493dd0b821e145b389488f0b10ac0889283058e2d6436e8b490b820df417180e123de103c25593828ceb10ac1be811105c603848f79283171214662a8840f07320b1c255842b0dba2d240bd896f256a2a02088c51902222b5c4fd4519858e10ac25e855106fe2e5c36e84fd0a31154621582c70aa205f43a08b488aa33984215411182224a1c4b941118732140c163842b0aa22e5c44388850dba19dc5a480f109fa146c04f8b83081e01a46a78d3f1d324c6c6e5929f16c62a143fb8111005e39e22a8c37f00d20b1c2a8840f0cea03c43a0c6dd18bd19d693d842a8aa30b1c239c0e509ee12ac239923f0d2e1a4408a91b52a7d11ce3c2878b0b2a1b448ea43598cea0b1e1ac8b57085612ec23992312b921d042a882c70ea719ac8fa42c7969210ac9468437081e0e443a98ae1058e0b144fb89f513f6019c4fe92a08ea710ac25d8391256616bc32e86a50d0e2d745b08b5f16c612b43a9474188564a3421b840f09fa12ec1c8896f12da2054409897116ca47fc4b9865d0fd1154621584bb2b922d2415e8473013e48c494685510cd603b43a08e7e8aa310ac1c8869f2566190457080812aa2019c715447388562d642398b490dc248c427e928d13fe0b1c426924f0aa12136335942b0d3e0f048c0455188e62d24215809f24622ce4142826b01da39f2239d54508550d665ab8b5906b211cc5c28a868a332d24215851927ba03c2239c359085612ec1c88a7f1502213c426928d09fa47fc5b2840f086e197454287e915050d661ac8b4c88af10ac22b8b6886b30d64087842b237e063453c4457a41a10dc5bc443389f204d428283d9082a4bcc98b952108e61cbc369878086b32d642158359072227e420784330aa2115a5b3c135169756e491d45518dc20cac5c69559015a1c245a5855094f305fc1a780f0872312ec90684390b5a471427d869f092a29e21acc42b072225b44fa84f913f2103c5ca8b7d086e2de405693bb26061c2491493fd06b22d224fcd28d08550e462128b81013e27e409a8b9516aa0e445b38b48872310ac1a78b9902fa527c93c83911d3e10dc1bf8b8a973310ac4b8843723de03c493c4b9596b22e16370845693f32d6421589f912922e140be8b490dc227fc5c3c43725192e168df842a97034c2c3d087371702115e22b8b48970302b45ac832b02be17d459c4b73895a47ea3a1c4f701ca0caca1e83570e851e76056841b073203dc3ce920886030c04904439187224a3c09346098c1239725b8c65d22712db621591ef01e2146a5b4c42b16fa53b45c64b678b4a2ce25a8c4f9026a1c8c88e4b4b86b248a253dc74306ae15aa53cc3cb14f2159c99c43b389420dfc20883990765280615e924290fb0394034912b2a16034a3f4c37f09424c22265c1350156) (ReplayFast.packedGroup 6 0x27fc1ed95c910c10f6e45c806301e622cc1ed83f707b2002c4ff801d01d6142416885030032111c27a91bf02f620b404d813b01ca105491d8e870e4214543b686a90d290fde25d95c9101d0f6e03180f3116612ecae4885e80c722e403184fd06ee50ac09e81570a120b4434a86a9063a0d2450784f903150d2609e84f503150c761ec813d0a06208c545882a831703dc2834063a51a103c27e8377285604f40ab85090d1e0b4445c85030016007400c80131042247407b844709464c5c34a883f0e5e1cc435484f7227203942ca91ed0f0257549c1811707b6009c03141618e6e2004399879f0bd20cdc23b83f681e703cc40b8161031614244fb878911720ddc005801d0032004ca42942b100e235c18684f7260623520b0c8b913ee1e240c5829d027a0d3c16883770016007400c8013150250ac1a4831d015a248c541891d125a24242508160863b142416884fd0026006405c801d02920c7445c844f0a7218448a280ad0bda3daa540c13d05a22a0456b86e107b2140c88e872f0a1213f434a86a9108229fa56bc847058a0c3427b93029503142409e82d1223a2a043548a8789fa1a52540ca83027a1cbc3998a810f3e4c2a0c5c9f70f12062c45c8a87127e29e435683d9027a140c545c8410e5e246a543c18b124127f6a3c893893ef062c07988b913ee27f448588c2950b140c1ec84f926f2026c3908d3f0ed927f64128827150627fc4068821103e208c186813b26f20dfc39387932b8527de07989f70dc220aa4fbc53d0a82150c29c853128f2242e0bc91be8f13062c45c88650f12219c370886c8f130ddc541885f10ba20b427c830d0276054c39387932b860dfc3a1d42b10c1062e37188ce81e722e43a187890a1a062c079847101f2280c48588d9131627f425f8931121e13dca99845c92171d0c45c8789140615042a185310a7a14e4a3c86e314fe49448d487c12662242c4a2418b831651f445d42c586ee50ac499418b8a82150c298853d0a7222e43a1878928f2128c4fb898b097e280c186813b0fe6494407284f70ff6197439291a908ba0b148f687c10d3e045c54285af1272062c4884a8590ee21d41d6933094072114371884a93ef15042a185310a7a14e445c87430f1251e45018833061a04ec3f987fb0cba0af416292b310dd1e2608784bb131627fc3c48a85150e27dc501c847140630824fbc50f0dc2212c50189f6950f24cc3708934950b12ec4c5850f01f2308437089f68f13043c4ff84bb13162a0c38e8789121a25d44694789950a03e415e8788950b235c3ce88d48f1304ec186800b003a006400987fb123a4de48ec92088e3b002c00e80190026201c41a883f107a03e415e84a3241201a41bf871d0f12548a541c43926ad1d0e3a18a8314fe577c425438988260e22541c86d0e87043c1a786e30e8608244324743821e0d3c10486e3108a1d0c53c4a818a060ddc484942b07b221044864a7f86ee50ac49a4a7986ee29e24fbc93f11be042c4fb4a79a85624c2507c3770016007400c8013285620d2506c0690ffd280e15e87fa93ff0ddc005801d01d20b8a4fbc68713ed27e635989f893fb12d434394aa93f701a46ec49f98a1a050c99b49f78a1212eca554783a8fa002c3c149f5aa6a578a4c5c6870a1a042ca5549858a82150c298853d0a7251e24c1c135257e4c324c0c42118bd25fe09a84f306da0dbc18c83090e46494a4bdd187057125de774821b1dad25ce7598ed304463c124b8cfb50a2125be18781529297137c70a45ff8d66252a2fed40308f1148e2fe85230bfd25b656f8d170a9634824a9d35f0d99252e90b86cc912b3d7c7a581d71bd51a4644a86910d263c0a44acf2d0d2e3c22449c5e10509221e8bc80d28a4f0d9c1b7816529b9046e08d888502f61fdc5d9406380c6149a3fbc7f71771221608d8bb517721b7c5d98785a58222143c2811b17d21b645f648858f0a46fcae58bea8f0b221c442878517ee4ff44c6879d1435221e44287850236221c9fe898917e61e7450b48878f0a22148df93fd0db2262c5fa879d14312216941811b1802301436c91bf18051e161a18bd302362f3c8d384bb0db22f4208dc343068a1e140bd92c325061fc45dd8bc5178e2f2c442897f01f201a444384bb17a20b0c08d4887978e4a0c5e584f525862f141bf84a10a3a10dc8dc8bc8910b2f1c9418bcb09ea4b0c5e2837f094203fc67484bd086e04bc5e480612371046e44284a1023644aa442c0e5141121365068a0f06fe284a3f8c78527fa1fc240acee51d66086c76947ff87320dfc1ec952323660fd23f8c78502f64a0c9618345237e572427e8747093a146c20787f1131a252c4c08983130e261428286ad027613d41bf8447225d1fc63f88a191436281c5068a0f14264e2c508850501f201a41bf844707324e24a9147f18fe22efc6028c0316d62f9c5fc80f90a0a0b0c0348d8d253d1fc609d87f117d62ef45f68be517c64aec28286ad07b2210438c47f181ca01a4a8e8bf508e62fba3cec13b095a0dfc07287f08f0b2ecc3c2836102ee0d0c3ce87e902ee25f45028177031a221409d84a926d62eb23cec895112628244bf8bcd17a22d945e580e50ffd1e168088bb30f0a2812383d47d0e0d1e163ce8953110e2134a478345031a20544be8f7d0f0a0c3c5a24953a91e03fc261812f29020dbc01793490cd6)) (q (ReplayFast.packedGroup 6 0xf6c25284c10016006404d88b907b2019403185030a82113c00e83790026129c27883890f7e1f048d4829b105a14341558115026621041a4883485571ab4425429b85a204ec9bc8d411a7e0b643b68e9705aa0a6c1558e9c87b722e418e806502ee0f6c4168865094e0e243e091a926f20c3c42744a5863a019445c8019002610f425281770172154c42e88650f220d2443045538016006404d8415015a39ca252c31d087a22e400c80130aa6129422a831d087a17c4804885c8be322e4032831d087a002c00c809b002603fc05d841502e622140578e72894b0c7421e84a511720064009855382ae02e420a8f42894b22e418e843d0692002c00c809b1262104c7504349863a22e41bb84b709fe119407083cd082a0d221e6c06500c6143407f868d068a1e221a4c3db105a2224432431d80ca4ff418e4115a39a045218ec31d00ca22e428183cd069220344078821103e04ec27c817b07b220ac94186ad1046111c1bf87b286930f34005801901360c7403288b90692112c0bd882d10ba1e744ff88608897002c009807b06ee007400c928301d6112c41e883506fe01a46ff444b889246ec486444981ca39e21a4c83f10be24240bd806908364a0c239891e863b142416888b902ae0f344ff8a870d520c742248349108624340348358889320fc4968a7d123d0fd600c809a863b0c7441040a9815e2142032c3f500ca02a42258448879b0ddc0058379002612e43c08439079911b636e893e88971b743749247127d112605483f5082f1b74373894487eb018c29e85410a7214c446440e989660ddc005801d09fe03a42324371930a25043748938822b03fc34640658152018c45c8115082e0194164c8490dba212a053c37f08b901962368065094a13e409d830d06ee4de498187270f261b74ae1886d28e60b8c25880e1014e472441540a7859201a492b40658016006404d813b061a0e64281837706e2004c4058929128e0f6420884f926f24c0c356872110d22a143cc876d29d205e41fa84490896358c6ae85f10bde01ec41480a70aa6019469844a58dba24b2236c5db02760c342368741125111b61ec841109f24abc9bc44178152018c48b86dd12310fde1fb8810822b02a403188b9022a0c8637488c2822b24ec48b84a5082e2124186813b09e64f92054c06311720ddc00585390a62004c48280a910e6201c3e788f500fa16ec2c6806b0642396c3c587870da21f0c08a88ff08da1f7a08ac37728ea4a0c171817901c220741658114879b01e41e647cf80c61f3c834924711fd201e42d813d00c6241445c880711fe129caa388f8900f02a443988b9107623e41ac806b11ea491c3e747f185c62ac4a4b40a981521f3e4818063070724141c0c6d9120d02a603188b9120e2dd441d813b0d5a1e0447a839910762024281837706e2002c00c88f901360f6420a84f90f9e0b8c070923b0e421e64a74876d07ea17c42f784490896357405380a907020e0a3e7c8f909f20f6428188fd28ea111c3d9d3052b851e061bb8379097210e4aa7446d89e620ea1fbc06900ce21d2156c0af1131058609d84f3233a0c3c89840f3815a1ab420f816080c7018c46180f3102e22e403183f7083a0ddca1588bb24e61f048d488330276039491d88b6836f04f415640f381e606dc0bb878329011066a1580ee836f06dc031846d0026006405c88b910aa03ec20c83db0f02211420e8883141d1e0642a80ad0016006404c8111061e39c233dd479108d132629e85410a8614e4298947910cd123e088828ba91a0a2a236c46d00320074168814901e606dc20c837700160dec227801d003250ac36186bb01de0264275849323a60d84247446d803203cc168801d036e0ddc005853d0a621064913942b042e026472c80ef23a60d841b28111088725dc75b4419865e0cc443640f381e622ca0dbc4c300c603cc45c8019002606dc46894851316216c05c81851ad106de261806305a222e429e80190a72004c0db846d09925214343898b25ca02e410b860f0f02110c33d841d08311e0603b85b3292919ee6e38d751b4a17b41288a94899314f42a085430a7214c446c890b1172107418c800b003a0064009911f11a6132442b81770f665202236c1b700c60b4445c800b003a0064009846d11b2107433d911f0f12237c4698857066e132233dc06305a22474236c541003a19ea0dbc2d10a82007423687890cf614e4009886f036e1e023c4c019002605dc07f80bb02e51e0603188d91172002c00e8019002602e442b8891015a10747ae8f4f2ade072c0e294f488db1e244b2886f00c6236418c88b90016007400c801311be1ab446a846d10ae1fc405782692456201a236c4f107b21074281813d015a1f3caa3846d0f012596261800b0a72004c0818687238e480403e81b512d204b23c4c06305a21e2248ec53d0a82150c29c853112151e2629e85410a8614e42988789121751e461047898a82007429c801302061a1c0da93808e874b7c986467b82061a1c33d450786ee1d0a277d0392166086c84844d589861a1c8d6896512d248021fbc3f7108a13dc53c43f789e613bc50743db827a04ec416406381e622e403183db07ee242c42d43f78a12521446882d10a060ddc0ab813d015a4f4439b942b09fa20ec34a88fd0d52111c27b84d507b223e21edd3fd00c712ec07980631166) (ReplayFast.packedGroup 6 0xc840ae82a5081e02c408842a589fa146cad284bd02fd0576923883f107a0a9409980ad26161e8439b815d0656212a190c32100c90e06370884a85370a6c20b806485370a6c03282ad8702240a14dc06505361b6c032829b0dca251214dc473062a1acc03182ad053624fc27e93fd10961b2c4ff882b0cba44e449a42ad927213f49fe86cb13fe209c423865d227224ca14dc6d900c9045636d88a880c7018c42a82ad022a0f6c476846d11c605ec27e91e50016206c00c829b11cd11b603183db00ca1b7447943db855a230c1ed8854822b215428680650d1e03fc08a846d097a4954346446d90aa0454a4e82ad00ca11b447f411590aa0ab403188ed00c623cc03281150dba238a08ac50d097a05e4347811509be4f72156c2ad10a90b6627f89f8855b0194347906900ca1b6c03188f300ca1b6ca4e884b105627e418a892d09fe4fe449a40a9a7fa27fa032c0a910aa01942528907094a0b6415688cb10964ff427e91e914fe2dc441544a5855a13f425245078a7a006410a83048993105420d8908894b019425282ad119612ec28b840f0a0e23f416c8509015222e405682a5041204cca4288d101f6132447c4507a8fa232a252c2ad11724f744ff84a5104603dc4218433123d129646582ad0976145c20793dd1172129440684a3015a20fc28385e9108e2a0c506883c8a0f22e41ec80f7055a0b64a908133054913261ec850302b21cbc39988410f3e1b4c9cc44a589ee0ab446593dd0976145c20782d9117202b425283d927764c0c384878d019e0fac1158110894b2084996913885b3019415685090152018c45c88e3107204d49fe881b13fe23ac27b84fd0d2a1aa40c588e680cb232c156806501521424a4282c5869e0822152c50906f6113c27e92e680cb232c15688b90016007400c801300ca0a9446d86e111bd0a9646f88d51506234c19580ad26161e8439b8837018304d40ae40b186224a9a032c88f117202c41a780130a72006405480c1117214f4307834b00ca233a054c0a911720a94162893f12420e1c45142d580423f92162c2a51196018c45c82d5094a233c0bc89ff06ee002c00c82c51036209c4118a830136208440f841506fe0b6479042c593fe12ec4c584c9058a211a264c4bb1316002c00e89ff01d60ddc00c84c91842235c54180e50136235474288d2899313241ed88ee899303e415e868113fe140c005801900262a0c04d807b0992479c48644c981f20af43408503088e128c90287170f5a0e641ed88e4894b0a9403186e111e60f6e27e89f885ab46fc46542c595061c72152c8cb058a12ecae4806311c612941ed881d05aa002c00e8019002620ec4ff88fd01d6039405d82a4894b22e416a8903083e018c471800b003a00640bc881d13fe03ac41d88fd01ca026c16c8e8685ab0ddc005801900262a0c04d82d511ea12940bc881d13fe01ec03494751bb112961bb928328ea3a7a16ac17b2382002c00c809b1506018c1bb82d511ce239498388ea85ab006400980bb01d10b1605488ff0152018c4768343293a002c29e85410a86006429c853101320b1494e89fd093202a446588b9238a243c20d82d4858b006400980ba855b230c054c8cb055a0b1400980190172143c45c837706f2129421e84bf0b5a0f4403080a9083a132442f850709e2127c2a9851089930ddca15841d0992162e99885538f921c4406644c9941e0d6448f44a586ee10749ab84a5015a3dbc1bb942b28e6104c44f889d06fe226a252c3770016006442f850710ba0dfc04d8f20858b143c2208013003202e445c853d0a72181416280ad09910b1620e850f0a7a15042a185390a623dc4a3c8867058a2512156c541003a0064009847302860ab41a186b3062a0c0c05d9219052d0ab646588b9083a143c1bb800b06f2006425288f909e250ac47e809b1076127c28887c10f921e3c38895c328ea23d425f85530b5a0f4403082ad0199154e48388b90a7a14e42208605120617a479444a59172143c29e8539094a110430286e30016006404d841d128a17b479444a591960ddca1588b9083a0de43718a7f125a212c99887c10f921e3c38895c328e612fc2d683d100c2034c13588a888e7018c45743db81fe006400983da889712fc1e84413816217d419f93cf02bd0b162f4841d0daa50ec16240a9815a02a21edc0bb29350f362d7925e854b22e479982a5015e3e1c45485e911490e2624c92e48693039489a431d81ee04d499942d98a2a27e214dc09b089503a60a193a280cb17d419d8f6a80c7018c46580e900ca143c29e85410a8614e42989479036f1b6c4a2406581d2019403188b905364ff40db8827108e0ddc005801d13fe13f40758933128a29f4433817b0a36479420794e5122203947c08f83075e11ca0dbc6d9109627fc36c800b003a03ac27e882b126a03940db91e529ca24642c58f82836f0394257817b10da44e40db869326c50a6e7f580e9863a52644909499063a211409d829b104a22e4281800b00320f6427c841501360b54074893f12621ab4223935d029d0b56412800b002601ec21e890f00d2376a155c413107d0a6e18e82ab05362482155c29b0db624b214dc31d1172006400984a5223e0a6c0ab813d01720aac2539546855704f4005801901360f6443b8415015a4b34384872d1cdd0a6e25284c1063a0a6c1e688648537))) (q (q (ReplayFast.packedGroup 6 0x2a0e85c90f10222087c77f945d212d1a5615881ad032e0d3c33595970d0e121c249810302161a9407886950b5e46ac4ea8a82952b42e48788229207d275619a833713a92a0e5028a2d040e2a0c9f0430186c22a545178361056228c418a8a1f06021b6c36c86930d2e28ac51693fd02f6491c4a689d714460b2c19b806913ca395c0f7910a86031b6c36c8a2b145a4ff40bd9247129a275c51192b901ee0c0256bc1e922292a5691395969523086c10f8ef705ba4fa2545c37f08424b42543c8d70cad0a5614a82930a76005410b4241a2ca0844a50926d27b202549d38241150b113427542ed85da13aa541d165294217541088241002a02548b684eb091a565a540c6db13bd29fe7c486c11f0929ce06480c31ce529c678d82291d6d29b65368fb704363f5c8b98ea494db00848b984728e3b03dc254871c941f013c05e80bb02825004a0b4a0d82860c124ffc6df184127f636d8b28816702cc89649f78a6e458248ec2ff271e0c12032cff3123a0192381c105021605cc0ae8703230d233e5398ae68f8b29c44678ae48f131e24987412b82ee03fc09592708caf0a54ac8865724711dee384870f1caa1f143bd8158936321bc7784875902a4f4c43a43e78e521e541f39378931702ac0578aa4930b08542ec926d028e13aa4bbd2d90d3d25a6a4b914f1c01259689b912a928f013c1ff893492830a8414f90b4926b024405d49318a5651420b5c0211d49015e02b816a9243157c0f985b6923f0b0c15a8c1e921f4fbc4878a9a923b0a7c7e2491992fa2b8c15f8ba4922f34dc00193ae921f0cbc1998ba4921b001494d455d8aba156c8f045fd8bfa2412485c00700f9242619984ca920b13cc3ef48f3815a2eba477c04b0ae208f4ad848e78d4a423c25d818291cb0924128907c91bf4dec08848dba5e2044246cc4532b4d235e261920091ab05940c248d38916123415a48cf95e60cf4536438f8aba0e3a464c35b13cd22ee14f8c2088a30654228844f0b9e48da1e9c48b091a1f2c15a82e927b100ce226848908fe5184a82803307a522e60f38d72915300c40f3819c914b08fca9648a389b211fc9a6489f945a0394636489d83d635b244dc09f1a8d226601a928887870f0c94747b9805a113c22980872a3d1cf6a3b873d0f72454a240c47f090122461bc840b00c522262ba9447110b1eec2fd4883843a3c4a43bcef11d9e08947734875a06642ea437c86f1d7a086c76e486f843e08a4756486d884a53ba434c42d086233da433c013003202da42bc16506c6552c42b8185086e0a12432c4a1242521866498a9115a1217e214843119e90eae1d58c5090bb04d4a7744cb8852132a42bc16506c6215a200c50b091210042754857854a0612428c00f002a02da427c2f92915083e0f5820e8dfb1a2437e4843a9523baa420d5e11d2920e65c38062906f09d406748358c724e7208cc4af02310ece27a83b28c8f13c4323482d89465752415c4b11c81201e2298806810b087c042478582f61e12414c4a32ba120961ee959a904713f43a347cf86f61f3a410ce3300c5025e04b95008bb3025c2ec481f84d6098c5a44817a30e14d469a481180c6488a407c50329d1202e2789486901312dc9894807891a502a3e7d55d00c51ece27d94f28f23482c37d4789a3424de23c0c1ef1ae51d0e342857d211d055e10893d924da00340ab87418a6a06e238ec4f30e851b4e18881528d6b28c418a8c3702760c2418c871d18ee1ad463e86d309861d04638849f0f02309490091ad0cba54423c0c4f3186e04ec184872325951d06abb916f184a0384396c0fb0e251b4e51889a3031a1b4a38ed3fd2506268c369c56b18e11ad6279868f186e04ec0a987211caa4c943f4468da36e0c5461b81110d1a03fc00f816d02e6050408d835f0422081c0108f3b1f963f347eb93b90d261a5c360862f201d1a3618a8c3702221a3c4d1868d184a0b0c3f48207065a3f347f9821124da1f341af8005011614b47fb8fdd1cb211ca346c31502160d140b9810506da1c0cab094da8cb704ec18481771552054c3908e552b762eca302c9a301ca28c22f8cc710db631aa2f6c6d90dce311a264c6b50cb512967f18110841f014ca274085846e021410742ed85da037c8b6447384523a3a236c46d08e640c40e4905888e7070c0de90d488db420483381d52035105e1af83b487ab0654002801901220f521dad4a10769104e213842513610f6e5968b328557528415583b582e2050410842ab86be046ca5093d91e890a6e14d823f047a39da14dcecd048a39a211dcec31de6095c736415d8216536a0abc15702ba3f1c7e282431f7d05760ae823b047e401a0aecfe104aa3f9a0abc3431e8a055ca50815d1f8e08e47de415d847e08cc7ec41579f7e3f9c1258fcb29423d1208ac9e5034a287205cc4c302ee4b4a032c10505263fba031c06300ca22e40ae80b9108a045442582ab082502e6031813500ca22e405c84a709e6107428887bf2a8e55bc496833f113902e600580190136004c03181570172057445c853d0a7224fc056860f114617d473b415d80c611cc14d92470d6613f40ae806511720ed441d883f062a4ff48f484150d9a27fc32e85db20390ed60889247064223e448484c927fa0ed44104321815a0f6427c841527764c0c384878d2a5e48a20aec29b08e6018c0ab88b9069e) (ReplayFast.packedGroup 6 0x16dc149473ba1362b9a330c31502221b5434a93f10d8a1b043308d951b26408446982dd08ce3e346178b0501ca2642330c6bd0d821b1408882af0376086c44c909f08ce3e4c2ab864f28d600a484c873b08b21d1433046958d2a41143ea821b21392d0e0888365062a205418085cf16852d1661b8c2507a64df25a1c365062a04449368814950704441578315167d0c065418300967f2e9c5dc8337151a05dc0bd897d1766058421687e906362eaa59cc33717712b9e810821f208521d697a8ade8b7313cc0a942bf86ca0d8418a903f152a42e410d86bd2b56425a157c2bf055e0c5457a42bf855e0c541848ae7143e0afc9fe817718622a74279813502a61c848d48e550f824c3c36d8905182630d461491c70ab71b7c61942bf862a0d841b282af15ce2ce42dc8a1f168e264415f8dad217236ac2ad86c50d821af459f88d310ea3e5c23380e5185d0afe4c88a1f057e0b2c0eb81bf182630d4abb80ed185e03946f68f8f00a6499c73e4b39855e0c549fa8b4696531b6c61a45b9943e40bc8158b0513220afc1658c13186a55dc07685b9185d2c160bb8a9d067e2e9a573c2af062a30da4eac65d24010abe1578a3102760c245ac83d3155e27549fe8c7709e6054c3908e55264a2ee2572c3331771275615789d513452a1e8db8c7c93ab0abc5188b5907a62abc09d830918be4de43908e5529722ee21e9c17702f6268c63b8161084e317a157c36506c20abc1e9902f06620cd419b8a8713aa2794537895d02f62b9458086db16092a1e0bb8a8c93ab0abc1e9836106ca40bc19a897d055e0f4c1b08365205e0cdc19a833120560c2416589d500ba28bc4eb818d02f6019c0768a2b1c122a1c7c549d5a0560b2c09d89d502f62edc572d02b031a03b47c580e5022630746358e09150f1b7c04091c7113d27561658a9b03022ab49b48ae48b7303947c543d387a604441318ae287a709c408842af8222027c15742efa1b23e74869869308b231ba157ca870d7a1b04362836506c20c544ea8ae7066e0bbc40a81d1037e075c0ec8d4d0b720b747588ec31ba23bbc6a585591b4e15f436a82af1de6464431783d28b73416c710908911361b542ac8da70afa42348c8862f244e0f4e90084830b710bbe8b282ef09022ce459f81bf07a656ac28684911b721a8459443d39b3623641e986d51b652cfe6d68dab2b552ce60e88d531aa256aa573c44315ce074477f4ae79b5e36c4ad549d58d5a0d941b0830913ca04ec4ea8a6f066e110c10282e70ed21ca49bc8afa950f0d9418a8ae7066e156c04f8b39150e279259cc1d1166626c436a93d921ad2cce1118ecf0daa4f647794b298d262ab2573c36506c2027c538ca711dd12b9616587f3155a55dc5534a918db62682543ca6f13ab05dc0bd895d160205842138afa8ab727542ad8a8384523c124f8c00527ad19be35e866e86030c0475948d38d7a234a4eac55b1dc9226644c83150d8e234c6a987d51b45226644c8d5091a70d9418a95ab0cde2052409c6c50d7a56aa176c8d905d91a6e08195968b6f0054050c0070141156e84d93f115050c0681590452086087c9f890208483297436d8a5880bb0174518836506c20c54ac88e2722ba0a4c14a8015000e0904543916f143a0d3c0788a1f066202642214241862a017414a915d14620d941b08a1d13e2287c517833113aa4fac85c405d94620904180805d066a0cc4503405d8ab61b0435d86c314620c04356824106ca0d8418485b7022201748678daf1b6228744ea8941145e419434d902f0446421c5968ee913ae022c0bb866f129a02647cd8113005a38ba34dd185239e2b5c0f390cb219a138c71783af144501761b083650ab61b042db86bb0d86090451883151522234c53888130452189c5738d971b3245cc9f18535143a2754516829f145e191480c869b0d3216bc02e4813862a0d841b28a310482156c36085b715221aec36190551b86370410d8b29143a27548568a2f27c6443430e881314592a4672e876b000a3c6c10f82111dad16de0888a950ed63bfa2adca3106021ab4120836506c20c242ad85b7066227c45728a91165a275c0bd8a2b04e209d436d89e5145a4acc5174b2d827a498c9654ae586020d841b28a310482156c2db833113e21ab418489d5145e2b944eb813d25961cbc3b182e7040e2812572c177129a0afc13a89e5256628b24eac2c3129a4ff4a0c48d3a0763bec114821b21c61f5484945b7848228722adca1d066242e486890b512821a4c8328a2f0d3e369c717855b13ca44540eb902e8ab706ec0f4902f222242ba180c315143d090618a8a1f06c2234c18086c10d761b0c1588a3106ca0c5418486ad0482461408889d5152a156c2db8b291b62433c1118a2f210e3ba4acb91650116041c085940c8b6f4614469902f1b32415410f8ae722ca13ac09982e70ed21cd451795972a1a2b922adc68f0db61a5c2db855b20a516de59490cd0ab7156c2be85b70b7648345154b2983a227924eac33715ca27545174ae5ab2e042c4eb4a83a17a1a5636a9045045243ca120c2b10d2a28bc4ea8a8302221b6c34b824115ca433c84390cd044607a4817424184822a142848a1495cb2b943b58ae720aa086c8564ae7843e4ea2572c86f03d23c62046c005011a39744374a85a2ca49b410893a7012a2a124eac33513aa05ec570c6db1429)) (q (ReplayFast.packedGroup 6 0x30a48e38c3280bb4c3c61b4029862a0c24121829d00ba0664014817701e230dc6178a9d09ee4c3c09a872281e3090c014817727fa066414e805d061204ec0788aa71552520c2138aa281e3090c14e805d027600a49fe830925961cbc8d480f10b7231da078c24325961cbc8d4829d00ba04ec01493fd03320c242dc865b09ee31aa014c19904860a7402e8315061208bc2828681055e03e40148331067a30bc54e844701ca128c0bd8c31029a1c8439291a90f5a47b43e083970232045c5b9811d266230d40308c2915ea103cae64029855e08bc0cc80ed069e03c4121829d00ba00a41b28361062a0c241808fa108ce039461786ad02762cb41738aa70ed205ec39485b918d50c06157819901da090c14e805d062a00a48ae836105860c041d4811301ca31bc2218e19053e38ea221c03128aa0f4e72e869e87533e7c14f8f908603090c157836106ca00a418a829d22ba066407683a9069e03c41e9811301863cd418094a11f290f4e01488a915ae090c15782c306c20a740cc80ed00ba37bc0728c6f0d3e1dac6eb43a9a1723e6c4a0811320ca22a471742af845e0d3c0cc80f104860a7402e8029239e0d941b08315061226444cd86ad066213dc1d483d308ce0a7c157906521962b5c45490cd1c5e1a5c1d789a109c62652157c24307520d841b28029069e0664078822f062a26441988309053a0174356899b09ee0f4c233829f01da473c157844306021a4c22c89a120fe2b5c34f43d382760b9c3b4872902a50abe121829d00ba0664117831513220cc409d86ad069e03c4014836106121b043b582af0e421d84173821f1e350abe4c8813b055d0ea6121829d00ba08bc18a8991066204ec356830905ca1da439482afa6f2265a117c199069e03c4121829d00ba0c5418489a3186e31c45a283d30ad62aba0ccc243053a017401491cf06c20c54a1587f10916127425b84b3033231f463b89a318a630dc5ac86790586140407c83d3168a2abc6dd90ef25961c7439883a90e2906660148243053a017418a836506c20c2424584b3096e121c24291cf0fe250ac157829d22ba0444356813b066206644ce8c4d18ea03e448f846705ce1d948f692088333066436d822e891713fc177d1cf05dd119e85c821f21b5110e8688f1f043e4ec488743c7a4da08442968e6286033e6c741821f27623e8a177c60923c1090e18a802906120d84088824300ba30941b28c1305de308c8e7942b057e307427b86ad0276054c3908761256e2e92177cc2505c20bbc19b874485df0bbc77490b90ed61a4c86842ef84ea1b6c6108c1f248e4ff40bd8c17131e2a6c256939114fa4ae460e84cd2a06306a121c02903320d941b083150612090c11782ef186e2e9c36d8c3102f62a74131833f01563ba40718f5685df0c2418a802903320d84121822f05de28145dc900d239e4ff40bd897d151a29f43f88bb085df0c2418a802903320d84121822f040e0c0413182ee86030cd427742ef86ca0d8418a90b9210e36c4349958521a21b0c542422f976e31f45178c35066a081c356813b05ce1d9c3a58263045d090e1778ad70562458c12142ef8d0e1a7c3529163090e565a157cb291861090e3439227057108d636d8c5e8053044404f802906ca0d8418a84431ab229c46ad8812805300a433140df93fe307a014c029055e0c541318660805300a406f866280530c541b0836504861cec360889909161b1415781bb1b6240bc221866f08ce51ac01440df8e761b04157831501be1a7c18086610d2231f419a8c3481bf0abc06f831506c20d94121873b0d8222640f791df053a06ec1a786611c5208d434982cd0eb61ce4a8d901f049e40da083cbb7066a31f206fc31506c20d94121873b0d82226424586c5055e07ec0fc8559078e198c0cb82b105de007408380df057212448bf86fc85df0d84157836503f20f1c33182b10e761b0418a94db0532489c29b82ee878f0c541b0836504861cec3608899091636c4221918f24210bbe39d8365055e07ec8ef855903f2226436086c504860d842ab85e120e216d403b83c9078e027c28b91e1088603b41778a868aaf0abc1b281f903f61cec35e86c50aae18ec353804f28261a8400c944b266d1a9e157836503f61cec2ab863b23be224435042ef8daa0bba350c73b06ca0abc0fd855911321b141b0809f0886198c0cb86fd0572121c081810b0a2e0602331c31500ba0afc5a245578e760d94157918d03f5122e23f848b11b236dc6d48da11b5e1a8434993f2805343447cd90cb0aae1a4c01484590d4e198a44cc73b062a1f3239dc365013e1cec778474595361b6c0bd8c1e8e77027c1b286950e8a22641b08ee9062a1cec77986d5186e0f4c5728aae91330d841b28ee9062a2ccc518474586ca027c757473b862a4f6234ac9b11d5e088c76742bf857e2e9c1988ba486030abc18a83010cc32cfc5024301855e0d8418a8301186e13be1998aaf07a628c2180c335067e2a740bd810b0b6e30c436d86df186a30ccacb916d25650afe19a833b1825090e1b283150222090c81582bf06ca090c6d68dab02220c5436286bd2b56198215fd09b243e0842121c2bf02220d9418a84ef04861a54180945d0e751a563e68661813e205215fc11106ca0d846df8a951b7a1b1415f44ef940a04441b2831515062d1436a8b430d2a4fc439d866109de) (ReplayFast.packedGroup 6 0x81612e872f0ec608120adc13b02b622fc4618b6518d613dc0a987211caa09769928bb282b70cdc09d86ad0a0a13cc0a98721235239543fc956f0f824c940ad80c108e211d423d80a50a221db41fd840f07ae179c2048bae84b704ec4aa899d09e6054c3908e55264a25f2121c4fd27fa1d1c4aa89990a96265a10cc171011a0194014821927fa46fc4cf86d91341086600f817100ba04ec184821918e62aac27981530e4239549928bb48433019436f801f00ba01940148aa9066e09d410c835f045f027c74e421980524f02102d2b717650666108926d001a005429a853b036a0a6415841718612017403286ad003e275c19b813d02e2081417387690e6a275c9928a0482e3019402e801f13ae0cdc0148a05040e4f2c014835f1fa10576007800301dd041e01891da80cb007c02e8029062a0c2455786b5146202344d193fd18ee2abc0328105184a195c07d832f26ee1c4c7f980e1053e049c9758fc51b4e423a082c4c32402040c8d68e3d2b2d01965578bb900ca02ac08394a11e8102ce25b848a8143108c1bf83e8811b02340878029062a02cc050810506be4f640c68bb101da03947bf8f870daa2ee2082c0a101660234087801f00520c5408280ed176203947bb815d078e3dca0aec2291cf21f547c24105a2ca113427f942b22de473c486905d07da175c6c484ea8143028401480b3011a043c0c680ed08922ec2050c029004202cc046810f031a03b405081671f09028608780b3031a03b401491bf003e017436093b128d61a7c082835f0c7a02840abcc6b029331c436f8c6c814304ec0148315088e13dc072814f1af635f47bf8f751afe1c848c782df0eda0f5c05081490251041608280e51f623ddc10d8f74820b2a9c4bf8c6a816b00847eb40b3811a2edc046801f151a00a402e8bb914fa1b6c5d992831761023602e8207003e00a418a8065011a0d7c7e8945d1d3902360148315011a1f341e3945d1d2a11cc752408d80ba081c01493ca80cb0ccc19a8aae803f00a418a808d06be007cae4848701e20c8a00fc05d020a04ec1848065011a046c18c801f18fa1ab495b87690e524de462e401f80ba0414014801f00ca023405a811b040e0d7c1a28319062a0b840ab86ad02ba4adc36d81190ec60b0c3fe9083161603c410893d918c6125c059415d85c21ab495b81190eca1d8c07c82c30eb21ff48fb41058052017400f8065011a02d408d820706be0d1418a8a31145e287416194192b92121c07882632105037e014836c811b00a4046836c816b25344d1897d13421ab419a92b70cee1d8c3fe86db0db22c2c4ce899f10462662046c065003e01740148315011a02d44ce8a91134502d618a802900ba007c032808d020a02d40b881730282042c108815d020d02d618a805d003e0194a508029011a0414010810702ba037c8e6810b29b6134c01a8e31016a05aa083cfd1040e1fa49ef40df862a5284014810502ba042c38194db1c6207ac70180b58d823aa4083408d820a13f4ae484b126fe121c07694a1011a008405a828301be0574a6d94c503d60a649c28e0282bb0a4c12e82bf298e31f206fc0ed1fa23dfc1038166816b13f428d87470c7e245c0b5408d934625f44d08207066a1b6476b899f0e8e245a032c3150052007c0c6808d082e0d7c08291bf00ba02d40ae829303320afc0328fd104ba081c48c4065820a057413f806501bd02d6046835f0a1a00a418a80b5239a472c085870309ce13a4acb81ed05da1a7a05ac193062a00a400f818d011a105c1af810500ba0a4c379819903da0afc34f80210d824012046c029062a023405a82ab06da0d1407883c70432042430a40b5811a007c0c680ed00520db408d805d040e00a40108df71f9a3f2c7eb8f7503ba09943608113016906660768a31134631c40728f791eea0b747bf408d80520c5404682ab00a60db41a2874124d9059e5d8812b940a03944be408d80ba00a4286831506da110c08d8207113604ac91381670d861aec36093371f961434046886f005a4a0429f8a6c825700a4221812b011300b4a168088825700a442040b5933e4acc4ae401f80520c5407f801f235e02e42618443016a0d7c078802f01fe0664095816c8333143426f84e9027e03bc9ea8840826721bc34a412ba85a210205ad1af017200bc07f810502e61d3c077804f285619ac34f81f7078a35e200fc0ff27fa0174014831502ae02d408d8173003e2eda05ac12b02320d1405a870306da1b7c36d827f18f104ae19a80ff01e2081c3568309053a04ac130835f020a05bc0b99097052604cc052909305ce0a7c3b3875104b5055e0148c770d1a31f2095c2072795046660f8c250db6308a078c211294202540b6405d862a00a402e8a9d01e230c461b88af115a04644c886db186a04ac8d780b902360d141af8443005e055c42086df18662d94af44119862a30ac18a8a1f0052017454e80f1186213cc1849427084e1f048d4878f26f2053409984d101c2039488c83eb185e0df401084ff08d611948b286bb090103c650f93fd2b9212c40768991185e03949c6405d862a0c240148a1f026a03c46179283186213cc0a987211caa01746099577022f2ca461b40f1826a13dc0a987210e4a39548f6805d182630dc0788c3109fa4ff48f28991185203dc2a840f189ee054c8d487c10db6520c4828c350862))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139c20394ad23b50906120826d2bae1c243868e5523da0c749498860858f01a41638ac101c203dc4c143b792c202046e8826304e22bb2163c06100d2108c1318be684db2a4c1ac8bf8848310542128cfc81e7033408e912318ae03cc4ab89c1138a261c0b0c33f0995055e27c83d927760b1a079c11d09fa315c0798acf1a4a300407b80ab264e10cc3998d190e1e53b49e38d0081e72a9c2148bb10156155ca6440cd823a315c27e80cd02f649ec8f2840f01e61d1c0b089a9194a32cc1ec81571795058662b811d019a03cc27e817b0e8e47948df8241135e27144e189bd0d5a19dc0b08986848304ec62b811d019a03cc27e817b0e8e479427c826d19fa341435682410e4211e2136c11d09fa05ec3a3927b081e57242438c5704da1ab41db818b17f10ede0bd82410e121bccaee426d9a3a0f646028157815e577491e929081e70474066817b237e03cc65b86bd197503ce08e80cd02f646fc27e91e524f6103cae4848718ae03cc0ab818b8222027c07882071d25055e60086d9180503ce07986c500d213e46928c0504da034c255870a81e7062c68040cd823a13f462b815701e6491c06689a912ae26bc212871d137a10dc2b58746819b315c079811d248e055c1db8ab7194a10940348cbb179602ac06695ba876f0edc62b80f3023a491c27e847715922b0421b8747084a15ae0148111013e1c4a23bc11d01e6491c62b84f908ee341495c872f095746a423cc663022111de62b842500d22ec41f9d32501560336399870f01990ede079811d248e055c62b83b7156e1c7465243b798ae11e455340f3823a13f407983b713522adc65b8cb329da32942b58bca876f315c1db8957138224244c343b781e6047427e83f318c253b45538c6d251a103c35086ad066e4ae439887330e6e1e1c3878801189612b403480d30c56187423b83b687e713f425594ed07e61aea255c6b51a350fce62b83f31a4a340495c842500d21ccc38780cd015630021f9cc571212301436c86788317341436c8d0281e7315c07989a9156e12ac65b40f38316255c4e080f31389062e0ab8c5709f20fcc356818b154d1c7605683590a964c2c4b083090f424cd439b957c88f3152c187811087e72b4c2558d24848314140bd83d904821db436a85f50f0a363a120c415101d058619a83f282af04d409d8ab6823b315c0b0815714b22544254831514be090436f8a5b284e1f0c3e491ed0e221c741a18479266a28d408e89e88e3b315c0ab8a5912a2297ca1387bf1caa276c07b9327142511e61a1921902161a1c05282b906ce098471884790d4a12fc527466786861acc18a8143060a486408586870ccd055e4cd816118ae055c18a8c6b084e509c3e487110e3a0d0c3949335183a191c57f47298686486499a80a5019a019c4b08b2b238e27f238ecc5718d6509c3df8e55084e06043948715154e2dfc38e472990fe0582391d4b308811c565698c9524ea301218ecab3177e0c746484161945230bc0b0899a8e270c3c787416198d6315c213816102211c0e26d84e50d9509061208a5e8a8f047499f85468dfb04eca9c46f3814a02bc3c2937e8d772b3c35d8ad08d8b4dc44e146bd8db232e2079c0f312351aee36c8ad28d6b346436c8d1c8d4f2c2c2fa80af0f211a86682856b18091a561a283668d1b221c0a646799a0615ac601466f856e17cc00781b48ccf205c15c4105a4de16bc26185990209198e09d896e8cc306041b7465b865a4ada149c50f052513560308130820b13540824657a65e56ea304d2e524320d1c4bd45f38986166497285f1836a35cc00195408bcf1b8c63845b9881a018a230d1eb238904fe08583450d0e0ae4acb91cd027e05cc1b6916d08c116d63e487112b7915ae21780ab26a6155e8ac928a8aa33cac75d822d1e2112268e187028803025c27543bd89e2109ca7b405b80b612242758401077914060ca937b10f50126024899c89df00c449744e99442264c61d8c41187230fc0728a8a899b070c83644b3aa7a264a248d1ab0d9112168d591fe889311242f9447b88f61ba43718c1088f7302c36e8c0888eb4edcaed95d9188111cea9b8b1488931ba436e8b30855f0abc0de81c1089110865808af908422bea233c5e3285647ac01e9269262111968ed8e5d0d91112671682211c41091685482451ea1108e73e8dd102263b92183c6b3060d105e1bc837b080a018a204d2f10812105c10e822b2051105e81a8225203d102697890a7045a422a1e2c24302210ece04587d50bae1b321d4c6b32b090cf619e840486c34acc4e9433da8e21764203432fa3d61a92180ca8903410bb67858ee9044e3ada170c31525790b7e27a886485bb1f34ac286cc857f19242bc864c856713fc35786670d950abe157905f0436418a157c2270442416a155cc2b185a0ecc61442938be231ba13acef51e2e0874770425d89ca50a4926425b9a9a352410e8d56848721dc12188831dba090e115821f1da9086600f8110840b08f482f417181da54ec032415b803e0dba046c44d2b7d006e004801b01dd019692682b280bb130c2cc91ab2ab648e200fc21900ba05c40468065003e00a4184824304b604ec0ad885310aa2aa427981530e4a46a43d387c1120a1b6c5508aad0b5a423c34f8b6525d619749b78aa682b704ec356833702b6081427986db02a61c8472a9325176d) (ReplayFast.packedGroup 6 0x35e92380d70a4a0a8c1a940d781ca491c06b83470e4a1aec0a6434781ca15da06bccb112ea323a026c0e5251a103c27e92470a1a11543598143013e03b402680d7068e486469e8e8308061b5474640d78222027c0c586b301ca13f427b80d7029a34f4392872709d61e9c3c983d710524b741f540d781ca1af4139868d00d23222026c45501da027c0c580e5248e0d3c02683470a4a0a0406b4373884a2cf21a9c35319610d262d69132854f25940a642a398a601b4583418f8a0a128c2238a0101f20d2415e8681064a144438b871923da1eb41b985550eae1fe42ca82a7031e1c4c1514577a3da1e9c1a4912b1919013607284f7029a1c948f687a706921bec4164001834e01342bb86e3000226722bbc9a300030004371800102720dd635d83750cba1fcc09d8c36870b018444543758d0e03949599269060e1b4c1a9cb25249633ea183ccb1151632a209cc4a309ee1aec09c813b12ea11743f98c8f06fe1974ab68c8c827303943628c84800304e40008b6f0d0e03940a687250f4e20a432e926925660c1c8958c4c860f32b467a924b164100065b78c1f12ea00046564139997a04ec18689750fe6326c32e8687060d013633c804d026f1b8c4ce404d8cf21b8c1a787390099035e73e83531d05013633c88c1117a307c06b8bb28003128c072850509ee111c50080f906920af434083250cb6144438b87190da21dfc1b98555070a1d5c3fc91a905460a9c0c78151245a193c0268577027204dc1fd80010df217bc1ba467993460d3c33c8739830e470a369ca8b18a519e633c831116b119e630286c518490c1e93492b30cf1069e0808307034e4a3420783a3976a0e8c55541a782020c1c0d384bb24621b4c5da899f18661cec09d830d184227543f946d3860e040491886ff08aa03b40d384fd09761424359873918421b4c39dc99f118a231c06b46d38d7a2622183c3070dc22ee455783270996317a183c1010dc2069e91884bb034e1b4c35d8605134630dc61284a302761a1c18346d38d761b4a0d3d2310c0a115407684fd0976142435981a7184a1ce60a1868702160d1c90c805b0936360c1a88d80834f1af44d141018e3a31ec371810081af0ca43408349057a280407c89750e2e1c648f685110eae1fe42ca8555054e0a8c0d380d68e531b843944735801a06e2394c6eb18151c7637086eb18ed1c5696a843e8e2715dc06b46ff81ca267a37dcc8f06fe3232379cc2516a2317a369c60513461b161a493e70e311af6072834923b21a8235dc30d186d1aae35589ca8d6b256c563865b15851aae56c95df1979170ead48aa2851b126c8cc927c81af193c251850509ee111c2c9865f0d561f9c1fd871f0b860a3406b87b08d43062c0a64679997a272c684924b16610d2625183488cb703e415e913a86bb04d489291a10da509be137835c8be304ec2b5c4272905155e13d8e368a9b09ac1398b4081a31bec91e80d08a3b039425180f9057a44d43fd8719195e329c2ca912a8a2313dc90291b51059131e07289a089573d548f19084893b29bc57d8afd02af10540ab44898a9a23ba242cc190a96306a23ccff106b63f7a23bc30d153911c622a80ed069e039418b8f7c88371154076834f030625540728f7b057a2a6a1f9c62521850ede93688da86bb0aec1ae436d976a0fe462d431d85762c02183d25b23610b1e09a84f702a246f48d8429381c24972136c4f7134a31fc1bf882c82df31bc0b786dd18e10346034841b01a1099605786fa848304ec186815283170c44088416f819a30fa08ec1bd2095036e37f878a819b28a408e80cd01b65274553411d823a05bc06680db293a315c27c8135084e062c13281491caa1efc3ef851108e211bc9798240829304d438a930f02910996149816e8317315c0b7811d084e036c18a813509f203340818341266a04440b6877509861a1cacb859905720a3c2f8416d91ba02ac3bd4149ab762efa017c27f005e460c03e40db819a04740a4817701b623a447593fd196a08c465d8c810db632e426191af0172166402e802f0a7650744f880ef0136003c74c8e9703720a7c74840db819a05240bb80ff18ae04ec0b78427031646bc05c80e100c200bc91d80ef0e4e036c38792a502d9062e0b780cd029205dc07f818b0ee908c60bb834506da09fc2444149985e2a9c0668c5709f2052408886630e42395499282308483312c4a48c608293040c0a48bb1084e13e419995b707e61274238806125f6260a118d2cb177d05be0668149a7fa31aa08ecc6d019a04749fe86df18d5047606693fd0292348a079c01f06d103a618785dd040e099411887490e9a1d843ca84c70cb50336514811d019a448c074811d01e6033462b816f04fe027c359831509fa491c36689af12c2020431f91f282df03a44ab8c57023a03cc09a9247022226bc04f84250e3a26f421b8eed04c6261a074c11d01e603341208143068605ec074816f2586121c084851d086e0db49d7932304fe25846e54241823a03cc0668c570d660c5427e92470d9a027c120827f0c7e18cc31e896101024a346f08ddd24f60d8c6e98dd70daa1a5c69342418d6613f418a86cd0bc2044492383b7266a1c6c18c82c7048210ac2d784bb251a1a145ad84370322018c24242418d6613f436685e10d9604449238509048210dcad2847f090626149bd8cff060e)) (q (ReplayFast.packedGroup 6 0xba421b8c57022209cc6388bb105123182174cc710dc231b2173cd29224d0b9627d920d097625a42ae869e858f05e49414065800201943718a7918d61b8463988bf16c90aee27c8c5685473d6c12b90ec84f709eca84406580020a8c638818d18ee13cc8b780e10dd60aec8ee91a90f821f7c63d866b096a489427f91f928560ddc8b788cd18a6119c9108064857750ac1bb88f125fa55e2151c001028631c435982a306121ef463b87070dd631ea151c2a322de143422686b3028613fc27583d728560df407082bb22324ab40a642bb85b224ac0c442a385b224f40c4428f815e48aa0c4d16f0cd613fc226850d02861acc05386c722fe119c1c54183880e018a053c6b32ba501b66098ba7034a2bd2000c18900da0d3c0538001054a10dc207854d03060134147813517fa53ba147c001031201b41a780a7054a060c21b826f952e2b141c38aca84db132c68b40f5a56e2e4c37e40a780da062413680a724620004036924713420004072851d01ea01a4137830d06ae4a8465740f58002329c48a891301e909be0728001054e32bc492892701e9029e0369231000209b40c4806d13a2128c92380a684db01b4918818900da0004923818b0a9a027c13689b31372131c153426d80da062c359924709fa000427b845501ca053439287a7105220b432e837d23f21b1c07688430c7e52bc74383ab1d1106261368182814f000427b8cc313a2317c0538d0a81eb570418f86ad02760c3492887210ec20b9c2e387f305ca193c39287a70ff213dc251845d0aaa141432f85930fce19fc38f83fb031215cc07a921484db1b840008c7884cf128420887fe8417109443e41a78a064bba036c06d0dc6060e0008c7c80db000463a405589be47c2026c32906562a5a024c4c1279100060d3800100920134036850909861154923928d086e060c343810324de235c0a885990b121974155830d058e038409680550936114c2f98806830713dc088818b06ba12120a8d28d24de18ec27e94a3086e018c02e86b10d9a1904292820b05d6044404f8083a94a04ca036c45510aa214c5519247251a13f455085c3081e10dc2508aa526121974974404d80da012400081a702a21b8c5b78083026a13dc026868711ae471432e8c4d04123162026cb6f069e307c89291a51caa03843b7804d03062c020a8c06d034e000402486e308aa0d3c0a8868725ca082c14781852b2905460418135183e449407d872f0e6246a43ac815106222d4a0a8cc1f09ee0d3c0a880e1009a2c0418e87e51765082e261859902061a1c337418384ce2eca036c0490002069c0c1806d0722149446b926f0cba16246298b070c46317a0c1c1830d761bcc557420989ee21943d5872b02a5060e35984f700da4a3427e809f0222062c557813502a61c8472a9125184a1a1c081926f0a4a18ec32091150d9a04cc09cc2e905d60ad2036c4f700da1a1c46b91c50cba0c2c63b406d98ee2abc2618599069e0d2c09c81b3184a2c1cab2806d177104e624f92e52566082c6128bb918a626044bc41378c761904252404d871206148e94049834e00040248139009a0d3c10481368273268c026c04d069e0824aef81390dc630c209cc04d2bbe03941a782090d5604e434391c5060d01361a78209009a09b41a78209030611dc238404d869e08244ad804d06ea1aaa026cab912b625d455a4049834e00041a7804d041209bc1958a7b009109be1a78209010509b6371895881071b8c554404d84da013434391c513460a8c62f404d81060134287841a84db11541a785af256603b4302865d04da1a1c4738f7b06a20d5c7bf8f7d05d229fc010811084db09b4041c9a301063092136c95b14022ad2026cad9156a0e4435a4001834e0004918826f009a1a1c46b926f238a4b9432e85890dc613dc5808c4d18b201acace404d834e0004026826f0dc648c419284f704d9082e2d7820a84db48c45d98c310d5a09b4088426f809a48c435d8c77186e17c462f404d84de0aec1a386e3246201341e6831d863a307a1a3c6e3246209bc959832525ca1a0c24a85af02861acc261859908aa0d1c5d988c3117e1dcc02e896b0d86082c62c9301189a0e1c1bf8c630c020d5c32292d51ff6215c87a4347a4624acc97285af08aa027c105930118b231341bf8f00864b0ca419286e3178109be261859901fe09ba15dd231068e30941a982bb160d0d4e1a983cd869e48d21a9c27704d62bca1a3cc7709ee4acc32e92e50b5e082c185cc5f18a651fc432426f8d0e1822136c13b0cc62e4c18540d784ee0dca036c2bb034a41ba026c27704d62bba000c1a70002013406b928d086e491c4cb806d0a0a13dc2238991133204ec35693610481035e9468437081e12ec27e92470a1a13dc08880d70d0e042c90c818f014a19744cb8273019e1c2c2ca88651329035e088818b132e01b44ca84f709420dfc1f38771131e2664192826f26120f344ae406d89ee11544da89bb137e18142508462809b069c000928d086e12ec27e92470a1a0d3c072804d01ae1a1c0858525031e197441487ab0e564944615814d0fd601b4614418f80c6489434e85a30c761b1c270924d0022204206bc1a701ae4a3421b9247068e063c13687ab0e564944609426d81ca09b489595c107b2322a0c7c975031d0d1e9468437081e12ec9238c1901f225d465185291955) (ReplayFast.packedGroup 6 0x19c2162c2c51b690ede46d85d5076d158e2b1857b142d09ae2ba826b2a1d168e04d87350af5164e46d85d5076e0d04293457b806e457c04d8087040914a62948dd48aef18d49d5843c8aeb282c13489e68ae7286436e8a1a83ab51e428e41c983aa06f40e4904c83ab405c0ea907888f711ec6bb45638c4e18b42ab935122011576313862d2201155e313862b220915562ea8d712b164d6410b454d897e166211ec60f087a12ec2cc4233801a0852102c2051ea208cc7a64237847a3b1a102c237040914a60648f0e88fb11f472580c71bd1149e0fd858116b509161228f3e87430e8410145258ed63b9a28ec903128a1b8c49c4325864a145e04f8ee68a2341a449f88ff0dba24ea0d4c5750351132608d816504710c9623383250c8a28b2238c091099108fe78a823f1d8d118e0489512864b1214a2a832480a3014403c812106dd015e0488056864b11c4192809f06ce0dbc1ad8b1b08ce118a282d54b098f0fbc1fe4471864a027c1ad8b1b1baa3b1c77e81c71191118e1fe83ef2a960d6a1fec4711ba90c9624281e9013e119c19284c706b6118c1b3954b07de285c2388e51047e385a192c48503d2157c04f81910c9216c42ce8df1064a0d9c1b7894b07fa10dc27e806327650ff6233843d0a160fbc1ad83fd02ca219c926808d08e2394470b8e49047e2132238cf151e2611c4763435b8a063752192c09f090a16c46f88efd06b616742af8191148228fc41d924d0d9a13fc192837f1e19140e0618e708a0346ac8f586a50906161a0e2c1c51c7d07760ee906c89cf03247fe4245818637f20f0c1e11c9a077487441e183c2077c71f4239848a08e411b8f6689c3071481e41d383a638340f0904c83a707540e98e4c899719d40e981bd1c2d13260b29512898f0dbc23c8a46896b129422dc02d08b5128e2138c06890b027c252447d8192030c7b144778aea22146ce44718b7e0d2a233c6270c3a4422231ca1704d6291a22ed06301863d3222dd14d11b51156364808d0ce1114e2e4841b8f9a1acc4c24411a3561322203c5790f01100e2c085d507fe183a1fdc63b13e50fc632089f287cf00b46e243df884e21a21a5c8a50f760d2a1e7c5651c390f361ff914a84f7334c670837f199509e613d8ce704f22c421d5c07708790e8e05580ad142100860109000874300b4962439babda067401d8126872312dc066438998760dfc61c4387999a0dfc66a43759fc64dec2b186f4863b00a48df42eba2de30fa172c0ab28810aee15d8bb50bd22eba15dc5eb0bea3192152c68905224982136c17b06d505d6801824b1f9d019671690c3075a4302000c0010dba0c740324141828205d20d4c1a90f7617e20c5d4051e21019663b80010dba01920b8c4f7057502c621b82a480cb05c403284bd2b4a02c463d843718be062c17240b184da02c2060c65d08b502c603284bd2b4a103c91880010dce2b7492384370181019600086e700ca31ec923800113461814a7e8c530d4201a49204065816201940b742c788720f3a060cacd18be0bac56140b180021b9c00086dd016212c427d8517081e03041d140b1896213ec28b80c1241a540c0888c5f081e0b1c09a80b10b4a2ffa163c40f15860bac56640c1858e000437380c104da31ea060c00101821b74a7e40c1869e030427d920d00020d5c36e86bb062e3bf21aec47d10550d5e25884fb276a026c48687b2818312c427d85172a060f8c226850902861acc275809f0222122c04b80c086a710545b3435189e256da1a5c5752b310d1e20b83de86530644280413fa38604fa193c41527750c960668a42863f10d4412431d8dd20002032c68f00c90c46335857a861b024429340d583960352185d3850d91023e273808e860f41ac7ac825721c10bae1cd8a9885cb152c634426f87e2095c444426d8dba00020b8c6e7000103468e787f08183205431f8972809b01a4725400180ca00040b7806518fa013406080650dc231e2060c17100ca491ca818c67176e09ac03283870bea02bc4dc80d119f10136026826f00ca3044060832715bd0306032826f009a3044060855705ca01941368ade809b09bc06080650aae019402686e105cb01940b895c5181a2b6c055885c84df48c40b840c182e213f49239503241e062c032896d009a09bc09a8bfd01821cbc39991a90f3e4de45fa8cf904ca3442137c06504dd09962fa8264858b09ac23d42778a161a2c1d0424187b20baa0b8c065069e11d20a8c37906f616e2080d0ed212a09447ad40d78cd645bc27f91f90d66119c363406580020194080817101ae052633582e481af12ec0a4851f072205440c5813518ae4de42a587270e1e4a3421b8b2701ae33f20a8c2c502920e4425d851f18ae13e453a8ac104ee0dcc38591a90482054455b414998ae0c1c09a81490e5e46a4a928110860f0c1c62b8a93070e2e1c564430798ae062c5698b5119290ba633588d682e304040b892ed031a05c600082e882030194080830b096a13fc335916f285647e49128377007a0c3434388d7060e49a497f8170861b0c3427983110dc645bc0708c25119a4694184870686230c3418886e310d50c46a15837716c90c36186916f01c222fc60f87070612469427c8c58861b50ac1bb886316c90c2e00085e718d50c1e25a866d0d450bae208929084e70bfc9c9830480cb00040328753251a))) (q (q (ReplayFast.packedGroup 6 0x16e436486650cd2171c2ea87350b850b160e88b0282ab168c0e381df064a055446d85d5058a18d42dc836f06ce0edc1a181810f9e0172162c1fd000221cc162432583ba077c2d183250b4619242d686110d92362c263843c87b704d432b4325864a1b220efc1c70b46077c1ed81d10af24fea0e8c46703a2431a0efc1df09c218d428b852889c313840ef8611038e168c28b844906ce0dbc28285028a2f36440ee44e183ba36446ea41df8b46145a0d4c5bf0daa09540d441dd8b4612120dec1bd2059074630990c88397418c0ee8e16838f07440e381cb1c2e168c831906d03be515483c41cb8b46071c0ee9062838f07442d1872b038b072c0e381c4839738b40e590b683a3168c2709063202e074483644e18b4606f4270902c837b06fc0de90b684d7132c135902c8e6b51e443c47318ad21b22395c0310e3f52ec36447199c3a51542b4869e8b47168c14147178daa303a389cfaf1f8606fc7f8470b833e06742968a888d7b09541298f1528e239c233fc0ff01e1168e33f809f0c42123c0888ec70c221c2c78586bd1e2a18dca3885511ce2153c02582530b451af6ad986d504aa1af45fb470b813e17bc140467f8c4219fa379c29f1fd919fe140809f1d8e1bcc31c86411e2a17bc785867f2b651bce04f848f05021c2c1f290130de64d3c9ec8005284a0b82379c09f05023b1c78a86f32b6617c2385c281013e3b1c247870b28e239c42f78f0b04a62fd45f886db17ed1c2e140809f1d8e3c542f78f0b04aa1b545fb46fd97c21b7c5ed46fb800230ea37ccd1519aa1b8c68946f38c860f948388ec71baa070475a46eb99b2334c36d8cd68dd300c4a5d46e780022ea2369cce7000229822c9c59300022c4c58886df162d1b460008af68d8b1d0c361c6a5097e020235ec4730c520fc483883e48d7753740ff46b58d6a441430991068d6b185c30f91088947128c5f946abab42439a351c93712021b8c4a1442f885e217a314c6290efa41b2314c6290382568c81e46299c1a06fc71f46258c4a440430f90fe8c4b189431491048d43016449a45a38d1e5164239c5a308e643a40df904c8d132c64034895e808b1a5c022424d849a19e61b195e4849b093433c467f9d6a070c788454f8a92153c827424d849a3d341238f50849b094c126905e8cf33d8483a8249214119d68e2805d010111ce23985a28cbf197c8268e0d03c640f232fc65f03ae0764726466f95d22bcc3718aee8cdb229c45086e3112d197e87481db1c7d196e88390a504a23d92239c1cd038640f2224c44908e5193e2928ec68c47461ca56852b0341185678a8ec704963b52305c32f02eb15ec42b817487cb0f947894609a20e095487b45f9a20e095c7b245f3a38e45ec206843c8be33c2c2f7c3631d3517ae0d881b3001a519a2f3c8571d3517462cc81b88b77388c72882511bd105d60ba8fc28af716ec2bd907d048e42a22ddd0a121f6092c83a45a590b210d49f645a3a0f2405c0ec906c8af70954127905e8ae71034225c44b0879149678a82571ce10f9678783e51e190cbe197907d20be09447a6432f865e23941258f66865f42a412b8f50864b362c77342c58af216bc2f3426b838238b211ec61f2189085e6c586c883fb07f419286c90a4a236c8af84a483fb16e419286c9058a155c10b84fd0d9a17440fe8669097608f4423832e847b085c0fe928d09fa1b3419285d1248e10dc11e41fd858a155c5168217058a193492381fd064a13f4366843704d64ff404086b30ba20edc307858106ce0dbc0f0954b13c615ec1ad41fd842e0b143268437248e13f436686af0d920c940fe85690ae64ff42bb83c506ae19c22bbc4fd07521b320fec8db094a50fc045921103f915ce10b82c50c9a13f436684370d660c942e883b70c1e1604ac283c50af615cc5054217858a155c5168577042e171a2c9cd9f13cd085e10b8577064a16ec162864d0a9b170c301854c8aef16e43648217064a19ac162864d081e19742d2948f019a4cd42c985eb078a00dc1fa85a3142a046c967818101c201748bb86010aed17ae19282c50b4a1b2410b866b019a16e432685d50bd6457c248860f06ee20fc21a8f0d06fe20f22d2c217064a0b142b185a50b4719342d185eb8c0619342a6c54d0879168e2dc84910b86180446d83c5087a00dc18d85a28b4b285450d86e3141515d642586e31075085e2d2821704d211f210bc5d3058a1b2419282170ad2164c99a4217842e08de04f83c4842f174c36483250aea085c29b941b046d0ffe1a18180846f1b34170958482430494090849a842f0c948af85d5058a19342dc860f086a0ffc6f8835b1e1a22e410b84ff109a08dc73842178d9a0b849268019042d174e6da85d30dd21b8c53545d394c61b7453245b98322065446d41558af236440aa83c50016170a2b1ca0310750b1619282c50c164d142bc86c9129627dc30391970ba6174446d83c5011a1b3401b84fd297607a42b18670858b4d141928579058a16e42dd85e78b86171e31088da8b8706542ea84908b7720bc134888e8b7316ec923847d04d2169650c8ae1143511f64f689eb13dd0b1616283250b4a0c9431a847c8b4b18d42ba81f522be14a22bac4a5076e022c04d8003005a4cd41a08614858b0c9431a826b0b5e0b1223ec8db078a07d401b8d3708f90b169a286c9058a13f48f786cd0d5e) (ReplayFast.packedGroup 6 0x7748ba85511dfa1a5c13f861104c211ec2e980010bbe337414786f083ff07fc14142138be2096438b41ff804607740ff85812b164d3a0ffc1ff0425085e295852d046606d2109c02303ba0a0432185eb0bb2205c3648213036a00341088215042e17cc9d342138d92190c2ec852b0a6a14dc10982170be619c20ffc1dd0046205c3208b0903fe51bc1ed41ff80462274a378dd483bf387429588b883bb027c011848f03ca07740da800303390776247852b033d071e0188464813751bc0dc40858b0251bc0da4045a4de1d0c0dc402381363b1c04d907b008a418c31381fd0002008c0dd81dd038e07ec3aa942d010907760ee81c6810b418c82f821f1e9a055413e8084838f008c04d8e17008a07e401b8d370136011422e40c3a84a1b3204dc045013e12941e28023018618440e8809b038e15e40fa83cd0409030e022809f078a030c0ff830d03bd085e27f82e083bf085c0ef41ff842e011404f8023037607fa10bc045013e1294061802303ea0dbc1b38217040a552c1f78ee70a524e741fe4217808a027c10b80c3094a008c1b783672a960fbc0fa8ee70a5218d41fe42178046011404f84a503ea08161ad8ee683bb011410b8022818701140fe80230186027c25281dd03ea026c0d441dd8186027c0ee8045078a16e4011823d03a2026c2ea85790b56081211ec0c3013e07740228023040207f40008cd5094a0f142dc85a10b6637c41f28dd508760fbc0fe800112061b2433585c30922338c2de838721820d2c87e41dd808a07f400081dd188200043728c4483bb01140ee421783ea116a102d4790a8212420eec1fd0353000462140c3808a027c01180c3035206ec0ee41ff83fe3b9a0eec645078a19344a3861103b907fe7888f131ce250142a488ee83bb1294a198ee71e1a3c447389405091106a602281dd0187011404f80230b6212940fa81f10c6a18440dd843d07de0ff48638e2d2192011c2df84770352095c06141f18a523b9a0efc04503bb080401141ab848a3f7a025ce5f0932423a022c44b040a008c02281ff00960934788404b804608140ef804508ce07fc02581dd1e2607c4a5094710376085c12985710a9209bc0d58047047a1a5c2c787d10e7e49dc14e82a1053e140c86e426f83e251c4a5081bb06c60bcc1a08c2104de1bcc2a6426f8a0a38fa129d0e90c120bcc1a088bb21bd085e788854904dd0776a50947101223c540ee86bd1e160d0c35d41dd981e1b540ee404b8046081402281ff1e26008c10281df008a119c0ff81bb042e07c4788854900964f641378e711dfa094c7858325068222ea137c26f008e3752025c5490ae2012c023826f05461a5c2c787d10e7e0c1c93b426fa80a516210bc485022107fe045914d22ce00b40ff41ab9bfa394442b8216808b081402284c70046027c24781f1040a06ec13781111e263c442b88dd5280a3bf42a4858f0fa21cfc0d582a109c319e4a07426f83be011404f826f1d36215c78582471da9011604f82051e220114126c61f1e25011604f8f13013e0814011846702223c4424781f103760114a028549008e0934a2c44c78c4a20d435a40459c9a187c0224467850a077e04f8f130046119c04f8611040a06ec26394712942077c0f88dd5008e1494270454d808e08f442b8ff08a4b15242b88f151dfa50140d4858f064a1f4414f873f24ed13860239107035243dc42b8ffe83bf51c408881bb0aa23c540ef854f0ae251c478a8d350b7a02440dd804f1dfa02ec34b83ef0b1e1f443da85fb0d7a0772263c467013e008c10284c703e2138431c851787b63752282c29f1c7113860118205013e119c26381f104fe18440dd804b09c217e42b8854905461a5c2c787d10e7e06ac183c29d053e0c1c281d17d0d91138674d86c9030e061455880ff1cbe11ea025ce4d1bd238fc728854900961a5c12b9458898f044430884858376154477e8e710096153c2b8869728b2163c35e85250fa23c2c9ec873f05e649dc14f8ef888cf027c7898467013e008c08882051e2215c424781f10c2206ec2a494050b1e1f4439f8dd503563bf4150940f10ae5792233c09f1e26008c04f848f03e208147888611037615240228047280a5164197863907b501167268e231bd2011471f4205840a112e04f8ec6840b027c1028f1287e7043c0c343db9e1e0314738426f942e00045ee4205804608140f9809f091e09bc30983db1e2909be0f9848f040a09bc1edc579232d0c9677c82f31e1509be0fb8dd5008e06ec78a81a91e16179c29285ef00dd08f687681a921c9085e12a8e46840b07dc0dd86110c8218dc04f8f0f1e2a16fc1378e7103bf375402381a903bb179c78541c78aba0fcc8634155840a1de2011c5a300461b2437484b4808b152402240238b46071c0aa80231606026e2ab823d218d008e0ef81550b46026c01140c39fbe3d5446a90be813719342e3809b0e3e002c2a6409b8d9219ac32684a50116026ca2f800b0b86180c2bf844a804705540e385a303fa1b440118e1720c6030c7e18f4d2786552c1b3402383ba168c0e38155004607f4368836f06ce085c1ad82c5a786552a011c1fd0d921b4430890c71c5a43142a484852a4e3e642b8804706de42dc34b8113165e163ca2c8b3712c613cc3ec81770e0a29dc1ed802283bf05540e385a30c8a0b120aac1c70b46077c0aa82c50af2)) (q (ReplayFast.packedGroup 6 0x109c13d41d18046083431e8057089200949cd824480af09340fc826b03fa09340e8821300460094a34805703e107fe2ac86f480af008ca3485590b9e0654102844508824c7c2cf83bb0a1611440ff849b00ae0d9a137c54103a909ae12681fd03a207e42c941fd849a07f40114213842609340e881f91669093601180250b9e52ba109c0230c7a07f631d81c5813e07c20aac5cf28d20854048820480bf07f41264025804a008c08381c502aa008c01285650322084c13593b10d3e45ec72c866500060014005803f00be138c2e68445080a02ec28b426b842605542d9802503e6071404f827c83ff1a0c39a91ea838b008c01281c502aa524c9e941f58b5e16b403e41c582aa00940e281f500620f4a0fac26b004a071410081e0838b0554135802504de07fc0e281f50b660a7a0e2c02528aa09bc0e2429f81c609f622281f0838b09ac0e2859284df05541358023004a16bc31d946304a509ae0aa8025042607cc34f80230aca0644232800b112614020e3d47906e2240a0aac025038e0552126d0c90c2e43120fec61d0c56441a0bac61d1e2905561268175004a055407181f103fa3c5430e844107de09ba0fec175049a07f46b541cb9d023c3422c8f16838b07140e5424d804a071c135824d02ea080213cc63b03e109361358023004a09342b281a10c2a00c49328af084df3c547638ed51baa17141a5426b804618ec0128175049a094ea2a81f0849b008c9d88024848b04441388ee68467271c4e4417582ea08ca051c0a30a2d05d60ba8213804a07869e9802282eb09fc305847a82ab05546b54087810e186c31690c8810f430c30e9102804b009403f405f92ee4b6428040258046009402f809f02223c540438213009e029413085330bca14f4188824502ea0782122c6170c36507c22285b31e2107862518bf3180e078460040879e2a008c1978d6b009e0444043941f0c36128a109c1751ad5028e391808709b61394051411d8cca0c2a043c5e50b9a1c8a02fc08702ea008c012827f013e18fc043811d082e017a08ec17508f5021e01280230c7e027c20b827f065e11ec19780250046017e33685e10bc647ac1224025804a01fa027c561250900961418111004618fc012860b15de027ca0f842715d50096027821311be07440e4802500460dbc1b3805f010e132430e94df02aa0fec251811c8427084c239423989ba1b2a109c04f004a08e4314868f069e1c4c1b1857b0426017c36a83f10d56186c69586d50dda200c3da852307de1074a2486aa84730094119c60b1ad5084e8729075037e411a0dec9cf13990096011802500ff027c46f404f80fe164c14088df00fe07440de804f03ff055403741bd839207441f3811d010e09e431684270df1021e0de906280ff0a0403f866f103e07f203fc0230502072431d81d10bc2021c088815526f600b420b866d08f616b4a37805d00fd07f68319085049643220f0c4f1093e25c208ed0c3023a41da0e4c1c920c6505486241d184d6132c831408782224dec043921104d60abc80b409ba3564a52037c06f0e521bf202fd07d20a206fc87640258c7a11ca011c025013e12941e2805f03fa008cab981d10352026c0f3836f06ce11c4102409b804a017c011809f078a55cc0e88b03094a1c7c00180311612026a0e9c239095506ae2be85830e8651ec1d040c380b20594a69409b83c2431485b81e31c5902160e9902d1c5a076c862405f804606ac012809b010a0d9c04f81e700be0dbc162820480bf026c01180c30b0206ac01281e90aaa00941e2805f0137008c06181ab004a12941db858106ce0d0404d41ab804a06ac3268023018607fc20180850426079c3aa8204842702140d58025096a080a0ffc023004a06ac32680c3078a021446d80370b02064c1fa946f037211d4248831b297907768f5908e810b008c06190b1004a16040428d73040902160118085018506ae061863503ba16bc2d38025004607a446d83b70baa07bc2c08193287e14444a9854509b650dc0dc82a5004a008c0c28463035507760618025004642c40ee8407040907760618635004616040c981dd287e2c24a1b801309b6254a0eec0251b22236a061c0250c8a027c0118025094a07a438f80031611017e01b802303d251b4584402580460774012805f2ae5009601181ff03da1ad40f581bb03ba45d4088809f1e2a15442a7856f0186413c8758e4f004a1cf2061c02303ba45d40ff80c3022207b404f8f150aa215bc2a786b503763bf42df86970b1e1f443da82130fb65284350834107de3c2c36a85f68427017c04f82131ce1030e142805f83fe008c0ee827f00be457c3e5947127b24864061405f83fe184401181eb03da06ec0ee917500be413c88290eb1c9e4424012854f0ade1cf202fc02303ba07fc02f829d03da044413f8611037645d404f8f150aa23bf42a4856f0d2e163c3eb875f046649bc11e42338ba6000416783f31d35030e0c28e9a80bf07fc0ee80230fb61764088861103d607b40dd9175049a06e4001800d00be51bc10a9147081a3c542a88efd0a5a16f42a4856f0d2e163c3e987d70f5e1edc1198643018615ca126c1dd004607fc2ec811104fe18440f681bb22ea14d42b685850b064d042068f150aa23bf42df85490d2e163c3e987d70f5e1edc1198245a5ca08f60c38e9a846707fc088802303da) (ReplayFast.packedGroup 6 0x295a011c025008a01340f58281004a011402681eb006635cc2c28d6f0046083c7188261014a176c029805b0c7e01641a2942d1e16283c7888f150daa50a41eb8efd0d2e34b41de8d1680b7009402280770099016605e951301261012026c02300b20114319804d006650d402d847b013e3c5474d8ed510ae093c785405b80b2011401280230c6618fc20b85e10326013402e809f047901660228285009b01340198023008a50d40128e3100b218fc13f8bfb0222027c6ea8f11283e0ec402d8f110cbe3bf434b8b2f084e2c8a02dd1c724de197c58e84270d1101660228283009a00cc0118045004a38c40888059047e016c04f8efd1e223c5434b86171a5e1b542f8405b847e50d4718831b009e45ec222809f0bca507c2e6840519e501660128033004601640fc404d804a011401181e527a501160128033008a01340328059161242c402d864b102e169446f405b804a01140198023009a016c8c38539232a016458481df041901968c3852b28a5016e277805a809b0094022803300b22c2403290b10326008c026946328d2021422485930e0e192c088946b03064ebc21a81d0809b00cc011804d008a0782032c0450066009440b8bfb013e237c34a8622808b00cc0118045286a01fa026d43511bd011602280e3006501160228033022201349cb847a809b0dbc1b38165295a1192022c023004a00cc02680452566016403281e70d721afca1a91572422237a032c51f0ba1011602685af040600940198059008a0194083802280cb01342d78025006601641b7804500bf0d9c0b28180809b0094019804d03de1a7c0c9802300be513401687b900e1017e012804d03de008c0ff805f0066079c02d851d0d3e19ac0278059008a064c46f85cf23d6075202dc367061a0dbc06188de809b00cc09294e306361a1c01281ad0406008c080804f00b2064c02691df00de028c46f8e29275e1114043841706224934a35805b08f2139c0328ccc80b7013ca09805b0d7e48e40c3405b8a16016c04d85cd08090136019812529c60c6c01281ad0406008c080804f0326477c05188df018611140988479010e554c666804d13590496012803300b207a402280230202041e9d8823c820301641b3836f08e2030c0b288df03d201140c040a38b9e4554083826f082101c635c86bf0fd9014e6b9858300a62c2402286c2806700940518053004601c40f5820f1ae646546b78b0902a216142c181550c7e0a040ef809f02021f7436b887f296a01e409283cb0066355c09041019e223c541408efd0d2e3a6c1b18f0b0daa30440808b3682ab0094051807100ef07ac1414071804a028c011815500e235cc2c0811100ee35cc2959453232a027c46f81fd06cd01c60aa8023022206ac038807788f6074ca34939680e3009405181ef00ee06ac32580230bc20d9c1b7809f03ce014c46f87cd00e217641a194e7075606020d5c02300ee18c404f805080ef055410680a306de0d9c1228155004635ac0e9946900a21c8c222916500ee0ffa0aac0250146014c01181551ae64654584853903bd055601280a300a6064c01181ef03ce01140ff815103561784aad81f103f6055410941ab804a028c02981ef008a079c12681ab07420c6c0dc424d8146009401181ff02a2013c0f3819311be01442e7844523d651ea0ffc05303de011434f81e7032617242c0852723560c6c005807a8147027c05181ff0045028e04f8023014609160128023047f17248a84213823e237a0ffc2050c7e145a0f8c04f08c1077e0c9804f03e247ac362418383be409c1d7818283f74b948e283a083bf07ec71641018cb604040f181d90b76077c78a8f4704a2408a0eac6a5097e07520fec0710bd507ee711821b1c19060e8248183218107e649881b883e346ac34f41dd99da000453341d58da613a400086e314d1026e351851d0135041e0ea92d8804b041c0118025038b17244988606820f008c0ee81070389077601180250c66044404f937b004618c4a38863300a1071601280230c6618c40e241d1961a2c7c3718b1c8307086c851407586f20dec0c1405180a239c202bc5cf0835014677380c71e1d00960128023286a054402885cf032a01d401180250b9e4d04a1a80570c9e35aa03ac04f00e9015e011802500ae07262b28e63023d05560068b8e80af014402b81fb00a2015c01185e3004a173c0ca81c902aa085400c81dd282d05560aa80228393015c028809f03923b9c11f8af080af008c2f18051004a173c0ca863f082e015c03ac5010d3d015ea1a85cf00ae09fc9a0864f08f5015ea1a85cf268211cc3278af080a3008c0128051049a41043aa945504f10146011802503fe008c31d84170c7a074402b80250b9e0654028859d0b620c3410a800d000a00541a383a50046173c31e8215000a0034088946928b606542ac854508a20dbc03d81210ca219541b7812320e220240e580cc80e30d049364051804618ec20b81d100ae00940f880230c7a04442e7939b1aaa516c838819503f20efc1e4859b00ea01c415980510936194406681cb26523a6a0fcd4e1042907c62e79417042907460e880230ab21bd401241d183a2015c01280230b9e06542ac863b082e47ac2d780230b9e065433a41d180ae008c012820d0c7641c40e8859d0b6208340ca80230a221dcc159939b0ba600047878f0d0dd6)))) (q (q (q (ReplayFast.packedGroup 6 0x66c267815e830f01bc37d417189fe19aca1591f906ee0172080c50f00de0402097c06f022f0004ab1410185a20c5c8c5802281e3488427f844d0b5a45bc3358171011247e4924409384d20dca044c01d06ee1062037c09300de03e4a4e8089022d02e613f832281131a3c04440ad89e610b42da87de8127143c0a04089a93a05dc07f80f1115e30d44568b4700ba02e4221801f0bc227d2037c0f9293a05dc07f850f030e01bc1af80f10222008c187810101721c6404493f680df061c08d80f902ee03fc0378093022101be0c3811b01f205dc07f812f024e12dc4f880ad00de04420c3c0f902ee03ce079811082c3143c06d816082e31a141cf40f9800203e445889930a1e061c23a8171031a043c28c418d81f200044c9850f08ea05c42548c2702764dac61d413f98421b7c3728c9c81f306341a18143027e03e428683150d660c140c785d90119063e04f80cd01da03940c787ef1d06317c19d8bac831f1fbc60c418d8a1e063c07c813f0a1e06a40d592b3031a197406680e5259e109c0a08c2a8357044428780db18262bd43238c2a835303e4254818d019a03940b0813b26d6317c36f8c5a82c3156c61b410993fe3092080c1010dbe042209fc34501f2143c0b080df027e486433380a504be019c0d39427084e154a0d3c23518b904fe0b0850f027e063e08b81418222036e00f80da827f03e4287813f238e00a408880230d2a0c3c130814082c3042c1a280f903121a1cabb813f0572033401480e50fde058438d921904c2029471885fd0d4a12fc624416182c20626287935482c303e4287813f0052008c34a826102220a0c187831b0283050461440dfa66a09fc06f4149a56616bc13f8b5b0ad2396422180030372524a07cc14906860c540b089a312fa267c36d89a1266a199c4ae80f9131e069419d809f1d91052628789910292259c00f8022830700040bfc6df188d05c600080e101ca0baa0b0c6df1345057e340833b2b8d0556339891c829b26440a4c30f12cd050648294032a2904e627a83b882630e4c1e14125804a573a087c2d9031104263728cc2820f4dec1f68fe28203330436d8cbe81f32fec0d881092539038e1a1836681b70c3c01140c3810a4b5c4828cc4817f211400088fe815b03fc0449193024d026ea5081410421024e044806e810b127ca22405b89e225c2012c05b063a0092041d1ef019901be1318e9480b701bc0008c47010a00948df817f25da0094037808501261bec8df817f00020c2402d88d70106197461f8001184e30e409d820880b7000460a805b153d020e0008b49013e1acc8df817f0d0e49bc46b81030d8204e40418285299a310a041d28d09fa10ac320808281270214037802506124a34207924709fa53b40008b490126000461e854b153d024e0008abb19aa024c6684085804a01bc9188085031a48c400083090df630fc0198001018502169188025031a02140378025246203b40b88001187e13f4a768063248e48c4946840f000212ec1848033029a1c9439387a70f26026c0d48c3d029a1c9c3c987250f4e1c843cc844700020f64ae183eb06fa176c2f4862723461a341cb846f00c20f4422f85a90b3e197436386a9249a069c09d88e0813748c427e80010a121acc0a1809f169234f427583d729e20fac4d685db0b8220a2042c6fb00dd01de72a95ba80e3000461f404d89420132037ca31144201bc3708a2c80df28c4510806f004a4a3421b840f144a01c44a692310292289c088807713b60cac05695590e12555203bc4f506fe128402694ff261201ac3c6865d010a0d82038d28d086e491c207894f149a48c44ec832b015a55643849555022101be5108025237e043c0bf8a2501360634946843700de28a4038806906fe289c50e80f900ed01be946843709fa12ec28486870216063c32e8a2900d212b41bf82df00de289a04dd2471445021e3cb83e880ef12b406d952280e30af450e4033800203944c9402584320c240198071004a335c6788a4924622af42a58cdd016207740b08bde804b01c40008a6b00ee01c4019800114d6021c52e923113be0cac52992472a06294452b930b015a1e8439b802502bd021e000923113be0cac25e95a5081e294c03b89df097a491c0588a5114ae0e6405695592552099c3d180fb00c244ac1498a3680e300cc25e8309010e01c466c8a4b2462569455f840f0a9604d466f937901621c9c677870f29922f82038c0332462021c18486d9144230ec54f854b188602c461e405b826a1e22019c09b188a026c4c98071013600cc1848a2101c605bc05f835d06ae309c02d813b2a0604043568c4682034de439084f9187201a469881a71879038e07180bfa48e016a038c09b00660c245208c5f193e04ec36c8cd5248e331403480bf2a0633440388bd6817f05bc0b880e50fe61a4c92b40338136311404d8993013600cc02dcc430db2311a019c09b06122d2461d809f0d6613f428492471442038c0b7844d096202fc245950307c60d744b481430d82016c019886f00d2331c5ea8289199d038e07280c3854e30e2051c001145d026e0008a2f010f00040434093815a04d42628836810f1b745184085a5921b54aac40778dc20772038c6770d4d01be3d2952280cb12f497c405b85e21002026c4f50eed01160638dc8806737346ef82231b9d009650c8a6b0bea) (ReplayFast.packedGroup 6 0x6a450c407d812600a400f81110d9201f404f862115624cd413f83410486458c9ec864528aa07a4a65925c80fb027c0498029003e04447f1827f06c601f407f805280fb024c08880291fc60d8c13f801f051617646a286c91296143c0118231020607bc35980f1011a016c9d386710336085469a93452026085c006800513e252dc096807d226607aa0f7c093022200a47f1836304fe0a2c2878023003e08c408182dd042252849ec926d09fe003429a805b036a066c15c8495225a07ae1d181e79cce08b473a4093803e0444287887f0432008c1b7827f01261f34a2e8d6502bb3a3c1168ea481270dbc13f809f1d2608841cd8e8e803f044400f809303c2057404f81e70c420f1c13f83c483cf078404f80930d92252c0ae8111091e3f8c6a2916505ba5614936827f011a13b49d3819900b607ac1a28a1f129a28143f189d6812705743e681e7013e237c0f0809f02ba1f340f381110c7e507c0f58111013e024ca0f41ebaaee016c2138a2483c3143c963957703c1079e287815d0c42119400381e704fe07cc0f292c7023a487414c94ca83cf143c34a866083c3016c0a541899d5a3b4c0ec8eda82bb0624287815d02950626359831506820444287805b00921134abb84ff03121b2c1709335230a060404f81a706d63504213863f00ae507a05ac2d5043a02d20aec341062a4cd443f81810cce078207fc10306820c5499a86872b02130c2cc80ff057205740da41e18d660c541a0850d0286486415283051a6a50d42ec852d08a9077e74a8e9b044e3a3a073c4b701cd07767f1945d0811075604885d9228e13aa09dd3f71d35039e0739506825f04ec0978a3283a704d48fe938680df01bc4a68a1d262a27920e8c06b132906f6a3c805b127106ce29885390a8614f433d414b829628c20d8c4370f9e09720d6c4fd24f6479421f41ab827e32620d4c49f06a2294a0d2c4a70db6286c51e835114a9066e4f08a8113b9064e425805b127d014e34384c30206235c34d82b90cca5344029418f9462012463b417187be05c20c3d5172aad05c62178d07084a344a0b6ca9b05822ab20b0c5a12ad5057e34284bf2ad105367ae8f4f037e3d2200dc01b15a9052e51586df14590506012834504d904ee0978a07066a28e2097c12f065a0cec51e412f94120cc450d412b837a08ca087ca6f15c60cfc58340e581ca394a084c52f052d0406257854681fb219c41040f18522533a02dc00f00b61fa409a84f3022205b4049c427034d016e007804900b61b6c5574077801e062200dc0f110e9003e049801b062a01dc261859900920334279800f0fde317c55188b5175a22dc19f81352ae2195c90d91ab18aa0c7c624400f80360c54287809300ee038407f80230296130c2cc80cd093e13cc04f8111029206cc31081010212003c44688ab07f222d2007c31501fe130c2cc81490c421acc087826126920d8c33280fd04e604b409585ff129650bc283800f000e46ac03e8b3b063e103c0b688f312e104ae08f80190ee5043e9bd8fe30b9e047c00c805c82130dbc9758e8f211e08b431e8ea4820301245468a9b155e2a8c537815f084e06940568aa51d9610d455040ff89860d0434381030a3e0ae4029c053025901de00d850f0092060443f80ed019a4e3424f804901ca04ac4aa899707f2263a00dc0490126033424f84f301fe130c10c810101c2006c3c187ef2436197422f8c2b1546317c5d687a3027601da080c50f012603fc066849f020204240a08ba718260fe461541018986471c34388d70206147c0968053056e45b4007890a81ff0334080850f0092060410c80ed1efa04242878049030203341b4814d063203fa084c50f0092050454e4101893e0124072812b132225541a88996814f48e434f934523d5024e05380930202033424f810f02120db421886df12f22ee207ec6b304e6123424980fd052e485c02b85fe822f0d8c46f410f86821c6c343810324de4d9415c40a78202143c024818110fe024c0668109014e268c5dc833901ff04d407f92528203058408840938092024a07fc72f2352053a07cc7c1235204d40a740f18db61b7c56d40a78092024c09a86df261e1bfc9cf409395561b7c5574085ab5e165c16f405b955a0126024806f0002311a024c06f0a1e11d407c804909fe016c1c6800100de040436f84b7089a03fc286866b010a050c359810f09d6064c00b81910a7e240447b83e10b5a4acc213843510e20a042364085800223840788ca080b7000407c806f02021b7c024850f08ea029c470817119410126037850f08ea021402d812f0126027c213806f01f200045ec881f051e336c21a804905023bb2049c06f00022d2407c805b025e01bcabd8001010a30542d684270982063c99887c90e2200040af95d7070a30f2042c6db00de000466b8c5700b601bc07c8001033655ec6438bd702be2524668405b8db601bc0008085030e4b5c3e0878f0b2a016c0d48ce480b701bc0c38001010a4b5c3e085950f1e06a45ec806f0002061c04292d70f821e3c2ca80f9022e06a447e8cc911f61f2438887bf0f32109c132809319b62c3c02e85af0c020f748bd840d103e029402d41a9800230e41c482df1016446432e85db09a21b24184856a83371b7c037850f0df1063e03786e6831b14e429e8607082d057e20e80af0bea4cc43df87990ff2)) (q (ReplayFast.packedGroup 6 0x1a1c08182b88017002c0534115801607c206bc00b01ad043600591ea820f002c3b941058016480a081c00b021903fe005924c81fb002c8d540f980161ada078c00b228503ae005854481d308b40748e45037e387a074c1d7038241ca073c5650e61034e0e68eaa817f07640e18ec4816b02d40ec84cc816b405c0e6903c81533c3c04ecf27045a3ae2044c1dd022101de1168eb280bb002c03b801106be0444082808900ba17841a6867f02650226082800b00222d942db834d25c246ba03bc111013e01da043c413136d01de03a87cd027501d60ae8e9a80db01d40368415083a344a03ac41f085210c4686406d9a3e109c6874053804a475a00bc63f091d00460298219002e004403688ad277e22341a1942310a602dc19480ab06c63992036c88d0222081c08881951062508c1878ed4801f01d403b899f00da2aac0078c73004a04440bd9283224630cc51680ed113e0c3c7be407780da2aac007923118e501b603a8c7b001e31cc516806d133e03dc03b84fb010e313ca768c650866316a043c077001e31cc04480e11c020b8c2b3837d145a47bc20784b109f60bbc088813500da267c07b8025074e12b40348c5b013e04c409283751b9a0984116808701a50226516813500da267c044923b18b5022607b800f18e61c843928e5523da056498b8b73014a31943678c4e80ef28b4036899f18f631b444f84f703a60cfc5da406d801e4ff4639400f80ea003c61981110a1e036c516400f80da310c63d86db18f256040078a2c80eb310c036c0011459018e3738a0480bf4f4c0ce80370789010e03680db003b0454502401982b60442009cc41000228aa005c0751196002c009800b016a02741564013815201da005c53d0a82150c29c853128f2002c0db89388017022403b84ff0016006429881112822004c09680430c621f3c4fc801d1cb2041a021c07702a2010c16c88668087054420b812d2822044403b801d020602cc02f836e803b01dc27f80630a160ddc005837b089e1b04094804309a611aa009d411022201dc27f800b003a0064298801305c251940b240b580ee540c031407989fa53b203bc0b500ea02240c9807710921b6c422407780ee02d404494110a7a006402d80bf062a1acc073821500f1039e29e8019042a030e1a18a0c817f044406d88ec816b01dc03a8063086e13f441192472b4a12f404e80b502de05ec4fc80ff107623e447a879d11c502d603184370f9d027603a80010591022603a851080f3018c1bd837900f101de03b892301121b64496408980ea24a203bc5310a7201d42a185410a7a01dca3c808901e200041c1408980c613f4a768025001614f400e80190a62004c08893fd0bca02742ee807b01d61b344a582e10242175c0d080b5018605ec8e6888f031a380c40c840f101a03a440d407780ee018c1bb800b0032004c49c893309fa53b4488837f108e000448193fd013a01ec4fd882680ef01d429e85410a8614e4298850f28f2039c03b884680eb01d404480bf107203f2044c08900ea241c000884a81131b8c044807510b6012441d4089811212a403a83770dc650ac47e88f925ae03e441d408980ea022407fc81d0002203207ec07501fe211c078c381107501d61bb942b00ea03f4aa280f081331acc13940758016006404c806306f614f41bc821500ea01e63e7886702d2103203ac53d003208540058099022214c403a807902cb02d413f81a102420d940b5407980f204b631f8633082d01e629e8019042a022400585390a62396403c85af02920c6c9624079911e0224031800b0a72004c03c81b51c26059421a863b025905960098539036a002c0448079082e4d5c8ef812d8f8e0fda03ac53d0032085400580990222022429c853100260d140dc812d02d201d49ab816500f6524c0d081730c6621020b9c0b506be04820b4c6310c7202d2096c3430016006404c81110112018c285837b089e14c4009841702a219f40b4807b29260684081835f025204ca081c019020e18fc09040b58222002c2988e590265008605a8020818709fc07e4089820646fc06183772856040c005801301124bac093908f03ea03c6078853d0a82150c29c85310379030e08191bf06ee50ac26180630a16521429e85410a8614e429880bf025a05cc000885b11a2241c98794791caa240c3df8349018505ce08191bf0ac504b608191bf017e01242ba4103820605f41bb942b1186016c41941218a7a006410a848e820720cc07fc001116503c62a081b281cf14f42a085430a7214c40e3409386ee404c188407d82160d140b9405391620004418401f83c2007c0818231012600a403e85e3013e04b402983410d661c6c22b952b01be03fc31f86330f9e1dcc34582b5057216140d780590816039c2ec811f0dae0bec0788121011a359c36a8d3b04b2510a090c0290a1e016caa1819b08fa0e8c26b84d90242069c213889481e3143c078805b019a19c44f8839503360e8c7b68f6908b23cd2078c4b72291039ea9586b3060a137415480e72a85014e096807d013e024c014801f0462040c3e688df04fe0d8c31f8633032e014c3e780f1089a0acc25b87730d1609dc15c80bd0b0a0a346b39149119e0b6c36a94431a6504b60498029003e08c4059812d266a0d0493f80f180b6143c078412d812600a431040f183360694066805b1476) (ReplayFast.packedGroup 6 0x3a45804065805e563c2108065010d019e017811100260044247863f0bc2507c08a958f0842021c9b680658a8e307a030c013269200bc893942f0cba00cc088809f07524eb404d926d27b21f3424384970932008c96a91c50d4a10f42c4809d0556563c06d8a2a80b300cc04f80130206016425280e30f99016602f88de809b1accad69394805f00cc0888013005e14341a2801f009a28ac011830f186208c406f80c3028648644ce8b010cce0294138806718ea032c38691ed01ca033422684ff03a90136085834502f6164404f8141266a01f48e583b523361d1c28d80bb0c7e000c0ce848e805f00cc0098069009a05f4a4f943100ca4b0c017836e809b018c034804d248e0164055811104c625345128a3114460cfc0304059809a018c0558069013e016441180bd1cc9016603480330222027c0268135248e13f403180ab04c6142400980b104fe0d8c0948081010601640638199017a0b8469c805680b3123c31f86330c7a56940c4865f090652dc11080591ccd02c6736871b295a528423288de8107018c055810f15f621b457c406b822209c46e8806703a101a603180330222007c0098a2b00460c3c6188341266a2c041388129013e013409a8c7701560cfca588eff1d6e1ccc0eb93c480c301a40b2404d8066044400980b114de01845548aa3009a471c34384bb26ce2a84352865d230a1094035858902720334041949f06ba190431d8152809b01845549247155a01845548033016229bc550804d293e2554040809f0596481a026c0b114de01ac556858d00c22aa45518425002600445538139009a197455280530d92178c0d840b1802600cc557811115464cd4031831906822a7407a89d680c3007c019c0a300c2310409280a300c2310401989930952018c07b8c47264e39543df92d7187500ce0518c3b014600cc009801101621c1c61f40b181460184620849f084e00cc0318a2100922a7c0c280ab07f2162c26a8c1480c300cc05184bb00c230f421b95a480c3491c03180af014630ec5108c3904821e6c3d0878f0e22570c1be8389187e4a0c17180e12bba0d4c4c98179153d00ce0518a21014602c454f8063006630f4057814f188230ec20a832706a60d64384878d01c2018406795c304d20df457b82e3187e0b1c1c440b180c6028c0198c3d015e053c6208c3b248e48c461c8993048201a444087a08067028c0a78c410162028c21b8013248e540c01940b18146053c0588c40806748c4a6c8032829f143c23a412582d22a7a08dc2e10766129208bc5350a7605ba07dc4a9094e2682050d12b0f520282031c111013e2814009806302e62ecc07d8ba7061e045c4be817d1d35045e0318173176603ec5d3830f175a13e400986631d361c840bd8e55151a06349c340fb80c605cc5d981170026061c07d8a8d0682137409280d102362ec2092cbad030e2a341908baf0026045c03180fb0682137409a81731766320c09d817d29da25f45d580f7041612b40348bb106ba0494a488dcc82374ff48f48b7112f9045e502806302e62ecc0c9800f022e053c08d817b29424dfa0c9c013175a027c0a785dd174e1f341878f12829f061c08b806302e62ecc27e86b300a6535c170411780c605cc5d98a8d140a031c5d68321175d03ee0c38a8d174a03ec03181731766004c08b81458d660514029411780c605cc5d98a05030e2a3409a801306324c3439791a927fa25f40a78bb12506034404f8116830f004c0a18a0500c6012408d8bb30b2205ec9d0815507aa24720b9c01300221fdc3f4870700b62812051c00114621b8c51586e10146003a0adc21d02b5029e0cb80a68127024ca1540a38146041e00884bb004a13f408386650cd216640b740a38dba028a083c4bb004a014c36492250d5e041a0b7c10702d703fc3664165884a061a098c1311bcd05761e294d526f500ce0768a21187e30ec61c8389006610947d240c7886e176419e84832b49011606b81a3008a031c6f34131844e379206bc13101ad03a670780b502ba03a40e781e3202905760748e0f1c160734703415382ba05940a98e0882cb08a41158e0c82bb38d470882271c9d054e1168e2c808b011453981a2808b29cc022413d9562515421140c7818e3742098c0c50261035e73980c91cd9004e01280d70432004a06bc025043211d40b7815d02d604d42798165043204f4008830902a61c848d48e550f82241461c84bf188e1b7c987800f182a035cabd85ad0d0e30fc4c98b710d3904f610c813c82d30124510413d82ca04f462286db188d04f60b28219027a30fc0b98169188e0cdc1848a2109e645bc07087f50e5a264c1748c14827b05cc0b481650432288409e8165061215ac61d418d86662ce20b9c15d02df01240b5c165043228820b4c1650432309a0b2c0010dc628c20aec0251552086454f86e3155d04c65398eec8183030409890cf043a42b2098c22b0261030687c90a1043e42fa01ec4fb004a45bc335942b00a61b2401e86b107164c4202ac94b0182015207ac6ad01e9056e10f821b21f23c2c9d89046825b0444234812c82b3501c17687d5281104fe0d5813f192d0546771821d1da1044e08981339ba208746e741138846087476981131cf504c61129086825b0484066412984321882090c1cb108608ac7918f3108b23a2a061c6b30185040e385805e814f))) (q (q (ReplayFast.packedGroup 6 0x868d3882309fa009401080970236047c35c8095090101167698ee5043a3bf2016c5610d21007600e802d004a0d9c0228051018e025c08f87cd012a0be427e84812b490146022801d013e009402c88df0222094c02840598222027c012801d11be0144a2a802d0c5e01148f7856506ce05ec0be813300b208740648ed880b3009446f9455026645dc194868f1d9e3bac7728eed075a1a4c13a8cff027a054416b80c51cda552c04794ad073a06844d3859d01e10116012801d06ce044404f802d0a2a10dc31d804500a3062c04f80511dca08747694051806e1a5c10e8eee808b027c28480970f9a213c6a886971ac100b6012809f078a00b4322864d0baa1454170926c805b027c01284a50abe0f140638097065214240168515022e157c10a926d060202542ce8104805b192415f85d50c1d007600e802c808701dc78240378d2e3b6a016c27f0222027c0128129004200b401780338d2e00c675d82211db500be76982211d6500b604f818a804313f4012850905ba0b844518056803b09fc04f80250c7a13f409486cd05c2561424740198bb2561488b8210802b028c510400d802600cc088800d002a00649e9819d033e4624002852d042a579200cc013291d005604f801300660444006801900ea0054006863f24f5003600e801500660444009817d02f60d8c04f8021094a237c2ed80c7001a00bc21c8137040600b401b89e4801b047c002800d248e01ea017c033003a0d8c00980150222027c01088df02f6031caa5805101ae04c44c5806280430054019801d02f6004c01091db295a00cc00e8013002a008408891db000a047c01885db02fa0344076809f06c605ec0228205086e044c4cc8955132e055c4a6402182fa044406880ed019a473c04f836300220f1409080c70ad23974aa580050062011410a8515022d0076019801306ce00740198015005e0444009827f013e00840bd805900ba1c2c17f804280b30054088809f00c6004c24780c7017a262c026c1e71ce1010e01a940e804303cc019401d8066004c1b4801d004100de035849c804300cc00a817b013e00842e7801324da047c04a9394804300bc019801305fe01bc0318035022209fc31993d3009a3c2c1108ed6803b00540178013003a13f40a293a4803b559c28485cf052a0bf427e8984802b00dc009801500fe016401080370086005400e80330222004c8e7805f23b64ec4a6a80310266018ca568263008a3bac31d8eef03020ebc05993ab189a016c5114059806e00540098236804300dc02180150222004c0108059044e08747d493b11d2501667e582211d2a4ec47d54037806e0054009805905fe018432c86530471018601b8015005e0164009809880bb06740cf800702110166019827f002a0444009836300b24f4c380405980660d8c00a811100260182021c013004500de00e802f069a00dc019801300864cd49e9404380260164021802280b30074017803480870054019811100260164a04827f008501660ad82272049010e01b8015005e00cc088801300c6098c0ac863f0c66013411090ab00b2010c83040599ade2fec71280c51ea50136812905704a2092c7a48bfb203100de00a801d005e00cc0888013006e013401a80c104fe46240118059044a088482a4059a04a08b4856404f80261192026c01d005e0d3201bc015003a00bc019811100260f14270803580c6243c54e8339182500b60339420802b00740178033002600dc13f80630bd61c2c01a802d0f9a173c08f9435002a051c027825f009a2a6c557816d1c85013601780ab029a0ce408c402d806e00cc01a802d04fe1c2c01785d900c600740098023009a024442894a112960552026c01d0222079c05580af1552275c5378aa5015a4a645504035806600dc1b18058805b00cc01b805d009a0d8c8a6802d006a049a026c03301165174a34802f00264534003815509be0b8201bc033022201f48e7805d005e004c031870b04c6072401b8e5d1cb214ac29685a7042a003404581b9040201cc091804c80e704440908391025900de03e870b00ba00740178003000a52b4039803b006e08549a7804525b614d496a81b9040216c421e407d8066044400980630bb2098c037807d05ee0be404f84a528b6047c0468005002a033407794611a96210c35f805680fb1f34044406f806601a6009836680cf09c475781db1ba1017600e818100b1013e31e863300224cf4027917b285e0434181858701f1016604f80330222018c131802f0026013408f80050122476c0ef827f0c6617ac7488e6504ae3a9a026c11100ea1c2c13f8e94803b013401780330026004402c8049143a018c0c786db145e1c1ca47833b019a00744f28129093e01942a385eb129a3f14a4e805c80cb0444030c09f027501660318033022228ac0178c1f009a004c0c7802306760c3c6188343045d013601981110026013413f818f00b228ac011830f01c630c202cc033005e004c00880490db628bc3838149256603340af865d14460214512404d806604a4031804d031e00cc0bb802f00b2307c4ce8b01020231d202cc03302ee00bc02480fb129a27942a38a1c809b004c0088093006601641b1818f00c6044404f81770a1a00bc00980cd00ce17ac2ec806102c60244a5094351a6a0554026800705ce13b4a61831f26da0194054806f0c82) (ReplayFast.packedGroup 6 0x5c00981110d92004400692c7029619ac06d805b1861005634391708003041c008800f00020052008c0170022027c06884fb004a0b8400c848e8023008400880311cb2001400b802509fa008a008c0310042067c37b803509fa00c40088025002e1b2401980270976058201ac02504fe005c1e24021813e0082019c02509fa05aa010c025002e00842474031804a039c00b8025268a14ac0888025013e15440068025091e003c8cb802f8c2e187c797402b853608ea005c00f0e3a05fc0054029a016003a005c0011489002600986c8800300240c18001188100260158029001200bc0388111000213f4946840f004a142461d8001187200442ee837f00aa536404f94891e46357c8bf865d001500be000802b005e002461c8993187e30ec1058627014100be00084b28013027c014802b001200bc018844309c500c62d99114805f13f401280290c2200c42d485b30b3e004401780ff01fa1b342e7828711bd00c6014815f09fa0094008869f0cd203f408880ff0d9a173c2e48030801313f401291772a52001401c80090d9a451c24740098c2200948099529001200bc3328039251a0f048bb815f022203ac70d85cf0063019c30b8030805f009402986c9126203fa015c0290c2200f2014c5ed18fa1b846224027a74e19c42f293728047451c366401f9e363c2c1168eb6803b01646aa4017801a005c0c8806d003a027c10c85e51c3604a42e6801f0126473c0668023079e07cc271917b1cb2535400180050096009c22281711d0e101479482bb0c09009e0bd928d016e1c52011c1111262007c00b812900da386c0c8800f0432024c06680ff239e06ec2f28037003a027c1b38023006607a42d98ef31dd6009c30d837f1dda11140be8053005e265a00fc01700da044449881291c36179410c8037003a027c00f8363239e00a40dd81e929d60e9c0078027808a00cc775802704ea1a4c015815d1cf9009e0198d4b28aa096c02286bf156200bc013917f05ea458a019c61d00663b7a013ceeb1cfa3b8c6e88ec3004e035402383128067187410e8f14805f5154558813d022605d2014c00f004700bc011401f802e0644036893101fe04a470d8219006e007404f800f003e05ec0be8053239e19741b387f103ca07cc0668cff00d60bfc15880290066185c78c4033849e2a3c097898d22722a62014cf071e2a3c74169805c803f0444007806d002e04a470d8219006e027c00f802f0052079403580331e3a3b341238d6a806700cc78c824f1ad500ce30b800e805f00bc10e8f110c323c52017cedf0c323b6a014c09f003e003c0368e1b00473bbc30b8ef2803f24c400b892100d1005e0368037003a027c08885db00520d941b180d900ce01cc36a801f04fe24c40078617006207b401194eb002e35ac12782551d81005e0bd801724d60192011c029003e044400e8365006e027c03680d900ce0d8c13f800f0c2e00c40f681f70c36507c299893101fe17949c28073012616cc1c7844502f605f402980ed0d32010401181450b96051c0534023a97e00d200fc029003e1844141401f8222027c01b801d00520d9403680d900ce0d8c03986d5005e0d3c007863d006200cc2b786ed100a0d5400f8023053a01bc29085c50312163a011c1110062008c0218d6f00c1008e3e2817b1661007e088850f003e008c02f89ef00921f1202fc0431ade017a039cf0b1dae088475b406f8daa1bbc40288030eba1ed43f0824f03120b32014c09f003a00dc01488de80db15642b28037003a027c08880290bc600c40078617038a019a028ca6b009234b201bc05109fa00dc2e78561001a1792032cd2114d6345c0ab8ade80a30074014805080b3352c1138d4280a300342e7800f0bca1564498809f286a01448cb872300b23ca430b8f24803b0074006806d001a0864028801d013e50d40e2806480db50d410c80510a1249ec8d38513035a11fc24184530819019602c87231d41007603281110172086404f801d0221019e0338f1480d73b7c30b8eda80cb08641b7800f00ca159470d8129013e07cc75386171d45019610c806480cf3b7c1108ebe80c300c432f805f80be07641108ed280bf00bc0f18dcc805f00bc77e405d951e2f0caa689aa80b3103c036912902e1010e05a802f017e034a00ec1290275005e04f801d0222009400b802d80863bf200bc02d002e1a3c088802512620164a7594af097201e42e795c900b900c60188f1080b3007400b800f1e06185c0e28f06806f47a43e6402d802e009404f802c803b027c00e8017004a00b619484a511be24c49c285cf01d6156401640198a12113427d8018803b005c3478111004a0074498803702f60164a7591df295e49ac2e7805d817a003c04f86d900ba0b9456680af153101767358e67044239c202cc01d013e005c012803329ae0162019c0330d2e3c42019c0330221016604f869080a317340284037803a027c00b84fd12621a3c01291e5234e06b40e294eb090600dc20692d500a31c0c2b085e4806f044401294350d2e3c4475d8221006d007600e8021804a15da00ec025013e123a00bc01d004a0dbc088809f002e0084754863d00e9008600b801d004a0dbc010863d1d51008600e802506de005c088809f258609fc3478ea9294e157c18095e4802f0074012836f04fe04a400e802524f6027c010801711bd)) (q (ReplayFast.packedGroup 4 0x6400b80030222002417084ff013e003c00d80150091006e00880030222005c04f802d000e0064052921902220d0c00f949d001a35ac09f812b06760b0c028400f8006044400b8011013e001c00d800f0091006e00b8011000e006417084ff001200569d38d34801f003400d80ab1ad5001e00380030222005c04f8033004609fc007801502c2465c01780390b6605c42228042802b12fc98f81710085001e00682830006027c00b80328007027c008800700060064094958104fe4b1a003c00327b6567c00c86b30252013c13f81e50076001c02094ad002a0084963836300963a4c73c8e651d2209240b340158252013c00c86b3008252b4002827f039217649a780350e460d8c0144007809e00ec0038005003200740e482fb05e60024022801519fd007600c8047258e00f40259593052d004e009801c8093004c026401f8026007a016c0130059011e00980c2808b004c0aa4043802602a2020c013275900f6009811c8073004c2a8403780260f1201ac0130bfd00ce00984a48063004ca2d402b8026237a013c0130d95009600986cc8047004c247402180260bfa001c0170026252c00c871b002600643598111239e000c181917d0c1a13fc06680dd0241000e00983c500320d0c2328003000a08549a785350372018ca56802a8033) (ReplayFast.packedGroup 2 0x111013e000c000800b001200ca000c001001a002c8208025228e001402740018006027c003804f007e1fc401b8565001a002c2f286b1004e00049d34003801a000a005c4fd000d002601580310026015a001c0030509001e006800b0007000c00b8007013e008a003c011000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29639 : (runProg 6 (evenMask 217) (s29639,get4 s29639 0) p29639).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 27] [40] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 15] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 30] [40] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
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
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  intro h6 h8 h16 h26 h64 h72 h78 h86 h87 h90 h92 h102 h126 h127
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29639 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3886,(R Z7366 u16 16),(R u1 Z18 1)⟩,⟨(R Z1040 u92 92),(R (R Z5099 u78 78) u86 86),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2035,(R Z5573 u87 87),Z2035,Z2035⟩,⟨Z2816,(R Z6773 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R Z192 u72 72),(R Z4324 u86 86),Z7552,(R Z192 u72 72)⟩,⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z5214 u86 86) u102 102),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2227 107),Z5657,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u43 Z3018 43),(R Z6908 u6 6),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u107 Z547 107),Z4574,Z7783,(R u107 Z547 107)⟩,⟨Z1514,(R (R Z5347 u26 26) u90 90),Z1514,Z1514⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5803,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3351,(R (R Z6994 u6 6) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4970 u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1743,(R (R Z5480 u86 86) u127 127),Z1743,Z1743⟩,⟨(R u113 Z2614 113),(R Z6194 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3651,(R Z7181 u16 16),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,(R Z4092 u102 102),(R Z7413 u92 92),Z35⟩,⟨Z1100,(R (R (R Z5117 u26 26) u78 78) u90 90),Z1100,Z1100⟩,⟨Z2060,(R (R Z5594 u26 26) u90 90),Z2060,Z2060⟩,⟨Z2852,Z6806,Z2852,Z2852⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R Z4402 u87 87),Z7597,(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1365,(R (R Z5238 u26 26) u90 90),Z1365,Z1365⟩,⟨(R u43 Z2244 43),Z5713,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R (R Z3101 u92 92) u128 128),(R (R Z6926 u6 6) u16 16),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z596,(R Z4632 u102 102),Z596,Z596⟩,⟨Z1577,(R Z5392 u102 102),Z1577,Z1577⟩,⟨(R u49 Z2491 49),(R Z5851 u127 127),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3451,(R Z7016 u6 6),Z3451,Z3451⟩⟩,⟨⟨(R Z932 u86 86),(R (R Z4988 u26 26) u90 90),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u107 Z1827 107),(R (R Z5505 u86 86) u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2663,Z6402,Z2663,Z2663⟩,⟨Z3688,(R Z7249 u92 92),Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z87,(R Z4166 u78 78),(R Z7448 u92 92),Z87⟩,⟨Z1156,(R (R Z5149 u78 78) u102 102),Z1156,Z1156⟩,⟨(R (R Z2099 u72 72) u102 102),(R (R Z5612 u26 26) u90 90),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,⟨Z2885,(R Z6842 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4451 u26 26) u90 90),Z7653,(R Z352 u87 87)⟩,⟨Z1422,Z5279,Z1422,Z1422⟩,⟨(R u107 Z2277 107),(R Z5749 u127 127),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u126 Z3202 126),(R Z6946 u6 6),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u109 Z659 109),Z4712,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1599,(R (R Z5428 u86 86) u87 87),Z1599,Z1599⟩,⟨(R u113 Z2518 113),(R (R Z6040 u6 6) u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3500,(R Z7060 u16 16),Z3500,Z3500⟩⟩,⟨⟨Z992,Z5043,Z992,Z992⟩,⟨Z1875,(R Z5527 u87 87),Z1875,Z1875⟩,⟨(R u49 Z2688 49),Z6614,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3759,(R (R Z7310 u16 16) u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4232,Z7493,Z141⟩,⟨Z1201,(R Z5183 u78 78),Z1201,Z1201⟩,⟨Z2201,(R (R Z5632 u26 26) u90 90),Z2201,Z2201⟩,⟨(R (R Z2971 u26 26) u62 62),Z6871,(R (R Z2971 u26 26) u62 62),(R (R Z2971 u26 26) u62 62)⟩⟩,⟨⟨Z459,Z4514,Z7702,Z459⟩,⟨Z1487,(R (R (R Z5314 u26 26) u86 86) u90 90),Z1487,Z1487⟩,⟨(R u109 Z2323 109),Z5774,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3273 64),(R Z6969 u6 6),(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩,⟨⟨Z750,Z4946,Z750,Z750⟩,⟨Z1654,(R Z5447 u86 86),Z1654,Z1654⟩,⟨(R u113 Z2553 113),(R Z6082 u6 6),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3589,Z7137,Z3589,Z3589⟩⟩,⟨⟨Z1008,(R (R Z5072 u78 78) u127 127),Z1008,Z1008⟩,⟨(R Z1939 u102 102),(R (R Z5550 u87 87) u127 127),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u126 Z2762 126),(R Z6728 u6 6),(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3823,(R Z7335 u16 16),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3934,(R Z7377 u16 16),(R u65 Z22 65)⟩,⟨Z1045,(R (R Z5104 u78 78) u87 87),Z1045,Z1045⟩,⟨Z2046,(R Z5578 u87 87),Z2046,Z2046⟩,⟨(R Z2836 u87 87),Z6781,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4366 u86 86) u127 127),Z7573,(R u65 Z225 65)⟩,⟨Z1270,(R Z5219 u86 86),Z1270,Z1270⟩,⟨(R u107 Z2232 107),(R Z5672 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3041 107),(R Z6912 u6 6),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4592 u102 102),Z7791,(R u107 Z556 107)⟩,⟨Z1519,(R Z5362 u127 127),Z1519,Z1519⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5810 u127 127),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3392,(R (R Z6999 u6 6) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4975 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1755,(R (R (R Z5487 u86 86) u102 102) u127 127),Z1755,Z1755⟩,⟨Z2628,(R Z6236 u16 16),Z2628,Z2628⟩,⟨Z3656,(R Z7186 u16 16),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4112,Z7419,(R u1 Z43 1)⟩,⟨Z1108,(R (R (R Z5121 u26 26) u78 78) u90 90),Z1108,Z1108⟩,⟨(R u8 Z2065 8),(R (R Z5599 u26 26) u90 90),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R u64 Z2857 64),Z6815,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u8 Z307 8),(R (R Z4420 u87 87) u127 127),Z7602,(R u8 Z307 8)⟩,⟨Z1397,(R (R Z5242 u26 26) u90 90),Z1397,Z1397⟩,⟨(R u43 Z2249 43),(R Z5724 u127 127),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3105,(R (R Z6930 u6 6) u16 16),Z3105,Z3105⟩⟩,⟨⟨Z613,(R Z4640 u102 102),Z613,Z613⟩,⟨Z1581,Z5405,Z1581,Z1581⟩,⟨(R u49 Z2505 49),Z5863,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3456,(R Z7024 u6 6),Z3456,Z3456⟩⟩,⟨⟨Z959,Z5006,Z959,Z959⟩,⟨Z1838,(R (R (R Z5511 u26 26) u87 87) u90 90),Z1838,Z1838⟩,⟨Z2668,Z6450,Z2668,Z2668⟩,⟨Z3712,(R Z7294 u16 16),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4180 u78 78),Z7454,(R u1 Z92 1)⟩,⟨Z1160,(R Z5154 u78 78),Z1160,Z1160⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R Z5617 u26 26) u90 90) u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2890 u128 128),Z6849,(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u8 Z372 8),(R (R Z4458 u26 26) u90 90),Z7657,(R u8 Z372 8)⟩,⟨Z1432,Z5292,Z1432,Z1432⟩,⟨(R u45 Z2301 45),Z5755,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R u126 Z3206 126) u128 128),(R Z6951 u6 6),(R (R u126 Z3206 126) u128 128),(R (R u126 Z3206 126) u128 128)⟩⟩,⟨⟨(R Z665 u78 78),(R (R Z4906 u78 78) u86 86),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1621 u127 127),(R (R (R Z5433 u26 26) u86 86) u90 90),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2523 49),(R Z6052 u6 6),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3527,Z7074,Z3527,Z3527⟩⟩,⟨⟨Z996,Z5048,Z996,Z996⟩,⟨Z1883,(R Z5535 u87 87),Z1883,Z1883⟩,⟨(R u113 Z2708 113),(R Z6713 u6 6),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3764,(R Z7318 u16 16),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4244,Z7507,(R u8 Z159 8)⟩,⟨(R u8 Z1207 8),(R (R Z5189 u78 78) u127 127),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2205,(R (R (R Z5637 u26 26) u90 90) u127 127),Z2205,Z2205⟩,⟨(R u126 Z2983 126),(R Z6887 u6 6),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4530,(R Z7736 u92 92),(R (R Z506 u78 78) u90 90)⟩,⟨Z1494,(R Z5330 u87 87),Z1494,Z1494⟩,⟨(R u109 Z2327 109),Z5780,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3283 64),(R Z6974 u6 6),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨Z764,(R Z4954 u86 86),Z764,Z764⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5453 u86 86) u127 127),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2557 113),(R Z6108 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3595,Z7145,Z3595,Z3595⟩⟩,⟨⟨Z1019,(R Z5082 u78 78),Z1019,Z1019⟩,⟨(R Z1966 u6 6),(R Z5555 u87 87),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨Z2795,Z6739,Z2795,Z2795⟩,⟨Z3843,(R Z7341 u16 16),Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4060,(R Z7392 u16 16),(R u65 Z26 65)⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R Z5108 u78 78) u87 87),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z2050,(R (R Z5585 u87 87) u127 127),Z2050,Z2050⟩,⟨Z2840,Z6789,Z2840,Z2840⟩⟩,⟨⟨(R u65 Z232 65),(R Z4376 u87 87),(R Z7578 u92 92),(R u65 Z232 65)⟩,⟨Z1293,(R Z5224 u87 87),Z1293,Z1293⟩,⟨(R u107 Z2236 107),Z5687,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u64 Z3063 64),(R (R Z6918 u6 6) u16 16),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z568,Z4608,Z7815,Z568⟩,⟨Z1533,Z5377,Z1533,Z1533⟩,⟨(R Z2457 u16 16),(R Z5820 u102 102),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3399,(R Z7004 u6 6),Z3399,Z3399⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4980 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1779 u102 102),(R (R Z5493 u86 86) u127 127),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2651,(R Z6280 u16 16),Z2651,Z2651⟩,⟨Z3674,Z7207,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4138 u26 26) u78 78) u90 90),Z7428,(R u65 Z64 65)⟩,⟨(R Z1119 u6 6),(R (R (R (R Z5126 u26 26) u78 78) u90 90) u127 127),(R Z1119 u6 6),(R Z1119 u6 6)⟩,⟨(R u8 Z2069 8),(R (R Z5603 u26 26) u90 90),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2869,Z6823,Z2869,Z2869⟩⟩,⟨⟨Z320,(R (R Z4430 u26 26) u90 90),Z7630,Z320⟩,⟨(R Z1407 u92 92),Z5247,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2269 107),(R (R Z5731 u102 102) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z6935 u6 6),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R Z617 u92 92),Z4676,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1585,(R Z5411 u127 127),Z1585,Z1585⟩,⟨(R u113 Z2509 113),(R Z5953 u6 6),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3463,(R Z7032 u6 6),Z3463,Z3463⟩⟩,⟨⟨(R Z983 u87 87),Z5024,(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1856,(R (R (R Z5515 u26 26) u87 87) u90 90),Z1856,Z1856⟩,⟨Z2673,Z6464,Z2673,Z2673⟩,⟨Z3721,(R Z7300 u16 16),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4200 u87 87),Z7458,(R u65 Z116 65)⟩,⟨Z1164,(R Z5162 u78 78),Z1164,Z1164⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5622 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2921 113),Z6853,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4476,Z7665,(R (R u8 Z378 8) u16 16)⟩,⟨Z1466,Z5300,Z1466,Z1466⟩,⟨(R u45 Z2310 45),(R Z5761 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6960 u6 6),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4915 u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u64 Z1632 64),(R (R (R Z5437 u26 26) u86 86) u90 90),(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R u49 Z2527 49),(R (R Z6062 u6 6) u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3540,Z7098,Z3540,Z3540⟩⟩,⟨⟨Z1000,(R Z5055 u127 127),Z1000,Z1000⟩,⟨Z1887,(R Z5539 u87 87),Z1887,Z1887⟩,⟨(R u113 Z2718 113),(R Z6719 u6 6),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3793,(R Z7324 u16 16),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z176,Z4274,(R Z7526 u92 92),Z176⟩,⟨(R u8 Z1213 8),Z5196,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2214 43),(R (R (R Z5642 u26 26) u90 90) u127 127),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2996 u90 90),(R Z6892 u6 6),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4550 u127 127),(R Z7744 u92 92),(R (R Z511 u78 78) u90 90)⟩,⟨Z1501,(R Z5337 u87 87),Z1501,Z1501⟩,⟨(R u45 Z2331 45),(R Z5787 u127 127),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 (R Z3290 u62 62) 64),(R Z6978 u6 6),(R u64 (R Z3290 u62 62) 64),(R u64 (R Z3290 u62 62) 64)⟩⟩,⟨⟨Z774,(R Z4959 u86 86),Z774,Z774⟩,⟨Z1678,(R Z5460 u86 86),Z1678,Z1678⟩,⟨(R u49 Z2579 49),(R Z6132 u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3618,Z7160,Z3618,Z3618⟩⟩,⟨⟨Z1027,(R (R (R (R Z5089 u26 26) u78 78) u86 86) u90 90),Z1027,Z1027⟩,⟨Z2006,(R (R Z5561 u87 87) u102 102),Z2006,Z2006⟩,⟨Z2804,Z6758,Z2804,Z2804⟩,⟨Z3861,(R (R Z7353 u16 16) u92 92),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4076,Z7403,(R u65 Z30 65)⟩,⟨(R Z1094 u87 87),(R (R Z5112 u78 78) u87 87),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2055,(R (R (R Z5590 u26 26) u90 90) u102 102),Z2055,Z2055⟩,⟨Z2847,Z6798,Z2847,Z2847⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R Z4384 u87 87),(R Z7590 u92 92),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨(R Z1305 u90 90),(R (R Z5234 u87 87) u127 127),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R u107 Z2240 107),Z5699,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3080,(R (R (R Z6922 u6 6) u16 16) u92 92),Z3080,Z3080⟩⟩,⟨⟨(R Z588 u16 16),(R Z4620 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1572,(R Z5382 u102 102),Z1572,Z1572⟩,⟨(R Z2484 u128 128),Z5839,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3433,(R Z7011 u6 6),Z3433,Z3433⟩⟩,⟨⟨Z883,(R (R Z4984 u26 26) u90 90),Z883,Z883⟩,⟨(R u43 Z1789 43),(R Z5499 u86 86),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2659,Z6320,Z2659,Z2659⟩,⟨Z3680,Z7229,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4148 u78 78),(R Z7434 u92 92),(R u65 Z68 65)⟩,⟨Z1152,(R (R Z5137 u78 78) u127 127),Z1152,Z1152⟩,⟨Z2092,(R (R Z5608 u26 26) u90 90),Z2092,Z2092⟩,⟨Z2876,Z6830,Z2876,Z2876⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4444 u26 26) u90 90),(R Z7644 u92 92),(R Z348 u72 72)⟩,⟨(R Z1411 u92 92),(R Z5267 u127 127),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2273 107),Z5740,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 Z3189 126),(R Z6940 u6 6),(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨(R u45 Z627 45),Z4696,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨Z1589,(R (R (R (R Z5418 u26 26) u86 86) u87 87) u90 90),Z1589,Z1589⟩,⟨(R u113 Z2513 113),(R Z6030 u6 6),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3489,(R Z7054 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R Z988 u87 87),(R Z5033 u102 102),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1863,(R (R (R (R Z5520 u26 26) u87 87) u90 90) u127 127),Z1863,Z1863⟩,⟨Z2677,Z6488,Z2677,Z2677⟩,⟨Z3737,(R Z7304 u16 16),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4208,Z7474,(R u65 Z126 65)⟩,⟨Z1168,(R Z5178 u78 78),Z1168,Z1168⟩,⟨Z2175,(R (R (R Z5627 u26 26) u90 90) u102 102),Z2175,Z2175⟩,⟨(R u113 Z2937 113),Z6863,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z429,Z4496,Z7685,Z429⟩,⟨Z1472,(R Z5306 u127 127),Z1472,Z1472⟩,⟨(R u109 Z2314 109),(R (R Z5767 u102 102) u127 127),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3269 64),(R Z6965 u6 6),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z746 u16 16),Z4932,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u64 Z1640 64),(R (R (R (R Z5442 u26 26) u86 86) u90 90) u127 127),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u113 Z2549 113),(R Z6070 u6 6),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3575,Z7119,Z3575,Z3575⟩⟩,⟨⟨Z1004,(R Z5064 u78 78),Z1004,Z1004⟩,⟨(R u45 Z1892 45),(R Z5545 u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2726 113),(R Z6724 u6 6),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3799,(R Z7329 u16 16),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z4300,Z7534,(R Z188 u72 72)⟩,⟨(R u8 Z1220 8),(R Z5207 u127 127),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2223 43),(R (R Z5647 u26 26) u90 90),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u43 Z3009 43),(R (R Z6901 u6 6) u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4560 u102 102),Z7772,(R u43 Z522 43)⟩,⟨Z1507,(R (R Z5343 u26 26) u90 90),Z1507,Z1507⟩,⟨(R u45 Z2338 45),(R Z5793 u102 102),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3325,(R Z6983 u6 6),Z3325,Z3325⟩⟩,⟨⟨Z810,(R Z4963 u86 86),Z810,Z810⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5474 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2602 113),Z6160,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3637,(R Z7177 u16 16),Z3637,Z3637⟩⟩,⟨⟨(R Z1036 u92 92),(R (R Z5095 u78 78) u86 86),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2021,(R Z5566 u87 87),Z2021,Z2021⟩,⟨Z2809,(R Z6767 u16 16),Z2809,Z2809⟩,⟨Z3880,(R (R Z7360 u16 16) u92 92),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3887,(R Z7367 u16 16),(R u65 Z19 65)⟩,⟨(R Z1041 u92 92),(R (R (R Z5101 u78 78) u86 86) u127 127),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2038,(R Z5574 u87 87),Z2038,Z2038⟩,⟨Z2819,(R Z6775 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z4340 u86 86) u102 102),(R Z7568 u92 92),(R Z193 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R Z5215 u86 86),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2228 107),Z5660,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u107 Z3028 107),(R Z6909 u6 6),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u107 Z548 107),Z4576,Z7784,(R u107 Z548 107)⟩,⟨Z1515,(R (R Z5348 u26 26) u90 90),Z1515,Z1515⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5804,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3352,(R (R Z6996 u6 6) u92 92),Z3352,Z3352⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z4971 u87 87) u102 102),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1744,(R (R Z5482 u86 86) u102 102),Z1744,Z1744⟩,⟨(R u113 Z2616 113),Z6202,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3652,(R Z7183 u16 16),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4100,Z7414,(R u1 Z37 1)⟩,⟨Z1102,(R (R (R Z5118 u26 26) u78 78) u90 90),Z1102,Z1102⟩,⟨Z2061,(R (R Z5595 u26 26) u90 90),Z2061,Z2061⟩,⟨Z2853,Z6809,Z2853,Z2853⟩⟩,⟨⟨(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102),(R Z4404 u87 87),Z7598,(R (R (R (R Z299 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1383,(R (R (R Z5239 u26 26) u90 90) u102 102),Z1383,Z1383⟩,⟨(R u43 Z2246 43),(R Z5717 u102 102),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R Z3102 u92 92),(R (R Z6927 u6 6) u16 16),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z602,(R Z4636 u102 102),Z602,Z602⟩,⟨Z1578,(R Z5394 u102 102),Z1578,Z1578⟩,⟨(R u49 Z2495 49),(R Z5856 u127 127),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3452,(R Z7018 u6 6),Z3452,Z3452⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R (R (R Z4990 u26 26) u90 90) u127 127),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u107 Z1828 107),(R (R Z5507 u86 86) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2665,(R Z6412 u92 92),Z2665,Z2665⟩,⟨Z3707,Z7268,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4168 u78 78),(R Z7449 u92 92),(R u1 Z89 1)⟩,⟨Z1157,(R Z5151 u78 78),Z1157,Z1157⟩,⟨(R Z2100 u72 72),(R (R Z5613 u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R Z2887 u128 128),(R Z6843 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4452 u26 26) u90 90),Z7654,(R u8 Z359 8)⟩,⟨Z1423,(R Z5284 u127 127),Z1423,Z1423⟩,⟨(R u107 Z2278 107),(R Z5751 u127 127),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u126 Z3203 126),(R Z6947 u6 6),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4718 u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1601,(R (R (R Z5430 u86 86) u87 87) u127 127),Z1601,Z1601⟩,⟨(R u113 Z2520 113),(R Z6042 u6 6),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3506,(R Z7062 u16 16),Z3506,Z3506⟩⟩,⟨⟨Z993,Z5044,Z993,Z993⟩,⟨Z1876,(R Z5529 u87 87),Z1876,Z1876⟩,⟨(R u49 Z2693 49),Z6616,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3760,(R Z7311 u16 16),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z4234,Z7503,(R u8 Z146 8)⟩,⟨(R u8 Z1204 8),(R Z5184 u78 78),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2202,(R (R Z5633 u26 26) u90 90),Z2202,Z2202⟩,⟨(R (R Z2972 u26 26) u62 62),Z6872,(R (R Z2972 u26 26) u62 62),(R (R Z2972 u26 26) u62 62)⟩⟩,⟨⟨Z463,Z4516,Z7708,Z463⟩,⟨Z1488,(R (R (R Z5327 u26 26) u87 87) u90 90),Z1488,Z1488⟩,⟨(R u109 Z2324 109),Z5775,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3274 64),(R Z6971 u6 6),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨Z752,Z4949,Z752,Z752⟩,⟨Z1659,(R Z5448 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2554 113),(R Z6085 u6 6),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3591,Z7139,Z3591,Z3591⟩⟩,⟨⟨Z1009,(R (R Z5074 u78 78) u87 87),Z1009,Z1009⟩,⟨Z1949,(R (R Z5551 u87 87) u102 102),Z1949,Z1949⟩,⟨(R u126 Z2771 126),(R Z6732 u16 16),(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3825,(R Z7338 u16 16),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3962,(R Z7384 u16 16),(R u65 Z23 65)⟩,⟨Z1057,(R (R Z5105 u78 78) u87 87),Z1057,Z1057⟩,⟨Z2047,(R (R Z5580 u87 87) u127 127),Z2047,Z2047⟩,⟨(R (R Z2837 u87 87) u127 127),(R Z6783 u92 92),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4368 u86 86) u127 127),Z7574,(R u65 Z226 65)⟩,⟨(R Z1278 u26 26),(R (R Z5221 u86 86) u127 127),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2233 107),Z5673,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3045 107),(R Z6913 u6 6),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u107 Z557 107),Z4596,Z7810,(R u107 Z557 107)⟩,⟨Z1521,(R Z5372 u127 127),Z1521,Z1521⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5815 u127 127),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3393,(R Z7001 u6 6),Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4976 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R Z5488 u86 86),Z1771,Z1771⟩,⟨Z2645,(R Z6248 u16 16),Z2645,Z2645⟩,⟨Z3660,Z7190,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4120 u127 127),(R Z7424 u92 92),(R u1 Z44 1)⟩,⟨Z1110,(R (R (R Z5122 u26 26) u78 78) u90 90),Z1110,Z1110⟩,⟨Z2066,(R (R (R Z5600 u26 26) u90 90) u102 102),Z2066,Z2066⟩,⟨(R u64 Z2858 64),(R Z6819 u92 92),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u8 Z308 8),(R (R Z4422 u26 26) u90 90),Z7606,(R u8 Z308 8)⟩,⟨Z1398,(R (R Z5243 u26 26) u90 90),Z1398,Z1398⟩,⟨(R u43 Z2250 43),(R Z5725 u102 102),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u45 Z3119 45),(R Z6932 u6 6),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R Z614 u92 92),(R (R Z4646 u102 102) u127 127),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1582,(R Z5407 u127 127),Z1582,Z1582⟩,⟨(R u113 Z2506 113),(R Z5865 u127 127),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3458,(R Z7027 u6 6),Z3458,Z3458⟩⟩,⟨⟨Z960,(R Z5011 u127 127),Z960,Z960⟩,⟨Z1849,(R (R (R Z5512 u26 26) u87 87) u90 90),Z1849,Z1849⟩,⟨Z2669,(R Z6454 u92 92),Z2669,Z2669⟩,⟨Z3715,(R Z7295 u16 16),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4188 u78 78) u127 127),Z7455,(R u1 Z100 1)⟩,⟨Z1161,(R (R Z5156 u78 78) u127 127),Z1161,Z1161⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5619 u26 26) u90 90),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2891 u128 128),Z6850,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R u8 (R Z374 u6 6) 8) u16 16),(R (R Z4460 u26 26) u90 90),Z7660,(R (R u8 (R Z374 u6 6) 8) u16 16)⟩,⟨Z1433,Z5295,Z1433,Z1433⟩,⟨(R u45 Z2305 45),Z5756,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R (R u126 Z3207 126) u128 128),(R Z6953 u6 6),(R (R u126 Z3207 126) u128 128),(R (R u126 Z3207 126) u128 128)⟩⟩,⟨⟨Z677,(R (R Z4907 u78 78) u87 87),Z677,Z677⟩,⟨(R (R Z1623 u87 87) u127 127),(R (R (R Z5434 u26 26) u86 86) u90 90),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2524 49),(R Z6054 u6 6),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3531,Z7076,Z3531,Z3531⟩⟩,⟨⟨Z997,(R Z5050 u127 127),Z997,Z997⟩,⟨Z1884,(R Z5536 u87 87),Z1884,Z1884⟩,⟨(R u113 Z2712 113),(R (R Z6715 u6 6) u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3765,(R Z7320 u16 16),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z4250 u127 127),Z7513,(R u8 Z160 8)⟩,⟨(R u8 Z1209 8),(R (R Z5191 u78 78) u127 127),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2206,(R (R Z5638 u26 26) u90 90),Z2206,Z2206⟩,⟨(R u126 Z2984 126),(R Z6888 u6 6),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R Z507 u78 78),Z4532,(R Z7737 u92 92),(R Z507 u78 78)⟩,⟨Z1497,(R (R Z5332 u87 87) u102 102),Z1497,Z1497⟩,⟨(R u109 Z2328 109),(R Z5782 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3284 64),(R Z6975 u6 6),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨Z767,(R Z4955 u86 86),Z767,Z767⟩,⟨(R Z1675 u128 128),(R Z5455 u86 86),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2558 113),Z6112,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3598,Z7149,Z3598,Z3598⟩⟩,⟨⟨Z1021,(R Z5083 u78 78),Z1021,Z1021⟩,⟨(R Z1967 u6 6),(R Z5556 u87 87),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2796,Z6742,Z2796,Z2796⟩,⟨Z3847,(R (R Z7343 u16 16) u92 92),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4062 u86 86),Z7399,(R u65 Z27 65)⟩,⟨(R (R Z1090 u86 86) u87 87),(R (R Z5109 u78 78) u87 87),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z2051,(R (R Z5587 u26 26) u90 90),Z2051,Z2051⟩,⟨(R u64 Z2842 64),Z6793,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4378 u87 87),Z7580,(R u65 Z233 65)⟩,⟨(R Z1301 u90 90),(R Z5229 u87 87),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u107 Z2237 107),Z5695,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u64 Z3065 64),(R (R Z6919 u6 6) u16 16),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z579,Z4609,Z579,Z579⟩,⟨(R (R Z1541 u26 26) u62 62),Z5378,(R (R Z1541 u26 26) u62 62),(R (R Z1541 u26 26) u62 62)⟩,⟨Z2472,(R Z5828 u102 102),Z2472,Z2472⟩,⟨Z3401,(R Z7005 u6 6),Z3401,Z3401⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4981 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1780 u102 102),(R Z5494 u86 86),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2652,(R Z6310 u92 92),Z2652,Z2652⟩,⟨Z3675,(R Z7217 u92 92),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4140 u26 26) u78 78) u90 90),Z7429,(R u65 Z65 65)⟩,⟨Z1149,(R Z5127 u78 78),Z1149,Z1149⟩,⟨Z2080,(R (R Z5604 u26 26) u90 90),Z2080,Z2080⟩,⟨Z2870,Z6824,Z2870,Z2870⟩⟩,⟨⟨Z341,(R (R Z4432 u26 26) u90 90),(R Z7633 u92 92),Z341⟩,⟨(R Z1408 u92 92),Z5252,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2270 107),Z5732,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 (R u109 Z3141 109) 126),(R (R Z6936 u6 6) u92 92),(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨Z618,Z4680,Z618,Z618⟩,⟨Z1586,Z5412,Z1586,Z1586⟩,⟨(R u113 Z2510 113),Z5960,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3464,(R Z7037 u16 16),Z3464,Z3464⟩⟩,⟨⟨(R Z984 u87 87),Z5026,(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1858,(R (R (R Z5516 u26 26) u87 87) u90 90),Z1858,Z1858⟩,⟨Z2674,Z6482,Z2674,Z2674⟩,⟨Z3724,(R Z7301 u16 16),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4202 u26 26) u90 90),Z7463,(R u65 Z117 65)⟩,⟨Z1165,(R (R Z5169 u78 78) u102 102),Z1165,Z1165⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z5624 u26 26) u90 90) u127 127),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),Z6857,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R u8 (R Z379 u6 6) 8) u16 16),Z4480,Z7670,(R (R u8 (R Z379 u6 6) 8) u16 16)⟩,⟨Z1468,(R Z5302 u127 127),Z1468,Z1468⟩,⟨(R u45 Z2311 45),(R Z5763 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u64 Z3213 64),(R (R Z6961 u6 6) u92 92),(R u64 Z3213 64),(R u64 Z3213 64)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),(R Z4922 u86 86),(R (R Z695 u6 6) u16 16),(R (R Z695 u6 6) u16 16)⟩,⟨(R u64 Z1634 64),(R (R (R Z5438 u26 26) u86 86) u90 90),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u49 Z2528 49),(R (R Z6064 u6 6) u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3546,Z7099,Z3546,Z3546⟩⟩,⟨⟨Z1001,(R Z5057 u78 78),Z1001,Z1001⟩,⟨Z1888,(R (R Z5541 u87 87) u127 127),Z1888,Z1888⟩,⟨(R u113 Z2719 113),(R (R Z6721 u6 6) u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3794,(R Z7325 u16 16),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z181,Z4276,(R Z7527 u92 92),Z181⟩,⟨(R u8 Z1215 8),Z5197,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2216 43),(R (R Z5643 u26 26) u90 90),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2999,(R Z6895 u6 6),Z2999,Z2999⟩⟩,⟨⟨Z512,(R Z4552 u127 127),(R Z7763 u92 92),Z512⟩,⟨Z1503,(R (R Z5339 u87 87) u127 127),Z1503,Z1503⟩,⟨(R u45 Z2333 45),(R Z5789 u102 102),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,(R Z6979 u6 6),Z3317,Z3317⟩⟩,⟨⟨Z775,(R Z4960 u86 86),Z775,Z775⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5461 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2587 49),Z6140,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3620,(R Z7173 u16 16),Z3620,Z3620⟩⟩,⟨⟨Z1028,(R (R Z5090 u78 78) u86 86),Z1028,Z1028⟩,⟨Z2017,(R (R Z5562 u87 87) u102 102),Z2017,Z2017⟩,⟨Z2805,(R Z6764 u16 16),Z2805,Z2805⟩,⟨Z3866,(R (R Z7354 u16 16) u92 92),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4080,Z7405,(R u65 Z31 65)⟩,⟨Z1096,(R (R (R Z5114 u78 78) u87 87) u127 127),Z1096,Z1096⟩,⟨(R u8 Z2056 8),(R (R Z5591 u26 26) u90 90),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u64 Z2848 64),Z6800,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z4388 u87 87),(R Z7593 u92 92),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1306,(R (R Z5235 u26 26) u90 90),Z1306,Z1306⟩,⟨(R u107 Z2241 107),(R Z5701 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3092,(R (R Z6923 u6 6) u16 16),Z3092,Z3092⟩⟩,⟨⟨Z589,(R Z4624 u102 102),Z589,Z589⟩,⟨Z1574,Z5384,Z1574,Z1574⟩,⟨(R Z2485 u128 128),Z5840,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3434,(R Z7012 u6 6),Z3434,Z3434⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4985 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1807,(R Z5500 u86 86),Z1807,Z1807⟩,⟨Z2660,Z6354,Z2660,Z2660⟩,⟨Z3682,Z7230,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4152 u78 78),Z7436,(R u65 Z69 65)⟩,⟨Z1153,(R Z5145 u78 78),Z1153,Z1153⟩,⟨(R Z2096 u102 102),(R (R (R Z5609 u26 26) u90 90) u102 102),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2878,Z6831,Z2878,Z2878⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R Z4448 u26 26) u90 90),(R Z7648 u92 92),(R (R Z349 u72 72) u87 87)⟩,⟨Z1418,(R Z5269 u102 102),Z1418,Z1418⟩,⟨(R u107 Z2274 107),(R Z5742 u127 127),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3191 126),(R Z6941 u6 6),(R u126 Z3191 126),(R u126 Z3191 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4700,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1590,(R (R Z5419 u86 86) u87 87),Z1590,Z1590⟩,⟨(R u113 Z2515 113),(R Z6032 u6 6),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3493,(R Z7055 u16 16),Z3493,Z3493⟩⟩,⟨⟨Z989,(R (R Z5035 u102 102) u127 127),Z989,Z989⟩,⟨Z1869,(R Z5521 u87 87),Z1869,Z1869⟩,⟨Z2678,(R Z6537 u92 92),Z2678,Z2678⟩,⟨Z3741,(R Z7305 u16 16),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4216,Z7489,(R u65 Z127 65)⟩,⟨Z1169,(R Z5179 u78 78),Z1169,Z1169⟩,⟨Z2176,(R (R (R Z5628 u26 26) u90 90) u102 102),Z2176,Z2176⟩,⟨Z2942,Z6864,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z437 65),Z4498,(R Z7693 u92 92),(R u65 Z437 65)⟩,⟨Z1473,Z5307,Z1473,Z1473⟩,⟨(R u109 Z2315 109),Z5768,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u64 Z3270 64),(R Z6966 u6 6),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4936 u127 127),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u64 Z1643 64),(R Z5443 u86 86),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u113 Z2550 113),(R Z6072 u6 6),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3582,(R Z7128 u92 92),Z3582,Z3582⟩⟩,⟨⟨Z1005,(R Z5067 u78 78),Z1005,Z1005⟩,⟨(R u45 Z1905 45),(R Z5546 u87 87),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2734,(R Z6725 u6 6),Z2734,Z2734⟩,⟨Z3800,(R Z7330 u16 16),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4318 u26 26) u86 86) u90 90),Z7535,(R Z189 u72 72)⟩,⟨(R u8 Z1221 8),(R (R (R Z5209 u26 26) u86 86) u90 90),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2224 43),(R (R (R Z5649 u26 26) u90 90) u127 127),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u43 Z3011 43),(R Z6904 u6 6),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u43 Z531 43),Z4566,Z7773,(R u43 Z531 43)⟩,⟨Z1509,(R (R (R Z5344 u26 26) u90 90) u102 102),Z1509,Z1509⟩,⟨(R u109 Z2356 109),(R (R Z5795 u102 102) u127 127),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3327,(R Z6984 u6 6),Z3327,Z3327⟩⟩,⟨⟨Z813,(R (R Z4965 u86 86) u127 127),Z813,Z813⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5475 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6170 u16 16),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3639,(R (R Z7178 u16 16) u92 92),Z3639,Z3639⟩⟩,⟨⟨(R Z1037 u92 92),(R (R Z5096 u78 78) u86 86),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2022,(R Z5568 u87 87),Z2022,Z2022⟩,⟨Z2810,(R (R Z6769 u16 16) u92 92),Z2810,Z2810⟩,⟨Z3881,(R Z7363 u16 16),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3889,(R Z7373 u16 16),(R u65 Z20 65)⟩,⟨Z1042,(R (R (R (R Z5102 u26 26) u78 78) u87 87) u90 90),Z1042,Z1042⟩,⟨Z2043,(R (R Z5576 u87 87) u127 127),Z2043,Z2043⟩,⟨(R Z2834 u127 127),(R Z6777 u16 16),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4346 u86 86),Z7569,(R u1 Z206 1)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R Z5216 u86 86),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u107 Z2229 107),(R Z5662 u127 127),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u107 Z3033 107),(R Z6910 u6 6),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4580,Z7787,(R u107 Z551 107)⟩,⟨Z1516,(R (R Z5349 u26 26) u90 90),Z1516,Z1516⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5806 u127 127),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3357,(R (R Z6997 u6 6) u92 92),Z3357,Z3357⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4972 u87 87),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1749,(R (R Z5484 u86 86) u102 102),Z1749,Z1749⟩,⟨(R u113 Z2617 113),(R Z6233 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3653,(R Z7184 u16 16),Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,Z7415,(R u1 Z38 1)⟩,⟨Z1104,(R (R (R (R Z5119 u26 26) u78 78) u90 90) u102 102),Z1104,Z1104⟩,⟨(R u8 Z2062 8),(R (R (R Z5597 u26 26) u90 90) u127 127),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u64 Z2854 64),Z6810,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z300,(R Z4408 u87 87),Z7600,Z300⟩,⟨Z1384,(R (R Z5240 u26 26) u90 90),Z1384,Z1384⟩,⟨(R u43 Z2247 43),Z5719,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z6928 u6 6) u16 16),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z609,(R Z4637 u102 102),Z609,Z609⟩,⟨Z1579,(R (R Z5396 u102 102) u127 127),Z1579,Z1579⟩,⟨(R u49 Z2496 49),(R Z5859 u127 127),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3454,(R Z7022 u6 6),Z3454,Z3454⟩⟩,⟨⟨Z941,Z4991,Z941,Z941⟩,⟨Z1833,(R (R (R Z5509 u26 26) u87 87) u90 90),Z1833,Z1833⟩,⟨Z2666,Z6428,Z2666,Z2666⟩,⟨Z3708,Z7272,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4172 u78 78),(R Z7450 u92 92),(R u1 Z90 1)⟩,⟨Z1158,(R Z5152 u78 78),Z1158,Z1158⟩,⟨(R (R Z2101 u72 72) u102 102),(R (R Z5614 u26 26) u90 90),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,⟨(R Z2888 u128 128),(R Z6844 u92 92),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4453 u26 26) u90 90),Z7655,(R u8 Z360 8)⟩,⟨Z1430,(R Z5289 u102 102),Z1430,Z1430⟩,⟨(R u45 Z2299 45),(R Z5753 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u126 Z3204 126),(R (R Z6949 u6 6) u92 92),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u109 Z663 109),(R Z4720 u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1604,(R (R (R Z5431 u26 26) u86 86) u90 90),Z1604,Z1604⟩,⟨(R u113 Z2521 113),(R Z6044 u6 6),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3517,(R Z7065 u16 16),Z3517,Z3517⟩⟩,⟨⟨Z994,(R Z5046 u127 127),Z994,Z994⟩,⟨Z1879,(R Z5533 u87 87),Z1879,Z1879⟩,⟨(R u49 Z2694 49),Z6620,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3761,(R Z7312 u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z4236,Z7504,(R u8 Z152 8)⟩,⟨Z1205,(R (R Z5186 u78 78) u127 127),Z1205,Z1205⟩,⟨Z2203,(R (R Z5634 u26 26) u90 90),Z2203,Z2203⟩,⟨(R u126 Z2973 126),(R (R Z6885 u6 6) u16 16),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨Z472,Z4520,(R Z7733 u92 92),Z472⟩,⟨Z1489,(R Z5328 u87 87),Z1489,Z1489⟩,⟨(R u109 Z2325 109),Z5776,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3281 64),(R (R Z6972 u6 6) u92 92),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨Z758,(R (R Z4952 u86 86) u87 87),Z758,Z758⟩,⟨Z1665,(R Z5449 u86 86),Z1665,Z1665⟩,⟨(R u113 Z2555 113),(R Z6088 u6 6),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3593,Z7140,Z3593,Z3593⟩⟩,⟨⟨Z1016,(R (R (R Z5075 u26 26) u78 78) u90 90),Z1016,Z1016⟩,⟨Z1955,(R Z5552 u87 87),Z1955,Z1955⟩,⟨(R (R Z2783 u86 86) u102 102),Z6733,(R (R Z2783 u86 86) u102 102),(R (R Z2783 u86 86) u102 102)⟩,⟨Z3830,(R Z7339 u16 16),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4052 u78 78),(R Z7385 u16 16),(R u65 Z24 65)⟩,⟨Z1064,(R (R Z5106 u78 78) u87 87),Z1064,Z1064⟩,⟨Z2048,(R Z5581 u87 87),Z2048,Z2048⟩,⟨(R (R Z2838 u87 87) u127 127),Z6784,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4370 u26 26) u87 87) u90 90),Z7575,(R u65 Z227 65)⟩,⟨(R Z1279 u26 26),(R (R (R Z5222 u26 26) u87 87) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2234 107),(R Z5679 u127 127),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3047 u127 127),(R Z6914 u6 6),(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨(R u107 Z558 107),Z4600,Z7812,(R u107 Z558 107)⟩,⟨Z1522,Z5373,Z1522,Z1522⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5818 u102 102),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3394,(R Z7002 u6 6),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4978 u87 87) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R Z5490 u86 86),Z1772,Z1772⟩,⟨Z2648,(R (R Z6253 u16 16) u92 92),Z2648,Z2648⟩,⟨Z3671,(R Z7192 u92 92),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4124 u78 78),Z7425,(R u65 Z62 65)⟩,⟨Z1113,(R (R (R Z5123 u26 26) u78 78) u90 90),Z1113,Z1113⟩,⟨(R u8 Z2067 8),(R (R Z5601 u26 26) u90 90),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u64 Z2860 64),Z6820,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u8 Z309 8),(R (R Z4426 u26 26) u90 90),Z7608,(R u8 Z309 8)⟩,⟨Z1399,(R (R Z5244 u26 26) u90 90),Z1399,Z1399⟩,⟨(R u43 Z2251 43),(R Z5727 u102 102),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3121 45),(R Z6933 u6 6),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4648 u102 102) u127 127),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1583,Z5408,Z1583,Z1583⟩,⟨(R u113 Z2507 113),(R Z5867 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3460,(R Z7029 u6 6),Z3460,Z3460⟩⟩,⟨⟨Z971,Z5017,Z971,Z971⟩,⟨Z1850,(R (R (R (R Z5513 u26 26) u87 87) u90 90) u102 102),Z1850,Z1850⟩,⟨Z2671,(R Z6456 u92 92),Z2671,Z2671⟩,⟨Z3716,(R (R Z7297 u16 16) u92 92),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4194 u86 86),Z7456,(R u1 Z104 1)⟩,⟨Z1162,(R Z5158 u78 78),Z1162,Z1162⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5620 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2892 u128 128),Z6851,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u8 (R Z375 u6 6) 8) u16 16),(R (R (R Z4466 u26 26) u90 90) u127 127),Z7662,(R (R u8 (R Z375 u6 6) 8) u16 16)⟩,⟨(R Z1435 u26 26),(R Z5297 u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2306 45),Z5757,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u126 Z3208 126) u128 128),(R Z6956 u6 6),(R (R u126 Z3208 126) u128 128),(R (R u126 Z3208 126) u128 128)⟩⟩,⟨⟨(R (R Z692 u6 6) u16 16),(R (R (R Z4908 u26 26) u78 78) u90 90),(R (R Z692 u6 6) u16 16),(R (R Z692 u6 6) u16 16)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R (R (R Z5435 u26 26) u86 86) u90 90) u102 102),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2525 49),(R Z6056 u6 6),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3533,Z7086,Z3533,Z3533⟩⟩,⟨⟨Z998,Z5051,Z998,Z998⟩,⟨Z1885,(R Z5537 u87 87),Z1885,Z1885⟩,⟨(R u113 Z2713 113),(R Z6716 u6 6),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3773,(R (R Z7322 u16 16) u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z161,(R Z4252 u127 127),(R Z7522 u92 92),Z161⟩,⟨(R u8 Z1211 8),(R Z5194 u87 87),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R u43 Z2210 43),(R (R Z5639 u26 26) u90 90),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2986,(R Z6889 u6 6),Z2986,Z2986⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4536,(R Z7738 u92 92),(R (R Z508 u78 78) u90 90)⟩,⟨Z1498,(R Z5334 u87 87),Z1498,Z1498⟩,⟨Z2329,Z5783,Z2329,Z2329⟩,⟨(R u64 (R Z3286 u62 62) 64),(R Z6976 u6 6),(R u64 (R Z3286 u62 62) 64),(R u64 (R Z3286 u62 62) 64)⟩⟩,⟨⟨Z772,(R Z4957 u86 86),Z772,Z772⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5458 u86 86),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨Z2575,Z6120,Z2575,Z2575⟩,⟨Z3613,Z7150,Z3613,Z3613⟩⟩,⟨⟨Z1022,(R Z5085 u78 78),Z1022,Z1022⟩,⟨(R Z1969 u6 6),(R (R Z5558 u87 87) u127 127),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2797,Z6752,Z2797,Z2797⟩,⟨Z3849,(R Z7344 u16 16),Z3849,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4064 u86 86),(R Z7401 u92 92),(R u65 Z28 65)⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R Z5110 u78 78) u87 87),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨(R u8 Z2053 8),(R (R Z5588 u26 26) u90 90),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2844,Z6794,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z237 65),(R Z4380 u87 87),(R Z7588 u92 92),(R u65 Z237 65)⟩,⟨(R Z1302 u90 90),(R Z5231 u87 87),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨(R u107 Z2238 107),(R Z5697 u127 127),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3067,(R (R Z6920 u6 6) u16 16),Z3067,Z3067⟩⟩,⟨⟨(R Z586 u16 16),Z4611,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u126 Z1549 126),Z5379,(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨Z2476,(R (R Z5834 u102 102) u127 127),Z2476,Z2476⟩,⟨Z3403,(R Z7006 u6 6),Z3403,Z3403⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4982 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1782 u102 102),(R Z5495 u86 86),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2653,(R Z6312 u92 92),Z2653,Z2653⟩,⟨Z3677,Z7219,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4142 u78 78),Z7430,(R u65 Z66 65)⟩,⟨Z1150,(R Z5132 u78 78),Z1150,Z1150⟩,⟨Z2081,(R (R Z5605 u26 26) u90 90),Z2081,Z2081⟩,⟨Z2872,Z6825,Z2872,Z2872⟩⟩,⟨⟨Z344,(R (R (R Z4438 u26 26) u90 90) u102 102),Z7635,Z344⟩,⟨(R Z1409 u92 92),(R Z5257 u127 127),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2271 107),Z5738,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u109 Z3150 109),(R Z6937 u6 6),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4692 u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1587,(R Z5414 u127 127),Z1587,Z1587⟩,⟨(R u113 Z2511 113),Z6006,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3465,Z7045,Z3465,Z3465⟩⟩,⟨⟨(R Z985 u87 87),(R Z5028 u127 127),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1859,(R (R (R Z5517 u26 26) u87 87) u90 90),Z1859,Z1859⟩,⟨Z2675,Z6484,Z2675,Z2675⟩,⟨Z3733,(R Z7302 u16 16),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4204 u26 26) u90 90),Z7464,(R u65 Z118 65)⟩,⟨Z1166,(R (R (R Z5171 u78 78) u102 102) u127 127),Z1166,Z1166⟩,⟨Z2155,(R (R (R Z5625 u26 26) u90 90) u102 102),Z2155,Z2155⟩,⟨(R u113 Z2930 113),Z6860,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4484 u102 102),Z7673,(R u1 Z414 1)⟩,⟨Z1470,Z5303,Z1470,Z1470⟩,⟨(R u45 Z2312 45),(R Z5764 u102 102),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u64 Z3220 64),(R Z6962 u6 6),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z697 u6 6) u16 16),(R (R Z4924 u26 26) u90 90),(R (R Z697 u6 6) u16 16),(R (R Z697 u6 6) u16 16)⟩,⟨Z1636,(R (R (R Z5439 u26 26) u86 86) u90 90),Z1636,Z1636⟩,⟨(R u49 Z2530 49),(R Z6066 u6 6),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3553,Z7109,Z3553,Z3553⟩⟩,⟨⟨Z1002,(R (R Z5059 u78 78) u87 87),Z1002,Z1002⟩,⟨Z1889,(R Z5542 u87 87),Z1889,Z1889⟩,⟨(R u113 Z2720 113),(R Z6722 u6 6),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3795,(R Z7327 u16 16),Z3795,Z3795⟩⟩⟩,⟨⟨⟨Z182,Z4280,Z7531,Z182⟩,⟨(R u8 Z1217 8),Z5202,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2218 43),(R (R Z5644 u26 26) u90 90),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u43 Z3002 43),(R Z6897 u6 6),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u43 Z516 43),Z4556,Z7769,(R u43 Z516 43)⟩,⟨Z1504,(R (R Z5341 u26 26) u90 90),Z1504,Z1504⟩,⟨(R u45 Z2334 45),(R Z5791 u102 102),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,(R Z6980 u6 6),Z3318,Z3318⟩⟩,⟨⟨Z776,(R Z4961 u86 86),Z776,Z776⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5463 u86 86) u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2588 49),Z6148,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3632,(R Z7175 u16 16),Z3632,Z3632⟩⟩,⟨⟨Z1031,(R (R Z5093 u78 78) u86 86),Z1031,Z1031⟩,⟨Z2018,(R (R Z5563 u87 87) u102 102),Z2018,Z2018⟩,⟨Z2807,(R Z6765 u16 16),Z2807,Z2807⟩,⟨Z3868,(R (R Z7357 u16 16) u92 92),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,Z7406,(R u65 Z32 65)⟩,⟨Z1097,(R (R (R Z5115 u26 26) u78 78) u90 90),Z1097,Z1097⟩,⟨(R u8 Z2058 8),(R (R Z5592 u26 26) u90 90),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u64 Z2849 64),Z6801,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z4392 u87 87) u102 102),(R Z7594 u92 92),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨Z1360,(R (R Z5236 u26 26) u90 90),Z1360,Z1360⟩,⟨Z2242,(R Z5706 u127 127),Z2242,Z2242⟩,⟨(R Z3099 u128 128),(R (R Z6924 u6 6) u16 16),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4626 u102 102),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1575,Z5385,Z1575,Z1575⟩,⟨(R Z2486 u128 128),(R Z5842 u127 127),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3436,(R Z7013 u6 6),Z3436,Z3436⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),(R (R Z4986 u26 26) u90 90),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u107 Z1815 107),(R (R Z5502 u86 86) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2661,Z6356,Z2661,Z2661⟩,⟨Z3683,Z7235,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4156 u78 78),(R Z7444 u92 92),(R u65 Z70 65)⟩,⟨Z1154,(R (R Z5147 u78 78) u127 127),Z1154,Z1154⟩,⟨(R (R Z2097 u72 72) u102 102),(R (R Z5610 u26 26) u90 90),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,⟨Z2879,Z6833,Z2879,Z2879⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R Z4449 u26 26) u90 90),(R Z7649 u92 92),(R (R Z350 u72 72) u87 87)⟩,⟨Z1419,Z5274,Z1419,Z1419⟩,⟨(R u107 Z2275 107),(R Z5746 u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u126 Z3193 126),(R Z6942 u6 6),(R u126 Z3193 126),(R u126 Z3193 126)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4706 u127 127),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1591,(R (R Z5424 u86 86) u87 87),Z1591,Z1591⟩,⟨(R u113 Z2516 113),(R Z6034 u6 6),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3496,(R Z7056 u16 16),Z3496,Z3496⟩⟩,⟨⟨Z990,Z5036,Z990,Z990⟩,⟨Z1870,(R Z5523 u87 87),Z1870,Z1870⟩,⟨Z2681,(R Z6538 u92 92),Z2681,Z2681⟩,⟨Z3756,(R Z7307 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4220,(R Z7491 u92 92),(R u65 Z128 65)⟩,⟨Z1172,(R Z5180 u78 78),Z1172,Z1172⟩,⟨Z2177,(R (R (R Z5629 u26 26) u90 90) u102 102),Z2177,Z2177⟩,⟨Z2946,Z6869,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),Z4500,Z7697,(R u65 Z440 65)⟩,⟨Z1477,(R Z5309 u127 127),Z1477,Z1477⟩,⟨(R u109 Z2316 109),Z5771,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3271 64),(R Z6967 u6 6),(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4939 u26 26) u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1646 u16 16),(R Z5445 u86 86),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u113 Z2551 113),(R Z6073 u6 6),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3583,(R Z7129 u92 92),Z3583,Z3583⟩⟩,⟨⟨Z1006,(R Z5068 u78 78),Z1006,Z1006⟩,⟨(R u109 Z1930 109),(R Z5547 u87 87),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2750,(R Z6726 u6 6),Z2750,Z2750⟩,⟨Z3811,(R (R Z7333 u16 16) u92 92),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4320 u26 26) u86 86) u90 90),Z7536,(R Z190 u72 72)⟩,⟨Z1223,(R Z5210 u86 86),Z1223,Z1223⟩,⟨(R u43 Z2225 43),(R (R (R Z5651 u26 26) u90 90) u127 127),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3015 43),(R Z6905 u6 6),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u107 Z542 107),Z4568,Z7779,(R u107 Z542 107)⟩,⟨Z1510,(R (R Z5345 u26 26) u90 90),Z1510,Z1510⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5796,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3328,(R (R Z6992 u6 6) u92 92),Z3328,Z3328⟩⟩,⟨⟨Z822,(R (R (R Z4966 u26 26) u87 87) u90 90),Z822,Z822⟩,⟨Z1731,(R Z5477 u86 86),Z1731,Z1731⟩,⟨(R u113 Z2605 113),(R Z6171 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3641,(R Z7179 u16 16),Z3641,Z3641⟩⟩,⟨⟨Z1038,(R (R Z5097 u78 78) u86 86),Z1038,Z1038⟩,⟨Z2026,(R Z5569 u87 87),Z2026,Z2026⟩,⟨Z2811,(R Z6770 u16 16),Z2811,Z2811⟩,⟨Z3882,(R Z7364 u16 16),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3890,(R Z7374 u16 16),(R u65 Z21 65)⟩,⟨Z1044,(R (R Z5103 u78 78) u87 87),Z1044,Z1044⟩,⟨Z2044,(R Z5577 u87 87),Z2044,Z2044⟩,⟨(R (R Z2835 u87 87) u127 127),Z6779,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4348 u86 86),Z7570,(R u65 Z221 65)⟩,⟨(R (R Z1253 u72 72) u86 86),(R Z5218 u86 86),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u107 Z2230 107),(R Z5664 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u107 Z3035 107),(R Z6911 u6 6),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4588 u127 127),Z7788,(R u107 Z554 107)⟩,⟨Z1517,(R (R (R Z5351 u26 26) u90 90) u127 127),Z1517,Z1517⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5807,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3359,(R (R Z6998 u6 6) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4973 u87 87),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1754,(R (R Z5485 u86 86) u102 102),Z1754,Z1754⟩,⟨Z2626,(R Z6235 u16 16),Z2626,Z2626⟩,⟨Z3654,(R Z7185 u16 16),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,Z7418,(R u1 Z39 1)⟩,⟨Z1106,(R (R (R Z5120 u26 26) u78 78) u90 90),Z1106,Z1106⟩,⟨(R u8 Z2064 8),(R (R Z5598 u26 26) u90 90),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u64 Z2855 64),Z6812,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u8 Z304 8),(R (R Z4418 u87 87) u127 127),Z7601,(R u8 Z304 8)⟩,⟨Z1385,(R (R Z5241 u26 26) u90 90),Z1385,Z1385⟩,⟨(R u43 Z2248 43),Z5722,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z6929 u6 6) u16 16),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),(R Z4639 u102 102),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1580,Z5397,Z1580,Z1580⟩,⟨(R u49 Z2503 49),(R Z5861 u127 127),(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨Z3455,(R Z7023 u6 6),Z3455,Z3455⟩⟩,⟨⟨Z954,Z5003,Z954,Z954⟩,⟨Z1837,(R (R (R Z5510 u26 26) u87 87) u90 90),Z1837,Z1837⟩,⟨Z2667,Z6440,Z2667,Z2667⟩,⟨Z3710,(R Z7293 u16 16),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4176 u78 78),Z7453,(R u1 Z91 1)⟩,⟨Z1159,(R Z5153 u78 78),Z1159,Z1159⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z5616 u26 26) u90 90) u127 127),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2889,Z6848,Z2889,Z2889⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4455 u26 26) u90 90),Z7656,(R u8 Z363 8)⟩,⟨Z1431,(R (R Z5291 u102 102) u127 127),Z1431,Z1431⟩,⟨(R u45 Z2300 45),Z5754,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R u126 Z3205 126) u128 128),(R Z6950 u6 6),(R (R u126 Z3205 126) u128 128),(R (R u126 Z3205 126) u128 128)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4728 u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1610,(R (R (R Z5432 u26 26) u86 86) u90 90),Z1610,Z1610⟩,⟨Z2522,(R Z6050 u6 6),Z2522,Z2522⟩,⟨Z3519,Z7073,Z3519,Z3519⟩⟩,⟨⟨Z995,Z5047,Z995,Z995⟩,⟨Z1882,(R (R Z5534 u87 87) u102 102),Z1882,Z1882⟩,⟨(R u49 Z2700 49),Z6664,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3763,(R Z7317 u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4240,Z7506,(R u8 Z158 8)⟩,⟨Z1206,(R Z5187 u78 78),Z1206,Z1206⟩,⟨Z2204,(R (R Z5635 u26 26) u90 90),Z2204,Z2204⟩,⟨(R u126 Z2978 126),(R Z6886 u6 6),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z500,(R Z4524 u102 102),(R Z7735 u92 92),Z500⟩,⟨Z1490,(R Z5329 u87 87),Z1490,Z1490⟩,⟨(R u109 Z2326 109),Z5779,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3282 64),(R Z6973 u6 6),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩,⟨⟨Z762,(R (R (R Z4953 u26 26) u86 86) u90 90),Z762,Z762⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5451 u86 86),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2556 113),(R Z6092 u6 6),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3594,Z7142,Z3594,Z3594⟩⟩,⟨⟨Z1018,(R Z5078 u78 78),Z1018,Z1018⟩,⟨(R Z1965 u6 6),(R Z5553 u87 87),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2787,Z6736,Z2787,Z2787⟩,⟨Z3842,(R Z7340 u16 16),Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R Z7390 u16 16),(R u65 Z25 65)⟩,⟨Z1065,(R (R (R Z5107 u78 78) u87 87) u102 102),Z1065,Z1065⟩,⟨Z2049,(R (R Z5583 u87 87) u127 127),Z2049,Z2049⟩,⟨(R (R Z2839 u87 87) u127 127),Z6788,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R Z4372 u26 26) u87 87) u90 90),Z7576,(R u65 Z231 65)⟩,⟨Z1292,(R Z5223 u87 87),Z1292,Z1292⟩,⟨(R u107 Z2235 107),(R (R Z5686 u102 102) u127 127),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3052,(R (R Z6917 u6 6) u16 16),Z3052,Z3052⟩⟩,⟨⟨Z565,Z4604,Z7813,Z565⟩,⟨Z1527,Z5376,Z1527,Z1527⟩,⟨Z2435,(R Z5819 u102 102),Z2435,Z2435⟩,⟨Z3395,(R Z7003 u6 6),Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4979 u26 26) u90 90),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1778 u102 102),(R Z5491 u86 86),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2650,(R Z6261 u16 16),Z2650,Z2650⟩,⟨Z3672,Z7203,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4128 u78 78),Z7426,(R u65 Z63 65)⟩,⟨(R Z1116 u6 6),(R (R (R Z5124 u26 26) u78 78) u90 90),(R Z1116 u6 6),(R Z1116 u6 6)⟩,⟨(R u8 Z2068 8),(R (R Z5602 u26 26) u90 90),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2867,Z6821,Z2867,Z2867⟩⟩,⟨⟨(R u8 Z310 8),(R (R Z4428 u26 26) u90 90),Z7610,(R u8 Z310 8)⟩,⟨Z1400,(R (R (R Z5246 u26 26) u90 90) u127 127),Z1400,Z1400⟩,⟨(R u43 Z2252 43),(R Z5729 u102 102),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),(R Z6934 u6 6),(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R Z616 u92 92),Z4656,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1584,Z5409,Z1584,Z1584⟩,⟨(R u113 Z2508 113),(R Z5870 u127 127),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3462,(R Z7031 u6 6),Z3462,Z3462⟩⟩,⟨⟨Z982,Z5023,Z982,Z982⟩,⟨Z1853,(R (R (R Z5514 u26 26) u87 87) u90 90),Z1853,Z1853⟩,⟨Z2672,Z6462,Z2672,Z2672⟩,⟨Z3719,(R Z7298 u16 16),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4196 u86 86),Z7457,(R u65 Z115 65)⟩,⟨Z1163,(R Z5159 u78 78),Z1163,Z1163⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5621 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u49 Z2902 49),Z6852,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u8 (R Z377 u6 6) 8) u16 16),(R (R (R Z4468 u26 26) u90 90) u127 127),Z7663,(R (R u8 (R Z377 u6 6) 8) u16 16)⟩,⟨Z1438,Z5299,Z1438,Z1438⟩,⟨(R u45 Z2309 45),(R Z5760 u127 127),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u126 Z3209 126),(R Z6959 u6 6),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),(R Z4912 u78 78),(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨Z1625,(R (R (R Z5436 u26 26) u86 86) u90 90),Z1625,Z1625⟩,⟨(R u49 Z2526 49),(R (R Z6061 u6 6) u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3538,Z7087,Z3538,Z3538⟩⟩,⟨⟨Z999,(R Z5053 u127 127),Z999,Z999⟩,⟨Z1886,(R Z5538 u87 87),Z1886,Z1886⟩,⟨(R u113 Z2714 113),(R Z6718 u6 6),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3774,(R Z7323 u16 16),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z165,Z4268,(R Z7523 u92 92),Z165⟩,⟨Z1212,(R (R Z5195 u26 26) u90 90),Z1212,Z1212⟩,⟨(R u43 Z2212 43),(R (R Z5640 u26 26) u90 90),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z2989 126),(R (R Z6891 u6 6) u92 92),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4540,(R Z7741 u92 92),(R (R Z510 u78 78) u90 90)⟩,⟨Z1500,(R Z5335 u87 87),Z1500,Z1500⟩,⟨(R u45 Z2330 45),(R Z5785 u127 127),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3289 64),(R Z6977 u6 6),(R u64 Z3289 64),(R u64 Z3289 64)⟩⟩,⟨⟨Z773,(R (R Z4958 u86 86) u102 102),Z773,Z773⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5459 u86 86),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2576 49),Z6124,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3614,Z7152,Z3614,Z3614⟩⟩,⟨⟨Z1025,(R (R Z5087 u78 78) u127 127),Z1025,Z1025⟩,⟨Z1996,(R (R Z5559 u87 87) u102 102),Z1996,Z1996⟩,⟨Z2801,Z6756,Z2801,Z2801⟩,⟨Z3854,(R Z7345 u16 16),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4072 u26 26) u90 90),Z7402,(R u65 Z29 65)⟩,⟨(R Z1093 u86 86),(R (R Z5111 u78 78) u87 87),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z2054,(R (R Z5589 u26 26) u90 90),Z2054,Z2054⟩,⟨(R u64 Z2845 64),Z6797,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4382 u87 87),(R Z7589 u92 92),(R u65 Z239 65)⟩,⟨(R Z1304 u90 90),(R Z5232 u87 87),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u107 Z2239 107),Z5698,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u64 Z3070 64),(R (R Z6921 u6 6) u16 16),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z587 u16 16),Z4612,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R Z5381 u127 127),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R Z2482 u128 128),(R (R Z5836 u102 102) u127 127),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3432,(R Z7007 u6 6),Z3432,Z3432⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4983 u26 26) u90 90) u102 102),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1784,(R (R Z5498 u86 86) u127 127),Z1784,Z1784⟩,⟨Z2654,Z6318,Z2654,Z2654⟩,⟨Z3679,(R Z7228 u92 92),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4144 u78 78),Z7431,(R u65 Z67 65)⟩,⟨Z1151,(R Z5135 u78 78),Z1151,Z1151⟩,⟨Z2083,(R (R (R Z5607 u26 26) u90 90) u127 127),Z2083,Z2083⟩,⟨Z2873,Z6826,Z2873,Z2873⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (R Z4440 u26 26) u90 90) u102 102),(R Z7643 u92 92),(R (R Z347 u72 72) u87 87)⟩,⟨(R Z1410 u92 92),Z5262,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2272 107),Z5739,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3151 109),(R Z6938 u6 6),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4694,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1588,(R Z5416 u127 127),Z1588,Z1588⟩,⟨(R u113 Z2512 113),Z6008,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3467,(R Z7053 u16 16),Z3467,Z3467⟩⟩,⟨⟨Z986,(R Z5031 u102 102),Z986,Z986⟩,⟨Z1862,(R (R (R Z5518 u26 26) u87 87) u90 90),Z1862,Z1862⟩,⟨Z2676,Z6486,Z2676,Z2676⟩,⟨Z3735,(R Z7303 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4206,Z7465,(R u65 Z125 65)⟩,⟨Z1167,(R Z5175 u78 78),Z1167,Z1167⟩,⟨Z2170,(R (R (R Z5626 u26 26) u90 90) u102 102),Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z6861,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z423 1),Z4492,Z7682,(R u1 Z423 1)⟩,⟨Z1471,Z5304,Z1471,Z1471⟩,⟨(R u109 Z2313 109),(R Z5765 u102 102),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3237,(R Z6963 u6 6),Z3237,Z3237⟩⟩,⟨⟨Z724,Z4931,Z724,Z724⟩,⟨(R u64 Z1638 64),(R (R (R Z5440 u26 26) u86 86) u90 90),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2531 49),(R Z6068 u6 6),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3572,Z7110,Z3572,Z3572⟩⟩,⟨⟨Z1003,(R (R (R Z5060 u26 26) u78 78) u90 90),Z1003,Z1003⟩,⟨Z1890,(R (R Z5543 u87 87) u102 102),Z1890,Z1890⟩,⟨(R u113 Z2725 113),(R Z6723 u6 6),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3797,(R Z7328 u16 16),Z3797,Z3797⟩⟩⟩,⟨⟨⟨Z187,Z4296,Z7533,Z187⟩,⟨(R u8 Z1218 8),Z5205,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2222 43),(R (R (R Z5646 u26 26) u90 90) u127 127),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u43 Z3005 43),(R Z6898 u6 6),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4558 u102 102),Z7771,(R u43 Z519 43)⟩,⟨Z1506,(R (R Z5342 u26 26) u90 90),Z1506,Z1506⟩,⟨(R u45 Z2336 45),(R Z5792 u102 102),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3320,(R (R Z6982 u6 6) u92 92),Z3320,Z3320⟩⟩,⟨⟨Z809,(R Z4962 u86 86),Z809,Z809⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5473 u86 86) u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2591 49),Z6152,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3633,(R Z7176 u16 16),Z3633,Z3633⟩⟩,⟨⟨Z1034,(R (R (R Z5094 u78 78) u86 86) u102 102),Z1034,Z1034⟩,⟨Z2020,(R (R (R Z5565 u87 87) u102 102) u127 127),Z2020,Z2020⟩,⟨Z2808,(R Z6766 u16 16),Z2808,Z2808⟩,⟨Z3875,(R (R Z7358 u16 16) u92 92),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4088,Z7411,(R u65 Z34 65)⟩,⟨Z1099,(R (R (R Z5116 u26 26) u78 78) u90 90),Z1099,Z1099⟩,⟨(R u8 Z2059 8),(R (R Z5593 u26 26) u90 90),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨(R u64 Z2851 64),Z6802,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102),(R Z4400 u87 87),(R Z7595 u92 92),(R (R (R (R Z297 u72 72) u78 78) u86 86) u102 102)⟩,⟨Z1362,(R (R Z5237 u26 26) u90 90),Z1362,Z1362⟩,⟨(R u43 Z2243 43),(R Z5709 u102 102),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z6925 u6 6) u16 16),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4628 u102 102),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1576,(R Z5389 u127 127),Z1576,Z1576⟩,⟨(R u49 Z2490 49),Z5843,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3439,(R Z7014 u6 6),Z3439,Z3439⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R (R Z4987 u26 26) u90 90),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u107 Z1818 107),(R Z5503 u86 86),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2662,Z6372,Z2662,Z2662⟩,⟨Z3684,Z7240,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4160 u78 78) u102 102),(R Z7445 u92 92),(R u65 Z71 65)⟩,⟨Z1155,(R Z5148 u78 78),Z1155,Z1155⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z5611 u26 26) u90 90),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,⟨Z2882,(R Z6839 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R Z4450 u26 26) u90 90),Z7652,(R (R Z351 u72 72) u87 87)⟩,⟨Z1421,(R Z5276 u127 127),Z1421,Z1421⟩,⟨(R u107 Z2276 107),Z5747,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3201 126),(R Z6943 u6 6),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4708 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1592,(R (R Z5425 u86 86) u87 87),Z1592,Z1592⟩,⟨(R u113 Z2517 113),(R (R Z6037 u6 6) u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3498,(R Z7059 u16 16),Z3498,Z3498⟩⟩,⟨⟨Z991,(R Z5041 u127 127),Z991,Z991⟩,⟨Z1873,(R Z5526 u87 87),Z1873,Z1873⟩,⟨(R u49 Z2682 49),(R Z6540 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3758,(R Z7308 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4224 u102 102),Z7492,(R u65 Z130 65)⟩,⟨Z1174,(R (R Z5182 u78 78) u127 127),Z1174,Z1174⟩,⟨Z2178,(R (R (R (R Z5631 u26 26) u90 90) u102 102) u127 127),Z2178,Z2178⟩,⟨(R (R Z2968 u26 26) u62 62),Z6870,(R (R Z2968 u26 26) u62 62),(R (R Z2968 u26 26) u62 62)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4512 u127 127),Z7700,(R u65 Z449 65)⟩,⟨Z1481,(R Z5311 u127 127),Z1481,Z1481⟩,⟨(R u109 Z2317 109),(R Z5773 u127 127),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3272 64),(R Z6968 u6 6),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4944 u102 102),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1653,(R (R Z5446 u86 86) u102 102),Z1653,Z1653⟩,⟨(R u113 Z2552 113),(R Z6074 u6 6),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3585,(R Z7131 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z1007,(R Z5070 u78 78),Z1007,Z1007⟩,⟨(R u109 Z1931 109),(R Z5548 u87 87),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R Z2755 u62 62),(R Z6727 u6 6),(R Z2755 u62 62),(R Z2755 u62 62)⟩,⟨Z3818,(R Z7334 u16 16),Z3818,Z3818⟩⟩⟩,⟨⟨⟨Z191,(R Z4322 u86 86),Z7539,Z191⟩,⟨Z1245,(R Z5213 u86 86),Z1245,Z1245⟩,⟨(R u107 Z2226 107),Z5654,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3016 43),(R (R Z6907 u6 6) u92 92),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u107 Z545 107),Z4572,Z7782,(R u107 Z545 107)⟩,⟨Z1513,(R (R Z5346 u26 26) u90 90),Z1513,Z1513⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5798,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3339,(R (R Z6993 u6 6) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4968 u87 87),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1742,(R Z5478 u86 86),Z1742,Z1742⟩,⟨(R u113 Z2613 113),(R Z6172 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3649,(R Z7180 u16 16),Z3649,Z3649⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z5098 u78 78) u86 86),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2032,(R (R Z5571 u87 87) u127 127),Z2032,Z2032⟩,⟨Z2812,(R Z6772 u16 16),Z2812,Z2812⟩,⟨Z3884,(R Z7365 u16 16),Z3884,Z3884⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29639 ok29639)

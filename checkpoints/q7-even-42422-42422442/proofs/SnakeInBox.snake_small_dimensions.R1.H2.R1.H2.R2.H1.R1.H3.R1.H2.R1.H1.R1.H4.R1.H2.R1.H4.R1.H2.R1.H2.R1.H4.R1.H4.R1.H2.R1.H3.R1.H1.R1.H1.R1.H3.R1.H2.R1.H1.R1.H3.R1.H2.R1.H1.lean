import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s32270 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473729) (lf 90117) (lf 90117)) (node (lf 59926672416811) (lf 116560447045686) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854107422429315212) (lf 76974940848136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136905372803273) (lf 127554489745446) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 2885787659) (lf 3506545) (lf 2885787659) (lf 2885787659)) (node (lf 3691421747) (lf 954862082686615582) (lf 3691421747) (lf 3691421747)) (node (lf 8855446076609906933904) (lf 6567779557548658819084) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192058063) (lf 13960183888) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 88520417976457) (lf 16643981347) (lf 88520417976457) (lf 88520417976457)) (node (lf 4228276267) (lf 9298059838636526469184) (lf 4228276267) (lf 4228276267)) (node (lf 761883) (lf 8707745986390446866446) (lf 761883) (lf 761883)) (lf 9298276040563618513076)) (node (node (lf 99517413531813) (lf 7600833256674315042832) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 1004393987374891044) (lf 1630279) (lf 1630279)) (node (lf 1876163) (lf 127554087092272) (lf 1876163) (lf 1876163)) (lf 14093884496544902529118))) (node (node (node (lf 1597587) (lf 3391821) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 113263120072776) (lf 130303739076749) (lf 130303739076749)) (node (lf 8781650092566125265038) (lf 738665108900970504) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906726091) (lf 1062952877561839658) (lf 15906726091) (lf 15906726091))) (node (node (lf 9887797105876965343236) (lf 3359103) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3557072917) (lf 9150449844055423057960) (lf 3557072917) (lf 3557072917)) (node (lf 8117540287063797563540) (lf 855760899175481356) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 62129722499121) (lf 127557308317776) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 5704687637) (lf 900827139132686376) (lf 5704687637) (lf 5704687637)) (node (lf 4362592311) (lf 9150593983432754987092) (lf 4362592311) (lf 4362592311)) (node (lf 1728715) (lf 846766899831537684) (lf 1728715) (lf 1728715)) (lf 16577880247)) (node (node (lf 127004935774343) (lf 13690830878) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485861384) (lf 1062972118746890278) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7852630117) (lf 747687701318516772) (lf 7852630117) (lf 7852630117)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3473751) (lf 10000375941) (lf 10000375941)) (node (lf 7449600049) (lf 131955220676686) (lf 7449600049) (lf 7449600049)) (node (lf 62128917192781) (lf 882808890184990728) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 1098976173398310960) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 2080514063) (lf 1080971122617221136) (lf 2080514063) (lf 2080514063)) (node (lf 1098981675319574676) (lf 9371954888128416448552) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1777863) (lf 107761535320076) (lf 1777863) (lf 1777863)) (lf 132506990739664)) (node (node (lf 172041) (lf 1135014321366990912) (lf 172041) (lf 172041)) (node (lf 8523341855) (lf 1044957718224109576) (lf 8523341855) (lf 8523341855)) (node (lf 16980386013) (lf 9932505108) (lf 16980386013) (lf 16980386013)) (lf 2056315)) (node (node (lf 57727112241161) (lf 123156577386536) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443753096) (lf 130856849883184) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1892455) (lf 1044925280483147812) (lf 1892455) (lf 1892455)) (lf 3375385))) (node (node (node (lf 4899086345) (lf 3342691) (lf 4899086345) (lf 4899086345)) (node (lf 7583703085) (lf 138555109113976) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573265) (lf 78074720927756) (lf 123709085573265) (lf 123709085573265)) (node (lf 9298240007368016167116) (lf 1099008059235991600) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 26939175854089) (lf 13087801408) (lf 26939175854089) (lf 26939175854089)) (node (lf 1107989974220062870) (lf 8855256909476329340980) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 729173) (lf 747675606690611214) (lf 729173) (lf 729173)) (lf 139104933028083)) (node (node (lf 123158188531856) (lf 105562780467216) (lf 123158188531856) (lf 123158188531856)) (node (lf 1630403) (lf 1004396184921784334) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348688) (lf 1044925284241702948) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 14020088513050675347548)) (node (node (lf 127554691580068) (lf 139649520484396) (lf 127554691580068) (lf 127554691580068)) (node (lf 100344827939109294114947140) (lf 1044957722250641476) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205487820840) (lf 9002866882067200196644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162407)))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 1138821) (lf 1138821)) (node (lf 26941055082509) (lf 138550679928886) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806735) (lf 639585917098639368) (lf 61028331806735) (lf 61028331806735)) (node (lf 9150666052579048063176) (lf 103365501911082) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (node (lf 133602810945683) (lf 954863182198259742) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728707) (lf 8707601870102859120652) (lf 1728707) (lf 1728707)) (node (lf 1144046262788374758) (lf 16376103028) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 720655664502898824) (lf 16912769148) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1414197357364789290) (lf 9371873836529263165504) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1007691) (lf 738678309751390228) (lf 1007691) (lf 1007691)) (lf 9298276040562678857908)) (node (node (lf 125906229469349) (lf 7822320286348798918672) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503843527) (lf 122608164306980) (lf 15503843527) (lf 15503843527)) (node (lf 1892547) (lf 11946688562) (lf 1892547) (lf 1892547)) (lf 115457101795695841518534718))) (node (node (node (lf 2483101701) (lf 3440975) (lf 2483101701) (lf 2483101701)) (node (lf 1062944631225090188) (lf 136352864600136) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 747672308155727880) (lf 53331750412365) (lf 53331750412365)) (node (lf 16040943787) (lf 8707718980185845383210) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121270329483268) (lf 3473791) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915996995749) (lf 8265042157312772997160) (lf 103915996995749) (lf 103915996995749)) (node (lf 729159) (lf 9395634188) (lf 729159) (lf 729159)) (node (lf 13577312605488510795824) (lf 129757942218856) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 116560313360530) (lf 1080958479508570156) (lf 116560313360530) (lf 116560313360530)) (node (lf 4362592287) (lf 9372062998708729348180) (lf 4362592287) (lf 4362592287)) (node (lf 1663131) (lf 747678905225494548) (lf 1663131) (lf 1663131)) (lf 2039929)) (node (node (lf 8486322021408760414342) (lf 16107044894) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147913) (lf 122608164356138) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852564517) (lf 765702099828031524) (lf 7852564517) (lf 7852564517)) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3473755) (lf 13221666949) (lf 13221666949)) (node (lf 7449436199) (lf 123159530176596) (lf 7449436199) (lf 7449436199)) (node (lf 53331750363153) (lf 104462731952136) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104127639725) (lf 129754989428784) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 81605370651179753903570950) (lf 1335326) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 4228309043) (lf 7527172396562072010796) (lf 4228309043) (lf 4228309043)) (node (lf 1728663) (lf 9003074034455920082956) (lf 1728663) (lf 1728663)) (lf 16443662515)) (node (node (lf 253979) (lf 1135019269370642508) (lf 253979) (lf 253979)) (node (lf 17047224511) (lf 122606285062156) (lf 17047224511) (lf 17047224511)) (node (lf 1135030266232471756) (lf 1098981673104474132) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 17114833147)) (node (node (lf 2751766537) (lf 139649252048936) (lf 2751766537) (lf 2751766537)) (node (lf 15772262603) (lf 130856850522222) (lf 15772262603) (lf 15772262603)) (node (lf 16577798375) (lf 846774597486788644) (lf 16577798375) (lf 16577798375)) (lf 3490073))) (node (node (node (lf 92918464454791) (lf 3342697) (lf 92918464454791) (lf 92918464454791)) (node (lf 4362477585) (lf 918826688060915742) (lf 4362477585) (lf 4362477585)) (node (lf 114912724066449) (lf 846758103201513484) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298226494919463764140) (lf 1071960077353467954) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398541) (lf 13691543628) (lf 44533509398541) (lf 44533509398541)) (node (lf 532535) (lf 7822347327737772490804) (lf 532535) (lf 532535)) (node (lf 8120901705) (lf 7674611224670521081870) (lf 8120901705) (lf 8120901705)) (lf 139104664576181)) (node (node (lf 319523) (lf 116557896908816) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 1004410478573158414) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1013431976714764496) (lf 765703206855852070) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 139105067180221)) (node (node (lf 127554691563656) (lf 112162266251316) (lf 127554691563656) (lf 127554691563656)) (node (lf 130305886871749) (lf 13959323728) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803303) (lf 129753378816036) (lf 136905372803303) (lf 136905372803303)) (lf 3211569)))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 113262583201856) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929432590) (lf 78074452492296) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150666052579047833768) (lf 11408900138) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 1089970077883973778) (lf 954876376337989662) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 51132995510293) (lf 8781397853597086302220) (lf 51132995510293) (lf 51132995510293)) (node (lf 1144045712696983758) (lf 129755123646526) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 936836693155217544) (lf 107213926793246) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 139101174472885) (lf 9372026958916594040896) (lf 139101174472885) (lf 139101174472885)) (node (lf 1827037) (lf 855771900063236116) (lf 1827037) (lf 1827037)) (lf 8523800691)) (node (node (lf 8412526040113757855906) (lf 9371873810140984098832) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 1071979317867429924) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925283) (lf 1062957274937262148) (lf 1925283) (lf 1925283)) (lf 1148555359906676926))) (node (node (node (lf 4630618117) (lf 3293521) (lf 4630618117) (lf 4630618117)) (node (lf 3288686631) (lf 116561923440716) (lf 3288686631) (lf 3288686631)) (node (lf 62127843434569) (lf 6567806576947399835656) (lf 62127843434569) (lf 62127843434569)) (node (lf 1941613) (lf 114360618450986) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 13087408144) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573477) (lf 9150503887250951602216) (lf 134702322573477) (lf 134702322573477)) (node (lf 679959) (lf 1098981672567603212) (lf 679959) (lf 679959)) (lf 132507192107217)) (node (node (lf 188435) (lf 1116999922052169780) (lf 188435) (lf 188435)) (node (lf 4228309023) (lf 1004379691844468744) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 765693303735009300) (lf 6510321749) (lf 6510321749)) (lf 136905775554793)) (node (node (lf 2751782949) (lf 94569274638376) (lf 2751782949) (lf 2751782949)) (node (lf 128106595131529) (lf 14966669354) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241477) (lf 8707628904894762926116) (lf 15638241477) (lf 15638241477)) (lf 3195149))) (node (node (node (lf 9597689991) (lf 3408225) (lf 9597689991) (lf 9597689991)) (node (lf 7449600039) (lf 139652204838996) (lf 7449600039) (lf 7449600039)) (node (lf 114912858317001) (lf 127552476479496) (lf 114912858317001) (lf 114912858317001)) (node (lf 132507057823917) (lf 1044939574134423600) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 927820697673220230) (lf 13087604776) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642841239) (lf 7600977387255553949740) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 666610813397794830) (lf 2023623) (lf 2023623)) (lf 2007157)) (node (node (lf 10551960982613777399830) (lf 1135039060579942512) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 175926223028272) (lf 122608164110348) (lf 175926223028272) (lf 175926223028272)) (node (lf 778271) (lf 104463537258516) (lf 778271) (lf 778271)) (lf 17114816747)) (node (node (lf 7046832169) (lf 109962706092076) (lf 7046832169) (lf 7046832169)) (node (lf 8634004080183119200394) (lf 1827004) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040911015) (lf 97867541135396) (lf 16040911015) (lf 16040911015)) (lf 3473695))) (node (node (node (lf 756683911430455428) (lf 3309933) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 26941055115281) (lf 1134999473395925022) (lf 26941055115281) (lf 26941055115281)) (node (lf 132506252353737) (lf 738678309214519308) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523751535) (lf 8707718984583891894322) (lf 8523751535) (lf 8523751535))) (node (node (lf 10035389090457605750792) (lf 14227767331) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 532533) (lf 9371900851529957670964) (lf 532533) (lf 532533)) (node (lf 14564368585) (lf 882783596853985294) (lf 14564368585) (lf 14564368585)) (lf 136905641205973)) (node (node (lf 1400995) (lf 138548129792016) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 14161133582) (lf 125908377215173) (lf 125908377215173)) (node (lf 1013431976446263456) (lf 103365502828586) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 139104127525053)) (node (node (lf 94569476931722) (lf 131953475846196) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724033677) (lf 16376389748) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915945) (lf 103365233475622) (lf 136904835915945) (lf 136904835915945)) (lf 3326259)))) (node (node (node (node (lf 1204363) (lf 3424585) (lf 1204363) (lf 1204363)) (node (lf 130304812884139) (lf 136352327729216) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405532684431) (lf 103364831543304) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255283307) (lf 97867943788586) (lf 8255283307) (lf 8255283307))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187605) (lf 1080987063388209182) (lf 3557187605) (lf 3557187605)) (node (lf 102762974726248130400632852) (lf 8707628891700623392780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856946225) (lf 114362363281476) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 123158389325854) (lf 10403094675) (lf 10403094675)) (node (lf 138551351550132) (lf 9371900862525073948744) (lf 138551351550132) (lf 138551351550132)) (node (lf 1810587) (lf 1098966279941685268) (lf 1810587) (lf 1810587)) (lf 17114800375)) (node (node (lf 3691323431) (lf 12080021534) (lf 3691323431) (lf 3691323431)) (node (lf 99135754527527676485877828) (lf 1004396186532397094) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8929278100447367282850) (lf 15570567272) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3187075))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 4228259879) (lf 138552156323916) (lf 4228259879) (lf 4228259879)) (node (lf 62127843434513) (lf 855758700152225800) (lf 62127843434513) (lf 62127843434513)) (node (lf 68726792233005) (lf 103366038798384) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918828891648401546) (lf 878307490117713936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702859460757) (lf 9150512894450206359592) (lf 134702859460757) (lf 134702859460757)) (node (lf 974871) (lf 9002866868873060663308) (lf 974871) (lf 974871)) (lf 132507124990184)) (node (node (lf 12282159251) (lf 918841539252813888) (lf 12282159251) (lf 12282159251)) (node (lf 8523341855) (lf 1004396184519131144) (lf 8523341855) (lf 8523341855)) (node (lf 8389369941) (lf 103364025516052) (lf 8389369941) (lf 8389369941)) (lf 136905708437720)) (node (node (lf 26940786663433) (lf 109962437656616) (lf 26940786663433) (lf 26940786663433)) (node (lf 7969930299079227113608) (lf 116011630624816) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906676901) (lf 103365099257892) (lf 15906676901) (lf 15906676901)) (lf 3162383))) (node (node (node (lf 11208417415) (lf 3514795) (lf 11208417415) (lf 11208417415)) (node (lf 11142328850567661961230) (lf 139653010145376) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 123709085573321) (lf 846754804666581004) (lf 123709085573321) (lf 123709085573321)) (node (lf 139104127590605) (lf 936856480001851440) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1187857) (lf 13087703092) (lf 1187857) (lf 1187857)) (node (lf 855784546461073558) (lf 8855364991469339918380) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1777753) (lf 87970460073998) (lf 1777753) (lf 1777753)) (lf 66528305913909)) (node (node (lf 123708011454609) (lf 92368640737296) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953567392) (lf 1098994316951322636) (lf 12953567392) (lf 12953567392)) (node (lf 1843297) (lf 134150351650836) (lf 1843297) (lf 1843297)) (lf 14020088513050675347548)) (node (node (lf 128104447402149) (lf 123156845821996) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 1071979319612260414) (lf 59928820162629) (lf 59928820162629)) (node (lf 1908841) (lf 1071960076413943844) (lf 1908841) (lf 1908841)) (lf 3195173))) (node (node (node (lf 900812294115631238) (lf 3408241) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62125695639569) (lf 1144008871808172062) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906966728) (lf 1062937482385784844) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8523735119) (lf 129754318340146) (lf 8523735119) (lf 8523735119))) (node (node (lf 114908697059469) (lf 15033720928) (lf 114908697059469) (lf 114908697059469)) (node (lf 991285) (lf 7822347328837284118582) (lf 991285) (lf 991285)) (node (lf 16711885001) (lf 7231925395697705566222) (lf 16711885001) (lf 16711885001)) (lf 139104664461493)) (node (node (lf 88253503491431971867082756) (lf 7600815242275805528080) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 14966587440) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 106994141370981130044981282) (lf 1062942981286101034) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1139548160517701820)) (node (node (lf 128654337392778) (lf 105565330604086) (lf 128654337392778) (lf 128654337392778)) (node (lf 8707854109071898132676) (lf 630578717843881992) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789388457) (lf 882808892198256678) (lf 132506789388457) (lf 132506789388457)) (lf 3522875))))) (node (node (node (node (node (lf 90119) (lf 3506497) (lf 90119) (lf 90119)) (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 720654014831771656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803241) (lf 8781713119864653971494) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1812062219) (lf 3178869) (lf 1812062219) (lf 1812062219)) (node (lf 92487031301390908245950482) (lf 1008905279020367902) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8855446076609772716176) (lf 846766899294666764) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 140203907735759) (lf 15570796648) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 114908697043081) (lf 16644333688) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228276251) (lf 9371846814931498893376) (lf 4228276251) (lf 4228276251)) (node (lf 680011) (lf 114358739402766) (lf 680011) (lf 680011)) (lf 9298276040563618382004)) (node (node (lf 95119098552453) (lf 9150449830861283524624) (lf 95119098552453) (lf 95119098552453)) (node (lf 5302198343) (lf 1004396186398179364) (lf 5302198343) (lf 5302198343)) (node (lf 1876131) (lf 129753110380592) (lf 1876131) (lf 1876131)) (lf 14093884496544902398014))) (node (node (node (lf 7158066364012550996100) (lf 3457357) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812884109) (lf 116561655005256) (lf 130304812884109) (lf 130304812884109)) (node (lf 8781650092016033906830) (lf 7010501413119470108680) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 15906726059) (lf 1071960076816597034) (lf 15906726059) (lf 15906726059))) (node (node (lf 81000834017446539126980612) (lf 3383707) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852171301) (lf 7527172394363048755240) (lf 7852171301) (lf 7852171301)) (node (lf 9003002018649834406036) (lf 936825693676109836) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129454063665) (lf 129756331606096) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 117110136283269) (lf 1008913530189774888) (lf 117110136283269) (lf 117110136283269)) (node (lf 532543) (lf 9371954912317672259668) (lf 532543) (lf 532543)) (node (lf 2056403) (lf 7010501419716539875348) (lf 2056403) (lf 2056403)) (lf 17114783975)) (node (node (lf 819747502366670982) (lf 13825064990) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128106595147973) (lf 14161330214) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 846768000416923684) (lf 7315693637) (lf 7315693637)) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 7449485327) (lf 136353267253326) (lf 7449485327) (lf 7449485327)) (node (lf 53331750395921) (lf 936852085713534984) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057873101) (lf 11945787440) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 43432789811215) (lf 1135014318145765392) (lf 43432789811215) (lf 43432789811215)) (node (lf 1098977826827436180) (lf 9372062974519473537064) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023641) (lf 8707800028486463782924) (lf 2023641) (lf 2023641)) (lf 7852679219)) (node (node (lf 1261056275651919880) (lf 954873085252239432) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 140200686117047) (lf 1071979315988381704) (lf 140200686117047) (lf 140200686117047)) (node (lf 14832804045) (lf 7010564470111323176980) (lf 14832804045) (lf 14832804045)) (lf 8523849851)) (node (node (lf 3288670245) (lf 131952670539816) (lf 3288670245) (lf 3288670245)) (node (lf 1663051) (lf 134154579509296) (lf 1663051) (lf 1663051)) (node (lf 7449944167) (lf 1062939679261065252) (lf 7449944167) (lf 7449944167)) (lf 3408153))) (node (node (node (lf 40134926016521) (lf 3211625) (lf 40134926016521) (lf 40134926016521)) (node (lf 4362477609) (lf 139654620758136) (lf 4362477609) (lf 4362477609)) (node (lf 132505178595473) (lf 720657313635139596) (lf 132505178595473) (lf 132505178595473)) (node (lf 9298240007368016167084) (lf 15838576688) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44533509398543) (lf 13423108168) (lf 44533509398543) (lf 44533509398543)) (node (lf 3691421737) (lf 9150449850652492824628) (lf 3691421737) (lf 3691421737)) (node (lf 6510288969) (lf 8707610878401625505806) (lf 6510288969) (lf 6510288969)) (lf 136905641320661)) (node (node (lf 123158188531856) (lf 109960827043856) (lf 123158188531856) (lf 123158188531856)) (node (lf 1663171) (lf 122605076348942) (lf 1663171) (lf 1663171)) (node (lf 1585320401457315920) (lf 1062939682751217700) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1711436585663037532)) (node (node (lf 1044928033423917192) (lf 100067638165556) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344237589254090412032012) (lf 1071979320014913604) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 108807456308923179341512744) (lf 104464611000356) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1204357) (lf 1204357)) (node (lf 59926672416805) (lf 139650191573046) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465414) (lf 6567680476157833232392) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579048063144) (lf 855777391849898026) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (node (lf 819754100241744018) (lf 1144014369366392862) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1990867) (lf 9002749775282748817420) (lf 1990867) (lf 1990867)) (node (lf 1080995317913796814) (lf 8707800055974254477374) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 936828446616682632) (lf 16913031292) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1414197357364789274) (lf 9371954901322555981888) (lf 1414197357364789274) (lf 1414197357364789274)) (node (lf 614427) (lf 747685509006147604) (lf 614427) (lf 614427)) (lf 2023543)) (node (node (lf 99517413499013) (lf 8855337954478412857360) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165191) (lf 950363985986175012) (lf 13893165191) (lf 13893165191)) (node (lf 1892515) (lf 1540256) (lf 1892515) (lf 1892515)) (lf 140204310388927))) (node (node (node (lf 4630585349) (lf 3457359) (lf 4630585349) (lf 4630585349)) (node (lf 1062952877763674252) (lf 138551887888456) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62127843434573) (lf 846767998537875464) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846250155) (lf 9002866885365735079978) (lf 16846250155) (lf 16846250155))) (node (node (lf 95117487743115) (lf 3506559) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915996995733) (lf 7600977385056530694184) (lf 103915996995733) (lf 103915996995733)) (node (lf 974937) (lf 7010564465713276665868) (lf 974937) (lf 974937)) (node (lf 13577312605488242360368) (lf 130857453863016) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 954862087049461892) (lf 1080971124496269356) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8523358271) (lf 9372081013107238862932) (lf 8523358271) (lf 8523358271)) (node (lf 2056347) (lf 7231871355800711905300) (lf 2056347) (lf 2056347)) (lf 8121147497)) (node (node (lf 1035927981061849222) (lf 16643981342) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128107132035269) (lf 1004407181917274154) (lf 128107132035269) (lf 128107132035269)) (node (lf 6778560549) (lf 6567806592340562624548) (lf 6778560549) (lf 6778560549)) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3490139) (lf 13221798021) (lf 13221798021)) (node (lf 4228210703) (lf 131955623329876) (lf 4228210703) (lf 4228210703)) (node (lf 62127843385361) (lf 7674728314962298044424) (lf 62127843385361) (lf 62127843385361)) (node (lf 130307900154029) (lf 134153036005424) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113809185431691) (lf 548894) (lf 113809185431691) (lf 113809185431691)) (node (lf 3691405351) (lf 7600959372857044434988) (lf 3691405351) (lf 3691405351)) (node (lf 1827015) (lf 129751768203276) (lf 1827015) (lf 1827015)) (lf 16577880243)) (node (node (lf 221203) (lf 1080980471888609364) (lf 221203) (lf 221203)) (node (lf 139650863194294) (lf 1004393985764278284) (lf 139650863194294) (lf 139650863194294)) (node (lf 794719) (lf 12617678868) (lf 794719) (lf 794719)) (lf 16980599027)) (node (node (lf 7046766629) (lf 98967589650476) (lf 7046766629) (lf 7046766629)) (node (lf 13758980235) (lf 1540179) (lf 13758980235) (lf 13758980235)) (node (lf 15638257863) (lf 7010564478907416199204) (lf 15638257863) (lf 15638257863)) (lf 3359007))) (node (node (node (lf 92918464454789) (lf 3178861) (lf 92918464454789) (lf 92918464454789)) (node (lf 7583834161) (lf 927833887449874462) (lf 7583834161) (lf 7583834161)) (node (lf 132506252353741) (lf 7010429357724455305228) (lf 132506252353741) (lf 132506252353741)) (node (lf 9298240007367613317292) (lf 12617924658) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44533509398537) (lf 13691805772) (lf 44533509398537) (lf 44533509398537)) (node (lf 450601) (lf 9371873829932193398836) (lf 450601) (lf 450601)) (node (lf 729161) (lf 801718802353356814) (lf 729161) (lf 729161)) (lf 139104933028069)) (node (node (lf 417827) (lf 123154966773776) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 1004417075643023374) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8302034753247350751392) (lf 11141382182) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 139104664527069)) (node (node (lf 1400875) (lf 113261777895476) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1071986468652433516) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 134151425392676) (lf 132506789404873) (lf 132506789404873)) (lf 3244337)))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 116561118134336) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644899552838074382) (lf 720657313366704136) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9150666052578913616040) (lf 846774597889441834) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177395601554) (lf 1080980466318344222) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135043605) (lf 765688905688498188) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 134153170223166) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 107214463729694) (lf 3422724115) (lf 3422724115)) (node (lf 139101174472877) (lf 9298276011418640646208) (lf 139101174472877) (lf 139101174472877)) (node (lf 1810643) (lf 882793497827508244) (lf 1810643) (lf 1810643)) (lf 8523800679)) (node (node (lf 8412490009117514285188) (lf 9298113855443775946768) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 1098994318561935396) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990851) (lf 13154648132) (lf 1990851) (lf 1990851)) (lf 1148553160883421374))) (node (node (node (lf 2483200005) (lf 3375445) (lf 2483200005) (lf 2483200005)) (node (lf 4228259883) (lf 123158993305676) (lf 4228259883) (lf 4228259883)) (node (lf 44535523123217) (lf 846770197561163784) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727060930637) (lf 9003074050948594499626) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 774698310208405636) (lf 107212047630352) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573461) (lf 9371864816135868874792) (lf 134702322573461) (lf 134702322573461)) (node (lf 778263) (lf 12617613324) (lf 778263) (lf 778263)) (lf 132507192074449)) (node (node (lf 253975) (lf 1135014320561684532) (lf 253975) (lf 253975)) (node (lf 8523341879) (lf 1004380791356112904) (lf 8523341879) (lf 8523341879)) (node (lf 6510321741) (lf 7010528441314304147476) (lf 6510321741) (lf 6510321741)) (lf 136905641238745)) (node (node (lf 22542605918217) (lf 98967321215016) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668971721) (lf 14966816816) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241445) (lf 9002776810074652622884) (lf 15638241445) (lf 15638241445)) (lf 3244301))) (node (node (node (lf 10134560903) (lf 3440993) (lf 10134560903) (lf 10134560903)) (node (lf 7449403407) (lf 131956428636256) (lf 7449403407) (lf 7449403407)) (node (lf 123709085573325) (lf 129751499767816) (lf 123709085573325) (lf 123709085573325)) (node (lf 139104396091597) (lf 1062953972912341040) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 113259362508938) (lf 11544059948) (lf 113259362508938) (lf 113259362508938)) (node (lf 135802505322675) (lf 8265060173910305767468) (lf 135802505322675) (lf 135802505322675)) (node (lf 1630359) (lf 8781316789903305113614) (lf 1630359) (lf 1630359)) (lf 68727329415253)) (node (node (lf 10551960982613777399822) (lf 1135043458626453624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691421857) (lf 950363984375562252) (lf 106115691421857) (lf 106115691421857)) (node (lf 1843423) (lf 7674728321559367811092) (lf 1843423) (lf 1843423)) (lf 1144052860663513322)) (node (node (lf 57727649128457) (lf 112161729380396) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 1004410481794383934) (lf 1679437) (lf 1679437)) (node (lf 16577781927) (lf 936852087592583204) (lf 16577781927) (lf 16577781927)) (lf 3490079))) (node (node (node (lf 900799099506311300) (lf 3342701) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416605713) (lf 1144006672784883742) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085524113) (lf 765699906978791436) (lf 123709085524113) (lf 123709085524113)) (node (lf 7584211023) (lf 9002866889763781591090) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035389090457605734408) (lf 14228414548) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 8120705077) (lf 9150593965840568942644) (lf 8120705077) (lf 8120705077)) (node (lf 16711885013) (lf 1062927584633159694) (lf 16711885013) (lf 16711885013)) (lf 136905641205941)) (node (node (lf 1466531) (lf 139647641436176) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 14966439950) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 882798996190953514) (lf 843877) (lf 843877)) (lf 1139548161054703836)) (node (node (lf 128654404575394) (lf 136351522422836) (lf 128654404575394) (lf 128654404575394)) (node (lf 130306155323533) (lf 5460866824533992112136) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608430249) (lf 855775192826642470) (lf 128108608430249) (lf 128108608430249)) (lf 3359035)))) (node (node (node (node (lf 1335435) (lf 3457353) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 138551351017536) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297862) (lf 1062937482117349384) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315742763) (lf 882808892466692138) (lf 7315742763) (lf 7315742763))) (node (node (lf 1155085) (lf 3441021) (lf 1155085) (lf 1155085)) (node (lf 7852171315) (lf 7084360464600666636328) (lf 7852171315) (lf 7852171315)) (node (lf 121510330671253) (lf 9002776796880513089548) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856913457) (lf 127556503011396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 131954482479134) (lf 12013707411) (lf 12013707411)) (node (lf 138551351550124) (lf 8855446073854818779212) (lf 138551351550124) (lf 138551351550124)) (node (lf 1827019) (lf 10738630676) (lf 1827019) (lf 1827019)) (lf 16712130791)) (node (node (lf 88859811120682653817520134) (lf 12214255646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135164195684672269221896) (lf 122606686961702) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 15839002732) (lf 7315726437) (lf 7315726437)) (lf 3252619))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 3288653839) (lf 139651667968076) (lf 3288653839) (lf 3288653839)) (node (lf 53331750395977) (lf 882780298319101960) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630956) (lf 855781789896425520) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 918828891447050372) (lf 900827137522073616) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 9371873823335123632168) (lf 134702322458773) (lf 134702322458773)) (node (lf 103367511432038938879508502) (lf 104463000387596) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 1085498367919587536)) (node (node (lf 12282159239) (lf 954870336271843392) (lf 12282159239) (lf 12282159239)) (node (lf 4228309023) (lf 122604673695752) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 855765297221992468) (lf 8389369933) (lf 8389369933)) (lf 1121531563521933528)) (node (node (lf 57727649128487) (lf 112161460944936) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560226109437932765320) (lf 122608700391472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 855774093315014692) (lf 16443547845) (lf 16443547845)) (lf 3375377))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 3288703017) (lf 136355548954736) (lf 3288703017) (lf 3288703017)) (node (lf 132505178595529) (lf 7010402336126691033100) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104127590573) (lf 13153894448) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9346855575561) (lf 12215148598) (lf 9346855575561) (lf 9346855575561)) (node (lf 1107989974220161190) (lf 8265096202707324796972) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288981) (lf 10738581518) (lf 6510288981) (lf 6510288981)) (lf 68727329300565)) (node (node (lf 12886220944) (lf 94567664025616) (lf 12886220944) (lf 12886220944)) (node (lf 12953551008) (lf 14966423564) (lf 12953551008) (lf 12953551008)) (node (lf 12986944728738600517712) (lf 765702107344224292) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065756268)) (node (node (lf 128104447402121) (lf 131952938975276) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388872717) (lf 14161526846) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642313) (lf 1098981674178215972) (lf 66528037642313) (lf 66528037642313)) (lf 3227941))) (node (node (node (lf 900812294115631236) (lf 3441009) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62126769446929) (lf 819754091852234782) (lf 62126769446929) (lf 62126769446929)) (node (lf 8265082710607389065360) (lf 10738565132) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 140203907735787) (lf 134152364916786) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 88520417992841) (lf 15033983072) (lf 88520417992841) (lf 88520417992841)) (node (lf 532521) (lf 9150539923744552026166) (lf 532521) (lf 532521)) (node (lf 1117015867454554312) (lf 936852086116188174) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 139104664330421)) (node (node (lf 88255274414894044227608610) (lf 7822176171160722800656) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412634141899923931268) (lf 122608298491966) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892581) (lf 1098971778305130538) (lf 1892581) (lf 1892581)) (lf 9335178535360133824700)) (node (node (lf 1417261) (lf 109963377180726) (lf 1417261) (lf 1417261)) (node (lf 8117504253868195217548) (lf 846753704886501384) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136904835899593) (lf 12617826342) (lf 136904835899593) (lf 136904835899593)) (lf 3350935))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926403964965) (lf 131953610063926) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 6124958618387998687240) (lf 1695823) (lf 1695823)) (node (lf 132506789159081) (lf 129753513033766) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 5033287691) (lf 3277173) (lf 5033287691) (lf 5033287691)) (node (lf 100617462112403) (lf 1116991671687872542) (lf 100617462112403) (lf 100617462112403)) (node (lf 696403) (lf 7010501415318493364236) (lf 696403) (lf 696403)) (node (lf 140203773485263) (lf 15839232108) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 114909770817677) (lf 16643981379) (lf 114909770817677) (lf 114909770817677)) (node (lf 8254906419) (lf 9150512907644345892928) (lf 8254906419) (lf 8254906419)) (node (lf 1007699) (lf 8781713106670514438158) (lf 1007699) (lf 1007699)) (lf 9150688575524852891828)) (node (node (lf 125905692598437) (lf 9298023783451228373008) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893181639) (lf 122606552743972) (lf 13893181639) (lf 13893181639)) (node (lf 1925351) (lf 1310768) (lf 1925351) (lf 1925351)) (lf 14093884496544365527102))) (node (node (node (lf 1089541) (lf 3490125) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 123158724870216) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1712209) (lf 8560027915313891016712) (lf 1712209) (lf 1712209)) (node (lf 16846282987) (lf 1098981674580869162) (lf 16846282987) (lf 16846282987))) (node (node (lf 9887797121270329483274) (lf 3408255) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 7852171285) (lf 7600959370658021179432) (lf 7852171285) (lf 7852171285)) (node (lf 9002984002601856041108) (lf 1062926485121531916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13577312605488510992464) (lf 130855843250256) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 98966046916740) (lf 810742501865848876) (lf 98966046916740) (lf 98966046916740)) (node (lf 4362592287) (lf 9150666041026793046100) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 9002749779680795328532) (lf 1728667) (lf 1728667)) (lf 17114783927)) (node (node (lf 1035927981128999074) (lf 14227767326) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 110514274869385) (lf 14966636582) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 8560036937906308562980) (lf 7315693605) (lf 7315693605)) (lf 3178761))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13221601413) (lf 13221601413)) (node (lf 4228210727) (lf 138552290541646) (lf 4228210727) (lf 4228210727)) (node (lf 62127843418129) (lf 12617580552) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057873069) (lf 114361826410544) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 5301739535) (lf 1144021517400522768) (lf 5301739535) (lf 5301739535)) (node (lf 1098981675319459988) (lf 9372080988917983051816) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777815) (lf 114358605185036) (lf 1777815) (lf 1777815)) (lf 16577896691)) (node (node (lf 1269787) (lf 1008916280780783688) (lf 1269787) (lf 1269787)) (node (lf 12886466742) (lf 14161084424) (lf 12886466742) (lf 12886466742)) (node (lf 16980353237) (lf 9002812830075578630164) (lf 16980353237) (lf 16980353237)) (lf 1024123)) (node (node (lf 26940786647049) (lf 136350717116456) (lf 26940786647049) (lf 26940786647049)) (node (lf 5302231115) (lf 1728560) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 1098968476816900132) (lf 7047274535) (lf 7047274535)) (lf 3424537))) (node (node (node (lf 4899282953) (lf 3228009) (lf 4899282953) (lf 4899282953)) (node (lf 3288670225) (lf 139654889193596) (lf 3288670225) (lf 3288670225)) (node (lf 123709085556937) (lf 6051198665889813790732) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855504637150434525356) (lf 15972810800) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 26939175837705) (lf 13422362691) (lf 26939175837705) (lf 26939175837705)) (node (lf 450613) (lf 8265042163909842763828) (lf 450613) (lf 450613)) (node (lf 8120967257) (lf 846770197963816974) (lf 8120967257) (lf 8120967257)) (lf 136905641320629)) (node (node (lf 123158188531856) (lf 112159850332176) (lf 123158188531856) (lf 123158188531856)) (node (lf 1613893) (lf 122608164126734) (lf 1613893) (lf 1613893)) (node (lf 123709890896033) (lf 1098968479770247204) (lf 123709890896033) (lf 123709890896033)) (lf 139105067245805)) (node (node (lf 1044928033423917192) (lf 105565196386356) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 100344827939109294114947084) (lf 1044957723055947856) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751488355205487591464) (lf 127554355527716) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457327)))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1335429) (lf 1335429)) (node (lf 59926672416781) (lf 109964048269376) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 846754804398145544) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 8855486620552901755048) (lf 1062942977795948586) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 3449251) (lf 13624254603) (lf 13624254603)) (node (lf 1089971177462849698) (lf 1144019866924613662) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1728659) (lf 90169349013516) (lf 1728659) (lf 1728659)) (node (lf 1144046262788374734) (lf 114361960628286) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 936836693155233932) (lf 17046986878) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1414197357364723738) (lf 9150666030031676768320) (lf 1414197357364723738) (lf 1414197357364723738)) (node (lf 1007643) (lf 765699907515662356) (lf 1007643) (lf 1007643)) (lf 8523817079)) (node (node (lf 125906229502117) (lf 9298059812248247402512) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 1004407181514620964) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1990891) (lf 12751994942) (lf 1990891) (lf 1990891)) (lf 1148555360443678942))) (node (node (node (lf 1409392645) (lf 3490127) (lf 1409392645) (lf 1409392645)) (node (lf 8707709974640019669132) (lf 139651399532616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523155985) (lf 7674593206973476683784) (lf 44535523155985) (lf 44535523155985)) (node (lf 15772246187) (lf 104465013653546) (lf 15772246187) (lf 15772246187))) (node (node (lf 112709673787531) (lf 3539327) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702859460787) (lf 8265060171711282511912) (lf 134702859460787) (lf 134702859460787)) (node (lf 729111) (lf 936852085981970444) (lf 729111) (lf 729111)) (node (lf 13577312604388730732592) (lf 134156257230956) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 116560313360516) (lf 1135014320024813612) (lf 116560313360516) (lf 116560313360516)) (node (lf 69823350956063) (lf 9298240000213807661152) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 8707610881700160389140) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 8121131113)) (node (node (lf 1384489) (lf 16912449566) (lf 1384489) (lf 1384489)) (node (lf 114912455598217) (lf 1071979318270083114) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906709733) (lf 846770199440212004) (lf 15906709733) (lf 15906709733)) (lf 3326217))) (node (node (node (lf 1006706695) (lf 3318163) (lf 1006706695) (lf 1006706695)) (node (lf 7449600043) (lf 136353669906516) (lf 7449600043) (lf 7449600043)) (node (lf 62128917192721) (lf 107761266884616) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104396091621) (lf 1540144) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79174434898054) (lf 1597470) (lf 79174434898054) (lf 79174434898054)) (node (lf 4228309031) (lf 7822320301741961707564) (lf 4228309031) (lf 4228309031)) (node (lf 2023647) (lf 134149814779916) (lf 2023647) (lf 2023647)) (lf 16846315699)) (node (node (lf 10403070090) (lf 1117009268907638868) (lf 10403070090) (lf 10403070090)) (node (lf 17047216310) (lf 1004396184787566604) (lf 17047216310) (lf 17047216310)) (node (lf 778319) (lf 8707718968091217477652) (lf 778319) (lf 778319)) (lf 16980599019)) (node (node (lf 57727112224777) (lf 100067101294636) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772278987) (lf 1728700) (lf 15772278987) (lf 15772278987)) (node (lf 15638257831) (lf 8707664933691781955620) (lf 15638257831) (lf 15638257831)) (lf 3408159))) (node (node (node (lf 110510650499205) (lf 3195245) (lf 110510650499205) (lf 110510650499205)) (node (lf 7583703057) (lf 1008898681950502942) (lf 7583703057) (lf 7583703057)) (node (lf 123709085556881) (lf 7231790286609372577804) (lf 123709085556881) (lf 123709085556881)) (node (lf 1957999) (lf 7231979458684443410482) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 13825761358) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 8120623145) (lf 8855392017465150701620) (lf 8120623145) (lf 8120623145)) (node (lf 991321) (lf 103363622862862) (lf 991321) (lf 991321)) (lf 139104933028053)) (node (node (lf 1351843) (lf 131951059927056) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 1062972117136277518) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714764448) (lf 93469226172458) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 139104664527037)) (node (node (lf 368683) (lf 116560312827956) (lf 368683) (lf 368683)) (node (lf 130305886871693) (lf 15839518828) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404841) (lf 846770199574429734) (lf 132506789404841) (lf 132506789404841)) (lf 3309873)))) (node (node (node (node (lf 1335431) (lf 3375433) (lf 1335431) (lf 1335431)) (node (lf 130303739125925) (lf 123158187999296) (lf 130303739125925) (lf 130303739125925)) (node (lf 131405666967695) (lf 765699906710355976) (lf 131405666967695) (lf 131405666967695)) (node (lf 1925227) (lf 7010564482205951082538) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 1482805) (lf 1117009263874179102) (lf 1482805) (lf 1482805)) (node (lf 102762974726248130400632900) (lf 846770197829599244) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 8560226106682844512324) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422773267) (lf 107215269134366) (lf 3422773267) (lf 3422773267)) (node (lf 139100905971885) (lf 9372062987713613070400) (lf 139100905971885) (lf 139100905971885)) (node (lf 1810635) (lf 1044923084413141012) (lf 1810635) (lf 1810635)) (lf 8523800631)) (node (node (lf 8412526037914533249156) (lf 11274616862) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 14161313828) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990819) (lf 1044949473497514064) (lf 1990819) (lf 1990819)) (lf 9408965512754617893054))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 3288686607) (lf 131955086458956) (lf 3288686607) (lf 3288686607)) (node (lf 62128917192783) (lf 7674611221371986198536) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930605) (lf 129753781469226) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918813498284261508) (lf 878294295977984016) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103915996881045) (lf 8265069178910537269288) (lf 103915996881045) (lf 103915996881045)) (node (lf 974919) (lf 7231979437793722482700) (lf 974919) (lf 974919)) (lf 132507057856721)) (node (node (lf 450583) (lf 1008913531129298998) (lf 450583) (lf 450583)) (node (lf 516127) (lf 1004392885984198664) (lf 516127) (lf 516127)) (node (lf 8389402717) (lf 8707628896098669903892) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933528)) (node (node (lf 57727112241189) (lf 100066832859176) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035209) (lf 116011227922480) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 93469494558756) (lf 16443613413) (lf 16443613413)) (lf 3293453))) (node (node (node (lf 11208302727) (lf 3473761) (lf 11208302727) (lf 11208302727)) (node (lf 7449600015) (lf 136354475212896) (lf 7449600015) (lf 7449600015)) (node (lf 132505178595533) (lf 720654015100207116) (lf 132505178595533) (lf 132505178595533)) (node (lf 139104396091565) (lf 1098982770468175920) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 113259362508934) (lf 13087637548) (lf 113259362508934) (lf 113259362508934)) (node (lf 105015642742935) (lf 7822347323339725979692) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023575) (lf 747685508603494414) (lf 2023575) (lf 2023575)) (lf 68727597867093)) (node (node (lf 10551960982613777367054) (lf 1144052856904466556) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624304800) (lf 1004407179904008204) (lf 106115624304800) (lf 106115624304800)) (node (lf 1827023) (lf 107762072190996) (lf 1827023) (lf 1827023)) (lf 2072701)) (node (node (lf 7046766601) (lf 113261241024556) (lf 7046766601) (lf 7046766601)) (node (lf 59928820162635) (lf 1004417078864248894) (lf 59928820162635) (lf 59928820162635)) (node (lf 15503777959) (lf 1044938478649671716) (lf 15503777959) (lf 15503777959)) (lf 3522847))) (node (node (node (lf 7379454313395251101828) (lf 3285391) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 62126769446957) (lf 954857684640038942) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 87970325856268) (lf 132505178546321) (lf 132505178546321)) (node (lf 8523735147) (lf 104465550524466) (lf 8523735147) (lf 8523735147))) (node (node (lf 79724190736521) (lf 14227767363) (lf 79724190736521) (lf 79724190736521)) (node (lf 434217) (lf 9150666023434607001652) (lf 434217) (lf 434217)) (node (lf 15101272265) (lf 9529851918) (lf 15101272265) (lf 15101272265)) (lf 136905641074869)) (node (node (lf 1351717) (lf 756683904920043536) (lf 1351717) (lf 1351717)) (node (lf 117111747289221) (lf 122606687879206) (lf 117111747289221) (lf 117111747289221)) (node (lf 876647) (lf 936842191719497770) (lf 876647) (lf 876647)) (lf 1139548161054703804)) (node (node (lf 1053936882281627786) (lf 138550545711156) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130305886822541) (lf 720652915320127496) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905372803301) (lf 1044926379994775590) (lf 136905372803301) (lf 136905372803301)) (lf 3391803)))) (node (node (node (node (lf 1597579) (lf 3490121) (lf 1597579) (lf 1597579)) (node (lf 103915460010125) (lf 139650862661696) (lf 103915460010125) (lf 103915460010125)) (node (lf 8191291231262545068174) (lf 10738532360) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040960235) (lf 936852087995236394) (lf 16040960235) (lf 16040960235))) (node (node (lf 42334217707533) (lf 3506557) (lf 42334217707533) (lf 42334217707533)) (node (lf 29140480991253) (lf 8264952085320225423400) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 93467883945996) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129856716849) (lf 129755526299716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 138551552344094) (lf 12013756563) (lf 12013756563)) (node (lf 138551150149804) (lf 8855392031758801862734) (lf 138551150149804) (lf 138551150149804)) (node (lf 2056415) (lf 6272631656766815633428) (lf 2056415) (lf 2056415)) (lf 16712130743)) (node (node (lf 100616656707719) (lf 12885426206) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527523827993837576) (lf 122608164323366) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047258181) (lf 15973220462) (lf 7047258181) (lf 7047258181)) (lf 3285391))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 7449485351) (lf 116562057658446) (lf 7449485351) (lf 7449485351)) (node (lf 62127843418185) (lf 1044909887320358920) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 882803388063301680) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 918828891648401540) (lf 918841536031588368) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 846776247694688404) (lf 8855446054063609479208) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1777875) (lf 7674728317161321299980) (lf 1777875) (lf 1777875)) (lf 132507124990160)) (node (node (lf 100065692762246) (lf 1008913531800387648) (lf 100065692762246) (lf 100065692762246)) (node (lf 8523341879) (lf 122608164077576) (lf 8523341879) (lf 8523341879)) (node (lf 15101305045) (lf 1062930883168043028) (lf 15101305045) (lf 15101305045)) (lf 136905708339416)) (node (node (lf 2751782921) (lf 113260972589096) (lf 2751782921) (lf 2751782921)) (node (lf 8560262138234951729288) (lf 122609505796144) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16443547813) (lf 882795691481890852) (lf 16443547813) (lf 16443547813)) (lf 3457297))) (node (node (node (lf 1122313) (lf 3162467) (lf 1122313) (lf 1122313)) (node (lf 4362477613) (lf 138554572243056) (lf 4362477613) (lf 4362477613)) (node (lf 114912858284177) (lf 7231763265011608305676) (lf 114912858284177) (lf 114912858284177)) (node (lf 130307497500845) (lf 13959299120) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 26939175854093) (lf 13087719478) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107989974220161174) (lf 9150539918246993887276) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 5973385289) (lf 6272631653468280750094) (lf 5973385289) (lf 5973385289)) (lf 68727329169461)) (node (node (lf 15033704592) (lf 98965710602256) (lf 15033704592) (lf 15033704592)) (node (lf 565315) (lf 122606285078542) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 90170691289124) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065756252)) (node (node (lf 128104447385737) (lf 136350985551916) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 14966833214) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129453998121) (lf 12617809956) (lf 62129453998121) (lf 62129453998121)) (lf 3309861))) (node (node (node (lf 1138699) (lf 3457393) (lf 1138699) (lf 1138699)) (node (lf 91882494649641645356941328) (lf 918833285130780702) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8855378520966094717072) (lf 6272631652368769122316) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 132507192090831) (lf 12752224318) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 114908697059465) (lf 16107462768) (lf 114908697059465) (lf 114908697059465)) (node (lf 991297) (lf 9371900852629469298742) (lf 991297) (lf 991297)) (node (lf 761931) (lf 12617629710) (lf 761931) (lf 761931)) (lf 134705544077493)) (node (node (lf 88255274378863047984037892) (lf 8264898028930557345808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 130856850292846) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925349) (lf 11409817642) (lf 1925349) (lf 1925349)) (lf 1139544861982818492)) (node (node (lf 26941055131685) (lf 112162400469046) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707800064226900869260) (lf 7010393326728413020168) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136904835899561) (lf 104464745218086) (lf 136904835899561) (lf 136904835899561)) (lf 3375425))))) (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 1106053) (lf 1106053)) (node (lf 59926403964941) (lf 136351656640566) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523139655) (lf 6272532570977943535624) (lf 44535523139655) (lf 44535523139655)) (node (lf 136904835670185) (lf 801734195516145706) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (node (lf 133602945179827) (lf 864791188308672542) (lf 133602945179827) (lf 133602945179827)) (node (lf 1745107) (lf 7674584201973245181964) (lf 1745107) (lf 1745107)) (node (lf 140203773452495) (lf 15973449838) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 114909770817673) (lf 16644595832) (lf 114909770817673) (lf 114909770817673)) (node (lf 1414164371210584090) (lf 9298086860234290741312) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 679963) (lf 129751902421006) (lf 679963) (lf 679963)) (lf 9298262528114529304756)) (node (node (lf 99517145063557) (lf 9371810759746200797200) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503794375) (lf 950357388916310052) (lf 15503794375) (lf 15503794375)) (node (lf 1990887) (lf 855781796473192498) (lf 1990887) (lf 1990887)) (lf 14093884494345342271550))) (node (node (node (lf 872488965) (lf 3359055) (lf 872488965) (lf 872488965)) (node (lf 1062952877763674276) (lf 131954818023496) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523156041) (lf 90169080578056) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943819) (lf 12617859114) (lf 16040943819) (lf 16040943819))) (node (node (lf 9887797121270128132100) (lf 3441023) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64324987297813) (lf 7822320299542938452008) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002017000365523092) (lf 1098955282677366796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 111225344864161882050265136) (lf 134154378182736) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 116558232961156) (lf 918841537910636588) (lf 116558232961156) (lf 116558232961156)) (node (lf 8523358271) (lf 9298276022413756923988) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 90169885884436) (lf 2056395) (lf 2056395)) (lf 16577781943)) (node (node (lf 1035920284480454790) (lf 15033171998) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128107132035271) (lf 122606955397162) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 91270471270436) (lf 7852564549) (lf 7852564549)) (lf 3211529))) (node (node (node (lf 11074183301) (lf 3391835) (lf 11074183301) (lf 11074183301)) (node (lf 2886000655) (lf 139651802185806) (lf 2886000655) (lf 2886000655)) (node (lf 62128917192777) (lf 8707718961494147710984) (lf 62128917192777) (lf 62128917192777)) (node (lf 139104127639757) (lf 127555966140464) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 5301854223) (lf 286750) (lf 5301854223) (lf 5301854223)) (node (lf 1499191) (lf 9150395803058917769260) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 127552744914956) (lf 2023635) (lf 2023635)) (lf 16846332147)) (node (node (lf 2080595987) (lf 1080976073842098252) (lf 2080595987) (lf 2080595987)) (node (lf 139650863194294) (lf 1004380791624548364) (lf 139650863194294) (lf 139650863194294)) (node (lf 16980353229) (lf 97866467393556) (lf 16980353229) (lf 16980353229)) (lf 1040507)) (node (node (lf 57727649128485) (lf 138549740404776) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893214411) (lf 1826864) (lf 13893214411) (lf 13893214411)) (node (lf 16040927463) (lf 11006246948) (lf 16040927463) (lf 16040927463)) (lf 3473689))) (node (node (node (lf 79791760605864921497911300) (lf 3309929) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7583703081) (lf 810740295393411102) (lf 7583703081) (lf 7583703081)) (node (lf 132505178579145) (lf 666609713886167052) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298240007368015970476) (lf 16375513136) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44531361882121) (lf 13423370312) (lf 44531361882121) (lf 44531361882121)) (node (lf 8120623157) (lf 9371864822732938641460) (lf 8120623157) (lf 8120623157)) (node (lf 794713) (lf 7231889366900686536718) (lf 794713) (lf 794713)) (lf 139104664576213)) (node (node (lf 303139) (lf 113259361976336) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1004407180038225934) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709622460577) (lf 11007164452) (lf 123709622460577) (lf 123709622460577)) (lf 139105067245757)) (node (node (lf 127554691580040) (lf 109963242962996) (lf 127554691580040) (lf 127554691580040)) (node (lf 114912724082885) (lf 1071979320820219984) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205353373736) (lf 9003074047650059616292) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178801)))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 1597573) (lf 1597573)) (node (lf 59926403915789) (lf 112163071557696) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 7674485120582419595272) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150634525732254580904) (lf 1098971775351783466) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403045515) (lf 3506553) (lf 10403045515) (lf 10403045515)) (node (lf 8929043885775664726162) (lf 954873077803057182) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 747674507178983436) (lf 1744981) (lf 1744981)) (node (lf 1144046262788341966) (lf 9003074061943710777406) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 936836693155233928) (lf 17047249022) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 106115557138605) (lf 9298239982621621616704) (lf 106115557138605) (lf 106115557138605)) (node (lf 104576584825608356753915930) (lf 87970862727188) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 8121147447)) (node (node (lf 6641602578041397330052) (lf 9298077826646756917264) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 1044957720103157796) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 936856485370658884) (lf 1925315) (lf 1925315)) (lf 1148555360443547838))) (node (node (node (lf 2483134469) (lf 3539279) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763625100) (lf 113263388508236) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 53331750412361) (lf 8560036922513145774088) (lf 53331750412361) (lf 53331750412361)) (node (lf 9224444023324234301610) (lf 107763548586026) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95117487743109) (lf 10939924496) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517816152213) (lf 8855355982071061905448) (lf 99517816152213) (lf 99517816152213)) (node (lf 680007) (lf 1062952875548573708) (lf 680007) (lf 680007)) (lf 132507192107241)) (node (node (lf 1237015) (lf 954870335466537012) (lf 1237015) (lf 1237015)) (node (lf 516151) (lf 9372026976508780085344) (lf 516151) (lf 516151)) (node (lf 1810525) (lf 8781397857995132813332) (lf 1810525) (lf 1810525)) (lf 13872496543863466164312)) (node (node (lf 26940786663461) (lf 17046683678) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107668906181) (lf 14161362986) (lf 128107668906181) (lf 128107668906181)) (node (lf 16443580645) (lf 7010528450110397169700) (lf 16443580645) (lf 16443580645)) (lf 3178765))) (node (node (node (lf 2617319431) (lf 3375457) (lf 2617319431) (lf 2617319431)) (node (lf 7449436175) (lf 138552693194836) (lf 7449436175) (lf 7449436175)) (node (lf 101553901283135817486237712) (lf 114358336749576) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 132507057823949) (lf 882809985133166640) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 927820697673220230) (lf 11275624488) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015642841255) (lf 8265042159511796252716) (lf 105015642841255) (lf 105015642841255)) (node (lf 1826967) (lf 720657313769357326) (lf 1826967) (lf 1826967)) (lf 9224480056519836713138)) (node (node (lf 10551960965571011592206) (lf 1135023667417153620) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1581121) (lf 122604942131212) (lf 1581121) (lf 1581121)) (node (lf 1040479) (lf 9002866873271107174420) (lf 1040479) (lf 1040479)) (lf 17114816755)) (node (node (lf 3288670217) (lf 105564659515436) (lf 3288670217) (lf 3288670217)) (node (lf 13893197963) (lf 1540191) (lf 13893197963) (lf 13893197963)) (node (lf 16040911047) (lf 9002812838871671652388) (lf 16040911047) (lf 16040911047)) (lf 3440927))) (node (node (node (lf 110512261177481) (lf 3244397) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416605737) (lf 1116985074618007582) (lf 35737416605737) (lf 35737416605737)) (node (lf 132505178579089) (lf 8707529812508821061644) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826572574799) (lf 8560145031993947045938) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10035389090457605750796) (lf 13826023502) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 991287) (lf 9150539922645040398388) (lf 991287) (lf 991287)) (node (lf 15101272277) (lf 855761998687109134) (lf 15101272277) (lf 15101272277)) (lf 139104933028021)) (node (node (lf 1368227) (lf 136349106503696) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1071979316391034894) (lf 117111747322053) (lf 117111747322053)) (node (lf 1013431976714698912) (lf 801734202898137130) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 139104664395965)) (node (node (lf 129204227498123) (lf 123157382692916) (lf 129204227498123) (lf 129204227498123)) (node (lf 130306155323589) (lf 15973736558) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 93469628776486) (lf 136904835915977) (lf 136904835915977)) (lf 3162419)))) (node (node (node (node (lf 1597575) (lf 3408201) (lf 1597575) (lf 1597575)) (node (lf 103915460059277) (lf 131954281152576) (lf 103915460059277) (lf 103915460059277)) (node (lf 131405532717199) (lf 87970057420808) (lf 131405532717199) (lf 131405532717199)) (node (lf 7449976939) (lf 8707664936990316838954) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 3557187621) (lf 1144030862041055262) (lf 3557187621) (lf 3557187621)) (node (lf 102762089264516544363790356) (lf 7010528436916257636364) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946257) (lf 8707800059272789360708) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 112163272884254) (lf 10134659219) (lf 10134659219)) (node (lf 105565801316524) (lf 8855392028460266979400) (lf 105565801316524) (lf 105565801316524)) (node (lf 2056413) (lf 1062937482922655764) (lf 2056413) (lf 2056413)) (lf 16712130803)) (node (node (lf 8412526040113556504708) (lf 11543085086) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 14966620196) (lf 57729796874249) (lf 57729796874249)) (node (lf 1597603) (lf 13959954512) (lf 1597603) (lf 1597603)) (lf 3162371))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 7449485355) (lf 136353133035596) (lf 7449485355) (lf 7449485355)) (node (lf 53331750412305) (lf 103363220209672) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722466349) (lf 134151828045866) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7527046280383705464964) (lf 878300893047848976) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702859460773) (lf 8855364989270316662824) (lf 134702859460773) (lf 134702859460773)) (node (lf 581655) (lf 8707718963693170966540) (lf 581655) (lf 581655)) (lf 1085498367919587536)) (node (node (lf 3691241495) (lf 900827140743299136) (lf 3691241495) (lf 3691241495)) (node (lf 1040447) (lf 1004393985495842824) (lf 1040447) (lf 1040447)) (node (lf 6241820749) (lf 93468420816916) (lf 6241820749) (lf 6241820749)) (lf 136905708437736)) (node (node (lf 3288670247) (lf 105564391079976) (lf 3288670247) (lf 3288670247)) (node (lf 8560262142083443769540) (lf 122608297689136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676933) (lf 801730896981262372) (lf 15906676933) (lf 15906676933)) (lf 3326221))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567661961254) (lf 138553498501216) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 114912858316945) (lf 6124958620587021942796) (lf 114912858316945) (lf 114912858316945)) (node (lf 132507057627309) (lf 12751192112) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 113259295359110) (lf 12080930868) (lf 113259295359110) (lf 113259295359110)) (node (lf 135802505322663) (lf 8265069181109560524844) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002143725928598) (lf 765699907113009166) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 68727597867061)) (node (node (lf 86441664369572064459407374) (lf 9663922192) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953567420) (lf 1071979316256817164) (lf 12953567420) (lf 12953567420)) (node (lf 2089183) (lf 127553281785876) (lf 2089183) (lf 2089183)) (lf 68727732084845)) (node (node (lf 92919941079177) (lf 116559775957036) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551710789) (lf 1062972120357503038) (lf 59928551710789) (lf 59928551710789)) (node (lf 9076870068535266164902) (lf 1062952877159186468) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3178789))) (node (node (node (lf 900812293645844612) (lf 3375473) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62125695672337) (lf 1008900880973791262) (lf 62125695672337) (lf 62125695672337)) (node (lf 132506252353681) (lf 882793497290637324) (lf 132506252353681) (lf 132506252353681)) (node (lf 8523735143) (lf 9003074055346641010738) (lf 8523735143) (lf 8523735143))) (node (node (lf 88520417992845) (lf 14228676692) (lf 88520417992845) (lf 88520417992845)) (node (lf 8120606761) (lf 9371810780636921724982) (lf 8120606761) (lf 8120606761)) (node (lf 16711950553) (lf 846774596010393614) (lf 16711950553) (lf 16711950553)) (lf 139104664461525)) (node (node (lf 29140078370853) (lf 7527028265980833103888) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670172896167502018) (lf 122606956314666) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 942183) (lf 1044928582776586282) (lf 942183) (lf 942183)) (lf 1139548161054572732)) (node (node (lf 1053936882281627786) (lf 139650057355316) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306960629901) (lf 6124949611188743929864) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789388489) (lf 11140464678) (lf 132506789388489) (lf 132506789388489)) (lf 3506491)))) (node (node (node (node (lf 1335443) (lf 3375437) (lf 1335443) (lf 1335443)) (node (lf 130304812884133) (lf 112163608428616) (lf 130304812884133) (lf 130304812884133)) (node (lf 8781650092566125297806) (lf 6125057697579801018376) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846266603) (lf 1044938479052324906) (lf 16846266603) (lf 16846266603))) (node (node (lf 9887652990688889487364) (lf 3539325) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 64324987412517) (lf 9150395800859894513704) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 103363488645132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129722695729) (lf 8707908152260916215888) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 878301994170105896) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 9371900865823608832078) (lf 1564735) (lf 1564735)) (node (lf 1826971) (lf 6567779561946705330196) (lf 1826971) (lf 1826971)) (lf 17114783987)) (node (node (lf 127005875314855) (lf 13422362654) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877768) (lf 1004407181648838694) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 16375873652) (lf 7047258149) (lf 7047258149)) (lf 3293443))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 4228259855) (lf 123159127523406) (lf 4228259855) (lf 4228259855)) (node (lf 44535388905489) (lf 9127198728) (lf 44535388905489) (lf 44535388905489)) (node (lf 110016824868412175078228012) (lf 1062947375842476080) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1171471) (lf 1008913528579162128) (lf 1171471) (lf 1171471)) (node (lf 1098981675319574692) (lf 9150593959243499175976) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827033) (lf 8707745985290935238668) (lf 1827033) (lf 1827033)) (lf 132507124957392)) (node (node (lf 188425) (lf 1080971125838446656) (lf 188425) (lf 188425)) (node (lf 69823216672799) (lf 1004407179635572744) (lf 69823216672799) (lf 69823216672799)) (node (lf 15101305037) (lf 1071938082557001748) (lf 15101305037) (lf 15101305037)) (lf 136905574121688)) (node (node (lf 7046766631) (lf 116559507521576) (lf 7046766631) (lf 7046766631)) (node (lf 8560262142083443769480) (lf 127558314950704) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15369543845) (lf 936838887815643172) (lf 15369543845) (lf 15369543845)) (lf 3522833))) (node (node (node (lf 2751602697) (lf 3195235) (lf 2751602697) (lf 2751602697)) (node (lf 3288702993) (lf 139654083887216) (lf 3288702993) (lf 3288702993)) (node (lf 132506252353743) (lf 8781289767206029213708) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104127393965) (lf 15570108464) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44531361898509) (lf 12886237248) (lf 44531361898509) (lf 44531361898509)) (node (lf 1107986125593821334) (lf 9150593961442522431532) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 8120901717) (lf 738668407435853838) (lf 8120901717) (lf 8120901717)) (lf 112434528969722038816768052)) (node (node (lf 15033958561) (lf 100065222246416) (lf 15033958561) (lf 15033958561)) (node (lf 1614019) (lf 1004393985898496014) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348696) (lf 103365100175396) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436586065690716)) (node (node (lf 92919873962120) (lf 138550008840236) (lf 92919873962120) (lf 92919873962120)) (node (lf 59928551661581) (lf 1004417079266902084) (lf 59928551661581) (lf 59928551661581)) (node (lf 66527500509225) (lf 8707718976887310499876) (lf 66527500509225) (lf 66527500509225)) (lf 3326245))) (node (node (node (lf 1006739467) (lf 3482023) (lf 1006739467) (lf 1006739467)) (node (lf 1466419) (lf 927840484519739422) (lf 1466419) (lf 1466419)) (node (lf 8855446076609906966672) (lf 738667307924226060) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 140203907735783) (lf 13154877508) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 114909770817679) (lf 16107724912) (lf 114909770817679) (lf 114909770817679)) (node (lf 991273) (lf 9150485886046581620800) (lf 991273) (lf 991273)) (node (lf 1007709) (lf 104463134605326) (lf 1007709) (lf 1007709)) (lf 9298276040563618513108)) (node (node (lf 88255274414891845003001860) (lf 9371702673355143708688) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 1310803) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990885) (lf 114359947362352) (lf 1990885) (lf 1990885)) (lf 2089087)) (node (node (lf 26941055131661) (lf 113261912113206) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132620) (lf 7674476113383164837896) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 128108474212521) (lf 114360350015526) (lf 128108474212521) (lf 128108474212521)) (lf 3408193))))))
set_option maxRecDepth 524288 in
private def p32270 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f2e3fe8803114621643e588571f92054279dc4871e753ffe193854f1ffd3e6e7cd813310b605443eac8070fa93ffe4278857114621643f988a110060c343c2823706a13ff619e87828f8b22343e24ffb8c663ab27fcc71b0e2e16627fbcec71f393fd644c88970ebd3fce3fe8803114621643e5885702a214042af4f5f9ebe22827f8c68308353eb62a581490aba213c4518133066a3eb27d7cfaf0f953fbe20a868a9fdb1d443a785989fd701040928fe9803202ea7f3c48b0e9e1b3a789c4871e253f96243854309453f8e24384a29fc30dbc24f45618a6a152c3fe884f112a0d442b086a10ebd3f7e40187d302a53f7631987629fb7121c24f4fd990b2215a7a5c61d0d5e3d2a7ebc11b05153f560998f8a80f730fc03cc079000e01ea7e9c5410eed3f4613483509edb17d47b64fcf8f96228c7e6c7fd06a13b762e385ad1db93f2e2a880c102a93f26256855e9f8f176439e4fc584d639327e1c6d11f693f0637286f30b313ece38c85570dc21bac3a48fb29f7f05247dec551066a05427ddc73d0b5e1c1a7c1c5351f053ee64288fb79132225c7dac7450eb93ece3c68fb18cf619fc2cc4f778a9e3dda7d7c8a3109d3eb63e581509f571c2c39e4f778abe213c45187cb11423dda7cbc54f1f2d3ea627c86010e793e9e4278fa5914622827d1c6010d813e862a386530ef13e7e4278ebc9f3b153c38a833f0f053e6e273855e9f3319c43c24f978a6a3d6c7be889709562264428855e9f2b05243a28551026e0a04198830b0fea22643e681509ee7154c7b94f9384d60d427c8c385077d3e3e416875c9f1b226444b4f8b8aa20c940a481509f1320ec42c889d0eb93e1e1d08835906a3e1644c88169f071d147c0c75d1eff20b475e4837911a20da7bec54f0e863d6c3c18f7b912e3de644c88a48f8720d444c87c29eef054425c87829eeb20d444c87cc9ee713dc7b14f718b8e1e327b7c75d0abe20b641688969edb1c642ab85e90b321d4433d878c9ed7030c0784f69890e1bc476d85989ecf1b8437585988fa721643e94f658e3a1ce27b1c5410ad93d8626a87389ebf228c3fe4f5d8aae1c643c74f5b8e861d72335c5530cd53d6638c8f578dea3d56279873882fb00dc0be4f538a860dbc2504f5181163bf22eac5d50ba6135a2c8c58d0b2204741484f4f808202ea3e4c8590f913d362d6860a9e9716b433241f782e2022c10b81f69e93188c045821b03ed3d1e3b685b50cd13d161fb8224817b025429640b98172002405e4f4389f2135a201c5d10c52100c0d54f418c4607ca159c17305653cfe2dd87009dcb13042618ee49e7b171c34442b382360acc7804f3b8a7a128a79cc09103e93cde1ae83df06d92046426881087ef0fb41fb852c9e6b046c02081249e6717242cc4f3186ba124c1b54f2f82e616142c681ab00260a4a796c173002200640d5858705253cae03f80dd013d3b76357860c8c77186c2d2863a8e7f012476e47378e6e130c39f4865910e21923d8c8930f611e5e3cb80049e5318ac2964f27910e21ba792c7710ed23ad21bfc35f07ea0dfa791c35d0b4e124c1b6488582da011c15a81968fdf22443f748758b661b023bec52707fd1dd63ba85170ef9203e1af837e9013016c26b479d901e21d4442479982261b0c0b58809101e1e643ce87ef110a0a0c17786de9e4305b4021821d031d3c7e02b81a69dff068c0d280110b0a07e277dc16d1dfd21ce0b68efa8f431e8443947e191221f82435c16d009616fc0ca47e390d618f23cdc79b0fc521862bc87a110c13c763308f1b8c3e1884296428f82da16f4364819700160a3a78cc62303e93c5e1af804b0b7e0dea78ac35f009616fc1be4f1389e61292201c01103e90ff6201851507f93c461e583fe9e1f21c43dac84d0f693c363d98f0b910e2032784c16d009616fc0c94f0790de1f6e44387da9e0b18b404b81f69e07046c780c6c905213bfe2de86c90522002c0cb4c0f848e303a77ec62903e93bee145828d001615fc0cb466b8a7a13bc2b546678cce15f43354ef98f763bde45187ca9deb16c43044ef38b6e1dca06ac4bb0f9e223441f40d381a6004406a4ef18d920ac43824eab8e5a3aaa74fc43d0bb63a7a777c1e703be16cc3044eed8d9216bc37f4eeb8b321a04332408f897e12f404780930a593ba6048862303f13b9e2e8861d0d213b962a985670f1a149c20d481b90fe206a771c55309ea11cc2b54613802e001c2dd837c8c23184c2bd8610984b06ec0d78c249dc3154c27b856c9b87154c22983c708390ebe6e183d91b7d0e8e1d783a309ad2eee314868a97732eec5dc84d69dbf2d4c5aa84d6878318ac0fa43bb878213041dd4edd86be12742dd837e9db7189c312852c9db321442f3c899106917962f385730bc920b644c885087c70f141f147a38f4620b276ac4f50aa6116476a85150ad112ce25c84b30f053b5e2aa8385078e114420e4ed5870a154c22c841c9da7154c232853f0ad13b461e383f89d9f30a40df8c3c8d1f18a40fc468d8d1e16143464ecd8e4a0d22765c55102921d1c0a98ec98f063b1e3e9885911553b1604a81f69d8716bc3044ec18c8e19642cc4ebf8c92196c2cc4ebd8a96136c298855e9d7704dc0a84eb98a96113427385629d6f14cc2a5844309ce156a75ac089011a14b2759c5910afa011c0cb4eb182ce05f2757c0410169) (ReplayFast.packedGroup 6 0x1f743da80a89fe7226435f4ff1870a0eda7d6c53d0ad93e0601d803f09413da61b98fda9e8316d42db873509a20eda79bc6d10c621d62781c13900453bfe21586331dd70f842058827103d3b2e2f49004984b1b8c7b448a38a9a425a44cc61d1dd5224e29a8f809123152c7f947cb8a961f2a3ccc29b0f3122360a49032910f139c7d6487f86723b2a436c45b1fe121a62aa900882fb16ac0be485f82e23bfa42ec1711e8121662d18f36880705c4201484d83723092403c2ab1e05054e2a881528ac7152c2b1428382d60a0a1b4c35d06d10dae1ae836a86db0d741b6417b82ce05ea206c54d081912662428498892b121424a47838a9e1e0a0abc55102ad053e2a8814e82ab15440aa47858a9e1e123c0c54f0f011e262a787888827153420944118a9a1042205c54d0815103e2a6840e82ff059c0bf417982ce05e23fcc8070ff1211e42c884690872164421481d90b220723d4c8870f51212644988489017224c40547d991261f62425c89310d9208e43f88228f7b21fc3de483f911a20fa420c8991081208644c8820908b228c42247f391461fca3fdc7fb10d1204e3fd88129063213441847ab909a1eaa2bcc8910af11e5e44887968f7322443dc457990ba15e2424c85f0af1143e424850e908f212c2874845908a143a420c8470a1d12ee42084ba907f20fc25d4843908612ea856c70d205f1d1c0cdc149205d05a60b4819a8ab7152c2ad50ab826e05462a88150a153139c2aec54b0ab9429e0f9858d03e200641484fe189e2150c7f047878a9e1e1a1b8c54506e13dc62ab8f70a14b05648084fd782e63f5a7b1c5571ec53c8e01a8f229e7305c479c4f1f82de3c7a7a8c1711ea13ba60b88ee89de316f47784f0182e63c0277dc2b11df50a3e158828ea14717445dd43c182e20f02347c1710d1d065e0b68196832b05b40ca437786be0dda1bec35f06f91b3e24586ce9d8b05c4762419182da06420c9c16d0325063e0b6818e835305bc0d441ab82de06aa0f8c17103e115be2a9856e8adb154c2b6456b8aa615aa2b4c5530ad1069e0b781a6834b05bc0d241a382de068a253c487094d128624384a0894b121c25243d186c60f421bcc35f06f10dee1af837a883b155420e45718aa615c21c6c361071907e60b881f883e705c40f941f582e207d220fc555083d106e2aa841a8843155421044238aaa108a3cac5570f291e362ab878c8f23155c3c8429182e60a42149c17305250a2e0b9828a851b05cc146478f8aae1e3a3c9c5570f253c9e27a8f269ebb1d247ae50a18686409a7f3c71f1fcd3d260b88f489e0b05c47824ed389ea3b4a84fc7390e6e3b3c38b9004a13b0a1c2cc509b870e135a84cc6331d45425e0a7850b081942561c2845d077d424e3198d9aa12318cc1e283e0a11f180439a508d820e01e21b8c4870dee0dc27b8c7231ee1422e37b86e71f614226320901ea10f1724307433d867a0b6a842d0230f990ea61d484d69e4f154c29f84650ad5203631e8f271019420e44e882590b22092840c83b1139401e2a99006a0ff0e0c1f1839b1f0b3e14410507d8b66183283dc7390e7a1b947b650798c66360a2afc54b0abd41de3a28f6ea06704cc8195075866e0b6a44bc899112e1d72839c88b0e5d41c6236815aa0df1cd43b985d90c621a9a836c55102660542835c15f1b0941a621790449fef05b47fb506786460d42832c74d0e961662831c45707f120664468818a07f40fc39b50618c9a19042cc505f8a824072569c42715a5417637486f91f612286451854f11421e0a82dc5531ec5416645188a11ef1415e42788a311423e663a38f98a0ab194c3ba50538e3a3ff637787389f330cdc2a78f989ef31d1c7fe47f59ef21fd27bbcf7720a312b42558ec8a09f155c341878d0f221c941a2504d904e2052816c7470a9e40b224bc485092d412e2a9856d0ad2412623b815aa08f0d9c74d504587060e7a251c4f30945410e0b682bea0831c6439c503d86ce0e623cfc2bf207a0b02002c005109a1e7a7cdc5511f353bf60b88efca07f1abc3ba503d808e064a7f8c3851fe11f1e40d87c69077216441d47bf900e1efa413c8a3104d40ee75a9039807202ca81bc54f0e1a40da78cc1711e3140de33886ab0f0e3e9443b44a3890e128a7f0c4871fc13d4e2438f5290fb21fc43e4f61898a3d8281ac5470ca61dca767c71b0bd21cd224fc5470ee50dc61b8849e89471bb425141d59bea075476747e590fe1f92819c7450e1a40ba7efc3250aa209a40608fdf06a140c67c687fea05f0ce4764c54f1d9140b619b8782a057176c1cf5013878e14b242bc32310ae21644018f9285b7152c29a874320250b6616c84d505b540a63a286d70eb93b267648150a04f1c9480bc557202d409620a80d29ebf3d7c1a850118aa640427b7c54b09ca14d47b7502391321fd2810c48506ce125241ec8a3107a12ea80fc71f0e46166280ec55308e213d42b44805900e201280dc8a9105721fc41550198ca611bc1ff50178e921e3a80ac6fb0a8a1dda75dc551067e3aea809c7831f4e157a808c4770add403e2a783411f31403615281428ab7138c223855aa0171734306500988c61082803c53f08d615a2802c5f51ffe1662801c4b70285400603081429ffb153c38a8ffc9fff19043a687729fef16cc0c84ebb8e863fdc75d44a38a8a128a7e4c7471ffd)) (q (ReplayFast.packedGroup 6 0x4cc2708c530a82228c4ee90e113a2176c17789cd2142278438682f913960c440cd86d10e5e22248dbcef722b5066e3bb87410335438645189dd0a82265c0ac895b09ea15a422c89d50186475c85089e11a0f1c3443f48a38a8213844cb813311aa234c0ac895b09ee44042128d0713c23bb44e6871d20a61ce439e89cb0da2176409090e113a201847c3814313a61f042298ef7104e228c4ea50e189c23b4c30389d3136214dc8db4eed82661c548704d078e921c647ae878d06a6410439e87790dd61b842e391d298a7273c8e289d7090a265c0ac895b13be14e468389cd18a6277436a91f713c21c941a191f513a2112c2ed91eb098a159c16e8ea71dda3a828fbc1330e861c3489051f589ea154439283431da61e3c4e987450292145c31985690eb2116444a918913a9314e4ef853909ee1c7439c873d0da217648f58c5313a147ae27081330896018488b836713a614fc2b48453229a2752629c9df0d26181c76989b10cce274c02f84450c663a8c1da8c529a0f47644ef853909c2265c099895b1a0e2744225806123d627848f9c7430e2a44828f5c4f70e32410439e86d10bb245b488b87cf06ce20644e9839f0a7e0e0c2b4845313a9341e4ef899712b61a4c769866713a611143198ea308b2275406180d31a0d3eee39291eb1f7641028f8c26d018203c28f7c9e1067b1c5419e51ed8dba3ed28f5c71d20820d0c39e878f0f261bcc8f4c5c71fd9479e3c7879320821cf43a8874f0b8e16bc2cc51e586763f2a8f1cfed0f19478675e83310292213c77b90aaa3bf05248eec33502a53dde0a483390e8e3dda8edc043032d17fe2f985ff0b31476617789dca3af0bbc4e651d58b6a474e30e8598a38b47144eb51d1a12e473e763915aa39b3c341b451678186459c20751cb8c0e1cf28e4c2eb1399471e061814ea38b265c4ec91c39d7a470642791bf9dee3ef60a48fbca37b0d0c7f6878ea2b705248ad51bb8c66274a56dc4e109ce2b6a8dcc8511396179c8a451b780be1f0a8dac8130fbd46ce72d84931a8146c634386850b3146be2db837aa3431e343c7866d063e4684208438d871a135a8d6c63323570d9c74e51a9912a1d628d3c0c3221543e629b83e321f212528d2c8251155468e3a28844a34320bc3ea8152a33f1c5441f88a6a33b053c3e88673105610428cdc5af1d8646662c38700a32f16ec1bb519586161fe63fc889ea3273f642af51918d8e1c028c7c087016546361c2841aa3171a0c3c650898c9a42228c4c3c51089461e329846f0d81461629483fea30716ec1be51818706430287ac53109b610ec1b390f4a2ff0df42db83fea2fb015c0d548a38706228a768c4551da11f8e2bc87e2a2f71c6439e507b8e3241ea8bcc74922ef1c643c651758bfa16628b9c5bf101d45c615e8eed058945be4158854a2db0cc40a490aaa2d71c5c14651698cde104420784b722cf142c0a75165870a11fa8b1c61d0cc93eb62778faca2c301540f0515f89ea11c42b8515d8a7e3b82897c4f10a8a194c2338f5306de44ba7c3c3670a6e3e1c24b515b867241b28acc04506f5455e2a781350e2a210c4558780a2ab102c80d8780a2a73e040f451518266030c0a187c522090e8642988190741453e3018736a29b0e0c061914d22091f0e3e18498a29b20641cf514b82421f0c8a4500387420e7c2499002a29314e409086dd0931451e1cd88192209451627586d1094e0d9439683a0a1c30524870514380a201ca8a0c743226b1c3489a48a38186228a89fc073227b004c092513b8f1e1e3418f866d02aa103c89cc82b0fa144de3a18780a16f42dc1de51358cde1e02899c04506f944c62a08568a25f0fe41fe83cb008202ca760cec107920fe2896c721050e1b3a895c5090f010f361e6867d083544a629f901ca24f185c2cd85e30c7a212c431488f9056103a35dc70d0e8620fc42188a71136223c35d51258e86448e3868780a24303041a081551d8e1e0a88fc03b00e5447600c8124a23716bc76191198b0e1bfa88bc3a1106b20d424a511581223bf2889c83f220b1f3c41488a29f3b0cfc8828f9ca2231d1c887c70d0f05443633c8786882f3b6c20b83d09d9f3b3c8328776a2170e0c20648498bc221244315109807e0de2883c26d01e13c0e09d8f028d771e0439787590cda176431886baa20b22ac881c7d302a9440627b8568a1ff3bdc427855e9db33b6424a509580de425287ecfa70abd425627c8607212943ee1b3849707c243e64118838a1ef104480d8784a1eb125c2f388510ab943ce33986a588161a943d1c7a311013e161cc8f8507c140ae1c1902aa1e31c34877c7430f0543b631986a8a1d7139c2b150e986ce344a85ec4f90c0e42f41de50e78b760dea872c3c708351c262a0856e8e071c242bf8702a1c713dc2b850e18e8e0cc476450df8a16103286ec55d1db2126286dc5d1035543662538f170589435e3a48790a1ab1c943c750d389ea15a2868c5b106f51f0e3e18142a197432c39750cf8a7a13bc2b450cd809616fc0cb50cb896a0e62864c4ed0ac5431e34190c58e921e32861d08b0f1943061e2840aa17f0abc0ec82dea17b134439d50bb9fb63f8c091837aa1730f84284875ea16f134439e50b580920dea7dec1331f7942ce29f8568a16319bc20550af8c0e0eea84bc743201d40ce2d88376a01306240c3880ea00b) (ReplayFast.packedGroup 6 0xbbc6f34e438c3a16e495f8196859342841888de70d9a395c1648e42a59f390c14d8299052e399c6a0923b1b8d3bce2a286f71de63f6a6f3d2cf05f2379a967cf5d2142281a6f3d0a10622278a6d9cdb31bce08046e24c8b9916379c1068dc4a59b371c646820d1bd14b2e6e382331b694b2614b8d66a58f0a5c6da52c59e0a18a4961cec50a5938fe7168e5703fa08040ff8de31d2248a465d4e1784c2382a703c62903e507060e08da09b9f281c14089f29b57390c6e8820b1cf135166a28dab1c7e07f46e64dab840208146db4d459c2e381c1058daa9a3f35146e782a51a3d351615182a11a894b062dc8190a57f0034007901ea2fb17448be5251a4a23ac295ec4e50abd416682c855ea57707b471352b9881e13f42ae52b78a66157295ac53308821572959c0452563021c05a52af811602d2956c6c1082a1ae2630c0e118c14aae02384a6a553011c02584a0a54f16242c7868aa54b160c0068595024a1c047f1528988aa4a22951c1370e1e139419f921ba0b2486c2af5059a0b2213a844c77921121dda7dfc84f1dee3efa917d22f10a14a863e8882b0f9e15440618383107e140c206529f8a12102a8d2c3c50cde0f948d28780a53b16d4380529b89de14f494bcfdb252e3f8a366c28d0d9a1b2c3c752999fc63f6c08d92978092049294ad06523214a4e0628ceea5230f3c0114f5389e23d4a947c4f1077d4a3602080450941430e8328778a1131d2484490c2a517407c3c9406980d601a40115229808648a2944c683078e1afc20d85ed0bf213448f152878a6a4a16273855ea507178c3fd87dea503181435f50ab81221a3a451c8a3215549fe1058daea4fb29f42148a7ea4f71634382524b80de492a93cc71505b549de842830aa4eb46d41b45273803207d2938c5470cbe1de269ec209041e34f2937c5e300ce1eac433447f882a11fa936c039016949ae1e2840ea4d3089c933c22f011607e2932c6550ef1498e36a8e9294f704d40998a7aa16310f41e283832161495e29f9256a4c311842b7525f826a04cc4cd525d8e1e1c3450549918a9e15344c852198a7e486292dc4f508e615c225dc81b09754966230868aa4af11b42b752558c661d143af525387a214b2920c0c7226744cc0ab50778dae41da423c847113945461c191509f133e2424c4ca7a482329c1018e0ea4a31f6c3d9524f8c721d7a926c827081d492e30284750775492632a822ea487490c92592491c11492e0fe8209192949261018c9ea48736e49218daca48f07f41058e20a48b0814724524383fe320a920c1fd0412326a91fc117027948f62c38704a477011c91cc5bd032d48de32a8226a2a301848a8523589fe157a1d9c53709310e9e1d983a709ad48ce2e585c909ad48c629884989f0f10f47c34b2189c213b42738b20a45f20841f2454b8b5e152a916c6530caa02da450c8a10ab948ae77386bea45316e41108196a44f155c1a6522586ce125a911d0811eb548860618c02a43f00240fa50f986ce43e290ec45f0add486e28084ff1d914866235856e98ab13d42b64c0398aa300c0728cd8a42f11348545215a3720eda909c6f90ee948462148886a41f194c76851e5826e4792906c0c119fd482e38e8fa89143228442752098bd21cda903cfaf21c104b62a3865307f104a6096800b025148167d29110a40713e430083b6a40317340d551ff88de042a8fecf8d0f9947ee13683351cad47e60048072a3eb0cd473e51c98e5a331a8a3c4f71ec943ee26e90fa9f97415c75e4adb8dde1cda2a5c5ad0ee9066e4e7819b0a9605644ad899713b6275c09984e115b6417c4e880611f96277417789cd2142278438684e1090a04cc2a8874722b6052419c87cd0f9e1f4c41f88ab07020e0c3c489d50cda117c20d83c3078e210429b89d29f97417c4e8854109ee4404803842508be274c4ea836701860e0c8a34adb932e256c4ef8adb13ba0bbc4e6888d13c20d0c392878f0f26145c3368683203a27544e88335018210cc1c18fcb226744e42084adb93be14e427084f7200e274c56d89cd0e3a3ea439c873d13a21b442ec806106ce10fc88b4adb93be138424291f509ee04cc46a88d320f627843a1833f0e2a15448f287cf0fa620fc45583810f1219b433c89d508be106c494c5150ad1152e0cd89cf1252276c4eb89d9239242844f0854b13ba1c3475e884f1f4a428481689e08a97265c8e490a113c2275c4ec87470e3a3ea44e8854b0a62121456d814922b605743e68ef71082213c1e190e1084a10ec4e985470ca6461c1fc83ff0bea44ca8e4c9cd23b227348e491f585ca272a8e4c6ef0e6e180c8e489b0a3df050c14c830a9f9704cc7e551b9807e203a7b7c3630a5924a656d819b139e276c4eb89d923de24a44f089d91d7a213c77b915b132d24a64ef89d706861c943c787411252277436a8f6e9253276c1a187250f261a0c4ea88d511a61e3c3a78fb113be275c4948f6d13a21cdc21786f3237243828f7c9df13b2275c56d89cd05de27748f789cd132e1d1438c854b0a62121446a88d3029245b43e68ef70bce21044279149078643844e584251f5241ec4e884c1085e314c4ea51eb84ca30fa8e9c49506ca0fea8e2c85b0f7e03c27ddc3411f9524a638c83430f1e1d3c27c8fa9125224ac7dd50e18a621572629c6830835228e7d78ebc8337273c8e2899713ae))) (q (q (ReplayFast.packedGroup 6 0x2d72265c295261e1f643f483d307ba0f7c2658bdf25d600fc5f2869f14d60e3c1bd857d03f129ae941868f17cd132e1ef83d309960e3c1da83ad17c21a7c941868f17c5132e2aa85570aa611e423d869301b203f41a4868f04fa0c8c5b3824317b1092e0f1830f005e0a540fd930f0fba1ed410b8555099613342a984cf097e2cec535824b07a60f741ef8bbd17720eb423d810716f12a962aa8557001207bc1bd857b15471a4435c424b8aa6092c0514a6b80fa01fc5588b6292ff0c8c4bec335066e2a3243fc055069717440d34217842e0c3c12ac55302be2de2125c0d902c22de210bc1e302ea0c3c04d8245043208a410b8beb0aae0d244bc8bd704722e8210bc5570482085a10cc5570432092c5d6824106922eaa125c5550aae0d247738bab04722e62122c1e3048a08cc04d817503d608a411b85550aae2f641188ee7173d09161878a68842f0d245eb41e383c609545a741e384aa078c1878555042e2e9c5348bb7049609145b18aa5173509560f1830f04aa21fc1a549758d262fb43468bee90ff15542ab834910fe08cc11f8239155121fe2aa8bab046a08c45b38aa5173d0d2e26584cd0aae133c25f8b4d04660d2476f4255842e09545358b5684ab155c4bc8349169608e45aa41e3978e09542aa81e301b203844bf41e383f62f1c5518255052a25f401481790fae1f843ec87e910fe2abc02e85550aae2acc31489790d1a1a444ba86930b82078c13e834f15762f741a582c7174a05a60278168957b0e5c2f14abb8aae2ade195832914e52ace5518bee955f089c11285551566021c06b80d300ae03dc5ba823116ed09565518bc710fe15545578227044a2acc043825501ae2ce402b8231166d2ace2aa855715663b9c55b8b6104622d7a55bc23526252ace5d6823516dd09562aa8254955f2a8c5e38aaf04362d5c59885550aae3b9c5a5823b168e02445554aaf95462f1c43f822f01162aba558c55515552abe2aa8bc9167a25e45ce823b16ca2aae02880d695472f1c5518aab047a090c5b2855501a603dc6ed8b7495572f1c5558aa28d371a6c556c5c30bc52aae2aa8237047a090c554cb9916c22a9602b808701ad2a8e5e3887f044a29ae11e82431696376c5a34a698aae0d2212ac0f501a509461288b9b1bb609545b1497f81a62dca4bec87f172d192e325859892f315542ab89778c524c524bac5550aae18a4491c5c70d2121fe43f821316b521fe5ad887f043a2eca43fcb4903024c64491887f12ea25f46838181044225f44ba897912ee02c44ac497792fe25dc2998f7692f3155426689791572041405880f715562db45b586a108762a924bfc4cb097e040408280f716da2dac350842f08522a8c5588aaf0c020efa4bec5550aae2aec4bf8105016203dc4be8ab292eb15545358975020a02c407b8a6912fb10a45b5487f92464c645a481810aaa132c2ab8553097e2b0455a897d0202041405880f7155a2dac213842b15522af41df8601157e1c342a98a6d0aae21fc5604923a63208840c0816d0aaa147428d85532636052487583390e8e054c3ea88ad156e248c55a887f0e1a2afc3c2866d0cde18bc55e84cd097e4c7639e87390bd23f0255bc1490672054c77b884f0aaa133443f84ab0e1a4c7455c8563089a1124552cab71f522a92875c1490aaa155c2a98ac1157610dc875884f1dee4772875c5570aa643ac56050e189b6438298ec4ab086e158a98dc18113294c6611a8bb0a62f1c5426d82daa62b1744348531384762e625bec051019d2d260c08b4904262ddc5bc823716fa2de411a823116ba2dd4988c5d11e3d4c3e017817897db1a645f68219046e2ec26edc5550122015c06b4bbf8542376a5c7cb8f177e072c5c24b8f838607445c7530d80620da478680a0a61700a47584f078b4a4c24783863ca507170c2cf928326113fbe30e85d10d623fba984c02f1d614c1e78b837b007e07a2982c3ad1e2d30a62e8835f02e23bf48328009012a025c614852c8aeb15cc2ba863ca60719e43c2530189aa1e343c785d105aa06aa958c03901ea4ac297fc5af0b8e18a476186e30b314bf630e8660a5f703f424152df80a64b7a97cc4f30a8a1bb47ed52f78d020e2420d52f5876216c401f837ca5e716b42da8734a5e3138c2b152ef895212dc2ae8faf02a14bb664f8db9041e3922933d26703e54bae01f85b107620dea974c6230b72085433252e78836035c08552e58426010c05d52e391fe176c47352e1842a4b02723c4530d15387e43e8854985315142a3880e983f16dc2dd8774838307040e381bb03a6307a0e0c1c1039a06d46144c219c3e39320e0c1c11841387e6ee82091965375670f8dd503fa391a96fc03b00ed374e6e9820319594b76162811b05251b3696e86cd192a081464146cd840e1b3296eccaf1bae080c71052db8012006409352d9800e004c09352d7803a003c05d52d5829a14b295fc5b90325437626d90dca40f1efc42d42c985920d5a721c4db240d379e2298568958f176c7414a858b7a0642366c20f1b590b267ae90a106224afc6e792bf1bce0c4c1888f5d05920b9456342c985924afc6f390a106221b3418990170e921e447ae8a85098e1d242ab8e4325aa3d4470a4e4383fa08046e58e431ce12a161728a84a5ab32ac70a820d258a1dc47384a8586622a12969c62903ed4b461068e28a57f) (ReplayFast.packedGroup 6 0x4c9e21f8383234945868b081e8a62b4c5444a532586860d5a3fcd24f03da1fe2450c3371141493e3a2924ea64719142cc532196d206048b0d16100e51fe63fc830ca63f0ce488851658c7202741f243bd877a45941dd531b870a032a1ebcf8d0bce14ec26f86d5092a0f5c7ce4ed988760d9c76c855ca63316f438053159f4a43c286cd0d91fc50f5e1eb8758a1b313c486c531380aa06aa980c443256d49ee2be927aa5cb05b415e52d183da0c323c1cb5b0f054afe299928495c30bbc17c8ae0a52314340a948018d5621f44005255826640ba7efc1491fbd4916222867324761e8c5b3523b8ce649aa917d03106a1489600380090199480e27a84591f2146961e280c3029e468e89c840c9103443c286906c904b209444051758302077a804c3610912135a730c6370d5136ce80481e898df36cc637820b03fa38ca637ce61040a383a633c57d0b0a183a632cc6f18ca082c633514b82e605bc16f5149898e122c14882dea20f07fc96850ed9a9639fc2498e8886430c9419050eb877e0ee486ec5b1101d3e7624285371081008e47988f700453e2646e88db004520d641a83989f0f3e945e94f7d8292468a7a0c2c5057a1b241494f078e1a0cb47be46a58c66176c21e83c507061a92545c53724490c861908327151509160b782449dff083c7834eeb8a764952773c4e122953b7e26e8f86812714540494e43826e3e726f3c5ad1e81376e18783569ba714c486e4bbf854a2efa692c1fd2489341e1888932861316ec1844bef8a7e379a5f6c05926012fae029923e97cf022c9724be5812207c25f1c4f720812f86270914890db155c436417d82ce05f242cc03110b1201e0b9880697bf04842738531093220cc77b906c96c713bc5b14bd9857648ea5eac54122010dc6278837097a71d1c193910e97230c2c3fb90230fa622945c8438b8842107c1c592908e471c8c38f8fed1f621e4220bc52d0127024c20b4bc9878a3baa5d3c3c50a763bfa4a8c2c5057a1b2437f494f80c2441a4a4c35f06c216242c084f1174d24ce3778774925b035c086492b925624b44a4863712a124be4a7892f0daa24ca4a7c6d90dae253a5e0c1772599251e36e8f889257251c31986391255251e4a38635124d2ef621591a4977313bc29e8fda973b0d8c2c783610b1211845ce4bad86be0d8c29f846d07f12eae1af83610b12160427a8473174f0edc1dc806f0c152e96187835a974314fc2b64b9f8ea614b25cec68908352e6e68f82971a4921363448422838314ac3bc41b3838206cc4268da5038a30ba5cccdd31c392e460a483390f062e3e25c81509713180c0f34b8586260d6a5c1c00f003a02cc05d8b8188de04b25bec455025b0d7c1b1812c96f714cc21483c5245e43825bbc46316ed2de61af83630a8e194c2004b7786c60d846294b758caa0c543ba41b3838230f46e081b31be92dce1af836124052dbe27984a096db048447b4b6b9c8605425b4c18103d10f3e1308e0c8197032c1e7841c8c3f4bf4330861f0f192d9e22290ec96cb116c7f84b638a7a1282184c49d06f90c1e184850d060d2d8691f8117000e04925afc5f122e918962e386250b311d8e27b871923cd1d6e3ad84ff0ec52d7609b814e96b713fc2868f9a96af213c7d29302969f1f54456878496832ecc5a08ba8969b10bc506437f808a16dc1bf4b4b8aaa2d26003800901ad29e619a833714f12cee0f881f300122cea5a3c25d13612d0e0b881f50b1e008a5a0c1fd17112cfe00680ba967b010c95f4b3b8afa064a59cc08b03e12cde2d9804303252cd62e681a4966705248364b318b66077401e81928353076c0d44ab78f561f72554c3b500e929ae16782c28353173402a81a882eb05d42ab8bd1061e0d2455b84cd099e2aa453582a905b92aee197833706462bda55bc55712fd2ace2e881a49563015c0d14aaf8c2e18f2535c1ad176e06dc0e781d114d62e7a122c5cd04892aa655781c3036207245544aaf971e06b45c281b7039e2e044ba8b34955306b45c78b9b12ea2cea552c055034d29ae0d281a30b9a01545a04a6980aa068a4bac055099717340d342518a3a1444932424b820e1afa120c4cb04960904128424b84962eda265cb6f17b208fc5e0417582ea2f4212ac5351eed09160d380170b3108663da809e83c7031c0a941758aae0c3c0ba8181136e2adc2ab85530692057c5bd417582ea0c3c2ab81e302ea2e14119824104722e0c5c889791701085e1a482dc83c70d245c64175861e078c04d8175042e08a412a82450431085e10b829503f6078c98787d70fc20c3c26585550aae0d245db832f04a22f04314869112f217040b48b9a8997085c14a81fb03c64c3c3ec87e9061e15542ab80e5069225d413e832304962f64347897901222e7c11d8b668497090c11e8b671bb62e7a10bc1e302ea0c3c04d82170c62092c1148a69099601f403f855706922ac43478b6704822dba534ca6b14d22cfc120868f168529ae2ab809116660d2411f8b3e8997078c04d8175042e18c4187802f052a07ec98787dd0f6a08a41258557099602441a48a6b07a60f741ef8aa9047e2f545e983ad0aae0c3c1a485550aa611e411f8bd325d62a92554c0910aaa154c5b58b6925d60eb4552847894d7154c05180d901ba05845ae44cb852a4c3c3ee87b5005e15542a984cb0146036406e816116fa)) (q (ReplayFast.packedGroup 6 0xbf4276813321e615445078f85143a1c349ef87830a823b8c50685db087a141450884610cd636545094505887a42c433783c5070620a48aa8505107d4f7e17e8f85143a283ca178782a3833f8c25384f11e2d3e1617e8a0f09da43cc3a491c10a8250bc7718a0d1f5a15bc2ed843d1426118429b836727be284436883c507061dcc3188f84a3830bf45078a1523824afa391c7230f1d50d6811830c901f16dc407543386720cc457b4a9b85f20bfc54d5431a65228723c1ca15257e213c7d28782a85f0bf48799011142d50b617e82ff136d50ae1948fce9d873dc49d18ec30ee50c260248308a85309d41a85427841e360a3e5c7cb06a14fe622385628bf3079c0ef85f9032d3e1e7c3884ea17f079c85f81dea1cf12848738fe2a327464c40152358a8e02c432f93f89c3f13943fe88031f4a3f6491a46ab9c3e1aaa808c5412021509637d8f3aa84727dc0908a50a1b3151486c5421909e3bdc7ea541f8e9240d2a0ec81b10a9506e28b878e912f1d1429c8896a833195c11754178682054aa0ac383084e0e6a9e0c3c52781504e2db85b51fb5503e0208126a81720bc3ea814ea1e743cc9ecc2fd143546762188383018e4672879d40b24ae0bf450782fd21e6284c36a940b281e285c92d93d9087a2832879c2fd2816503c50b866b084a11cc23090f3141d4f669ec8a0ca1e718cc50690f31421502ea05940ca8231f347de540fa816503490c940b281a11dc17e940f143a15bc8af8d97141e145c5068427209e2842a07d40b281a11dc33582fd05f20bfc50784ed0a76284c4db89e50daa36cc1a08a0d11020d9c4198494a81b0bf450a540b85fa286c27691c127d550261988f9a928f14e44a34db380de18146d9924a9f3714d47cd54079efa0f0c1ff5405a10a0c32a01c5352803470494249938daa4f7a4c7ca4f14560d9c51c498d932626341b3898ea46b48d4887517fa2fe0fea9ffc2370619220e6b5823b19b515e62bc8882a7fb3be407853fb82922e427c9c3251f254fe61e3845707fd4fde0698cda8f4719cc3d153f59d6a0f429f9ca23084e28f29d3c9fb084e27fa9cac367272a4602946d28d01691d661f093a70eb13f3e7e781509dcb3b94341845f0a2a145c20d84d10f1946062139180a7db213c9f68ec8a7e313949f551d390760f0c8e953ef8a723ed29f2c53527ca4faa7c9c7cb1f254f9642787cb1dee1fcc9f2522f8e8a48bc3ae456b88a615aa1b9c37317714fb6280855ea7d714d42af47a38d561e8c2084f3f89423cfc7f150f3878a0e0c2ed90f2a7d30ca40a950b98a7642e29f3c4750d814f960a98351046a0c329f1c34f0632362a9f0c4770ae14f7e21e93d8a7bb04bc0a853d78c66294a9cad39527ad4f6e1b393d6a7b314dc1b385db11154f5e26f853709294f5631886bc9d2b3a549e9c5b706ed222e274888aa7a31d249e7c3450f1d4f361a38d8ca79714ec7da53c99ee216629e3c6f90dd216629e2c45f219d40f621e903ca19713d422c85689117125441c85e71036222c86553c38c5a0f42258c0c3078a14ec2a88149064a1d140a984af0f9a12c44204d9586ce36529e0c3831f094efe8fe916ca34f10fc1e291a6a77b15ec3454f3b89de3cea9ddc4b521814ee627a838508b20ee2572c6d715c94ede3dd80f0a42b11641c284f5242a480a9dac5b70b5a0eda9d9c7b10f4d4ec6222809d0c6e0f926cacd8f20663652772c68308be48747728568a75f46c43c644af8aa212ba9d6cfb10f194696392878c895f0f14061842d234a053c25793ab90821f329d4c3c526854e9e1b286d11771251e0908946a74b067c16f53a38b5a18229d0c3c51f39493e29d924ea73f0b142da8950a73b1b543ae539b868243c23fcc7450a761fe2440cef71f4a22029ccc827082548ee21580c724754e5e21580c702ae44e491d5395905620e2287c82b0a1d2c2e1928339161546662bd9198a32b46547da53938b02164c38053918ba2079a9adc57b26b52e7e2c9858f06c62e7a9c7c5810b1218229c6d2330c112b9636a8af0909b16241b0858f06c621322efc5df15c90f5e2a881490e8a0f5a9c5c05101994e2602f8c16a2e7012c8b9538786f20ddc78b803f0b6207a29c2c6b10f194e0e0308c1ca70301e460e537f983e0dda9bec04703294dee03781e6a6f3011c99b43cf83da18dc1e7537783020b1296ed2dd057d4dd608d8290a06f176c81b5121826644820d1c1a3034a01642ea537389de3cec8738b62a6e30eb47c0837aa6df18dc652c277013a32929b6cf0309ad4dae04b81f8a6d33c14296536782da05c411250d98df643629b2c4c3098a0b7a9b1c1e903be1734761503784da40da9b0c181045d43461d590d08c4316dc3108660a6bf188c330535d8b5a18249adc5850cc14d6631181f8a6af130c26282dca6ab15f42c68700a6a7030c206529da6764a728c8c6c70ea615f48c8535180a201c29a7c34321a94d362be858d0dfd4d2e68b814118354d2616c82e102720a42989c1e1262607a2997d33b265d4d1e09991c6a68b0b4c16884d6a6871d147be91a8a68312fc296533f8d924c6299ec5b50b6e129a99dc57f0b1a19827bec5511ef949361e280c524994ce621492b6a66f16e40cb5335811602da999c26519e91e0e38683410f054cc62de8194a65f16d437f532d8e921de2995c2270e9a499a994c70d24a9) (q (ReplayFast.packedGroup 6 0x2202a6fc1291a955196a329146a4830e0c92054c9a1061d8295bc4f70a820c4468386ef2992533a416c4e30876493c41692b6a0eb1394386907497231d1c0a48339172153761898356a9b71d1496849338caa24ca8c9d19306a11b7e19585798e8614d427382fd0abe0b6c42788510e261c447d28f8d0f0a1d7c3ae86750b420bc42bc86dea32b46544018fd9250d53660ad8f72a9af3e6445694d5900a4652a69c05b034d53467b6874f22ed46561359066a1fb1d14140919497a7139487e8bd2a99f1ddc39b87390b924192828d051236e213aa66c32d171e3f32327c64f0b31532e29e8f8126e5532637994c78b5a1cdaa62c7190f254cf699e84a71fc60fd427891589313173478f497b92f6019402f8988a98716c41be4f3187b20e4c1b4479d87560dda34bc4931e621e7436f444f8d2e102422754c18cae0ff2a5fc3b10c1d52f610a8b30a97700440048070a9731a6455754b78d2e2aba0bfc5a9054e00cc0bf4ab780562adc03352b3a5664ac41dc52ef8d06407c8f1460f8b62183a869c47321a5468e06c80612701054e063832902a64bbc8d14fcf82923f3aa5ac2a1052e351a14ecd1b053a3622a59cddd1a960a7473554b1988a0e5473f54af89f213dc241498b8d460e5c4c554ad82320532a55c5310a6628c2a54c3c52755481e34786bc9b031c143ba4ab7956e05f2077c443013a3adc90380ee9ac336046b04b4784c62d1a2bbc7e10fde05a42bb8282a94f22747ec90e0a94b00f4a51c5b30329528624684870255527e72f872d1ccd5276364828c96bb05245ae537d85764df2a4dc04d004e036c03352ed812207e2641c05100e60024068439fa5da320a09fc4eb096e04fc1cf50558df60c4482a4f879f0e4322a4cc32d0e861e14763906ca3cf0d0c39284f323cd525e3419178a7773e94413867927761e02a4ac011034d1c063838b6f0e01524e0e39308a92301540eb80769ac335740e88d60a5db52449768209195d5246107820b193d320e6eb8c8325d936060e181cb1b010e362ea838c9fa71d247e9548f8c5607ca499c31512653fc62288ff0a91b3d7c5e9548b8a8a1d243b954899ab20a846f5548782320492a42c48709161c1a4a7c44b129d51d61a785048f2b1c943ca512b8822103c25a912aa6d710dca16884f28ea4daa209c15502a612dc25c850b0a1a104c80d8788a9070e541b4548188ee438aa3bc6231e7151c609d82dca7d305249f45443865a510aa25cfb3283d17ee2fd85ef1fd941460a4874720a2158aa21cfa51dee51c2a16c8271dee510a254c7d1285a20ac2548410a6d742a42b184fd28ed459e29a90a8a1bf030c77b882721be0c7c3c9866d22cd4d4e21b92a5a1be213c9a95231802a006c0664f698a6a5122294c6f109e63da2049c5290125379e27c8de69e5f136c918462189b6512a1f4c3e90c412a2e26e8a8a8c5b18b49b54f2d859e3cb479781f88d77153c35d500389d6400a614c01f254925e64bc8c28a5ff05c497f52cf852a4b3a950c4332541445e26e9116a37b1c948de47c389c21f0a83fc42720fd51fe03091eea8fb12d43c44fb98a6a3ee49f5547b8dda3f82a35c4f328d551e615886c90e0d51be427929186824a42a35c6ed1ec94a4677b929128d54d4e061843728de158c28084fd0952054c89c9352a8ef12b4a05529181824a42a3ac5012151502e061940b081d51ce2fa873aa8e3054c0aa850d09654bc622492f0a8df10dc85490df109d45be063916e9ba704846e9546d8c061cf25c7cef71f4a1e143c3850d171d51ae7d28ef7068212cc7dd4c83841a320a553c71b0e7925ee4bd8061154d51a61b1835f0801519e3a1875ea8cb1b447ad5103a60622ac0639102a8c70d043388b5b0f0a5186455945f9fb21f4c942850120d9486e2738133067e1c5490d4fe589e63f92a2ec017003a0d84066841ca1bf209c77b80c302aa054c25b90dea8b704cc0aa53bb88524eea9f6cef723b922065ad813309ca1c3444093eca637117498d4aed8bee2bb287fc53321fe4772814c53520512bb62f5859895d32ba421a8aeca8b3195c1ff83c926d608aa7b7c4891edd515e12e8350a8ab11342b154538b02164c38254518ca6119c1fc52e582e64b92a27c3c7083d5136416875ea89714c424a54498e8a18d43af54478c0a0eda809c55520250dd61ba84a0a2d3030c8b443ed87e60fb420d54459016218aa21c0c322cd398613b8e60a883067c9a45167a2ce12dc208543f8182253aa1ec6350d5b09dc356543b866a3e6a8eec14923b950e61e38451231950de299888684b3054c12c87e50fa145be3c6878f0cda0c7ca1681530a02142c2ae916f081d50be39283430f2550b63e88ef71056213c95c4c53878e115462953df8c0a3c228eec0c123b94dde2318c52a51304143604869871221a28e1c14917bd40662a39018a1e750d4452505d862e3b8a827cec702ad3efe7f38fb09f0b19bc5084ee38e923e82760c749283e41743c64d958cbe02c418a9360969b003400f81248f070c549bb466ba2fa079a2ffc749209d1416282925705fa28543358505285a17fc8e18a128bff43cc17e8a1709da04cc47088df0be628347df93f88be7151c234806f1fc20dbc37383bb0be63b042ff466ba1e6141417e8133285a19ac8568a1c8cd7404450a846f11c2237c94491871b2e28443028b4c8a0b) (ReplayFast.packedGroup 6 0x3c9aaadc2f91395556681a874b1d96461aaabc9b105ea272aa76c6030d814eee3a393ba9ec722a4415918095b31f148004ac995b2277c5648f63139a0564a76955713960b9c4ee555782b253b41a786c303353d8e56c89cd05d2273a564c9df15b23d8c7d68ac92aab0c441ad55539dda265a7b1c9cf1ec60d1c1908d8c9ec73d8c838c4c327a12b664ef8ad913c24284838954f85fa273a761c7491d8554de869815aa0e327844ee8749234a1c9485085411ee62f5427b9053062e3f4c3bc86eb270a41c48b1529f89ee414a891c383086219bc94f9122a9db056ca769536aa231ba4a885549a3ba265aa9dc6712a912b66a9d82fd13be54ec3bf954f2aa627745ea846108ee2b643468e64aaa7098c13589b113ba552c4ed554faa7e0bf47b989dcaa77277c4e7953b29da066c7b9954f132d54ee4ef953b0336265caa8d46b2a9f04cc85689dcaa773eb4564cac92a75553619b8d50aa9713dca36c71d28d9552619587471e4d551e0048196aa8b4fb44274f9f971e3e7aaa1c04921a1375e2258dd6aa8313dca36553d887254f2a9fc34f02b554f6196912aa9cb430444a4847908e3baa895c66f2256030c2094bbd977a2742793cf5f0f092ef662a8f2717793fa60208fe9024d3c9e3498f270a82199c4ef909313a52ef68af89da911f45041e2866f177a539445480dd111d54ee0948d1aaa73117c2b84bff97fe442465e433f81860cfa7d5d2a10bb23eaa283d2a1107e141c8e3553782b60d3c0cd51b989ee407423886011f5214f439b84d1237140062759000aa6b20f441993daa82f04cc060941702ad54ce36a9394a77b18749de9162aa634aa491c552fa90e0024a56514d89d601848a6552ba2964f1aa7ac16f02da07828dcc3b729ea16ec8dc438d90120e3241ac4dd06ce109c1c18834aa4b00345a69372aa3b076c4ba520f8a8e483aa8dc71b0bd21cf28eac71b0e2e1b048ea86be8d87151424392f90dda128c39b8f5506be16c40248b4d099a1c6c38b94870b324194361548385220b7289fc03b227d505e77c894ea13f151427986ed213d4ede01594828c5f19ec31753b5802e008409e9008a5730d0c170526189e61cf22fdc71909f217ec39e51e9895a157288bc719298a47a43c750899be233b41238e08a0930d9c83f4f6f8aae2acc0d1852322ed2b2656489ca9d9f4be43768545183e3b3a791c01d004205347b74d7b8a6e445a6bbd2c1150a1dd26bac15924c135ce061942d276d35be273805f04ca10dc06280f10f761ef44138855257135a69da86c098e73eb482490ce982b15143a4908895a711c48674acf8a2e45da564c12113ad1e663cc842f15a51e66567842915911b0e78d87728d2f16b435786628b7f0fc4868436b8b62456201ac1ed006a3054a958d5b0c6207eca0b8c73008635c41b5818f056a54921b5c1fb2a56356c318941718e6010c6b68d712a3635ec2d08035182a06b434b8885056a16cc2df8d771ae60e5434f836b1022219c39685e486d700ac1ca836b2906123c1e9812b00323d3a34bc0352a4a305201ad52b1ab618c40fd803d166235dc2cd94171ada31cc6b8803503ae35a411d8cd701ea463a01ac1fb007a546c6bd941718e62cc46bb8f09031e35cc14a82a9056a35bc68686c3006a124c39687990d2e3c8c1c883d31aea040ca8e552d80a601c2a95c2051af954a62498d92aa4f00fc8d7552582823432a91c96f013a28daa8fd51f18f636140ff8d7caa4351142f2551f83f602e2a8ec1fb282e02e4639551b856e48e2a0bd417041a081c6b654179af207fc6c14c7398ea31e41008c72971f0cb45c7512b8faa22b43e8882b018619bc895518da82e403e763900e925313d422c8929231912ce45287cd0e8e12cc7c550b789f242daa8cc4f90e3a472a8dad1b502f9545e02b80d0aa1b543454552ab80964aaaa8ac31324c93f3619691b71f99375e94887bb23e10cfe09b8715067e375aa89c3830866104287bc67921ed45961e29164aa231d2c896550f82be1412a86c833104e4602a85c1591dc154260ac8facaa0f420c3af4fe58dea3f92a82c53f08a60fea8a2d145023e050c396813ea1f313a436a90f8a82f0304a0b5067900a419a3bdc3150ef5189e31383d0aa0705241928f9aaa034214a6d54ff89f21832a7ec1491f354ebe27c871920821cf437986e50bf64ebaa7dc4f90e7953e62d88734a9ef21442f38be0a21b0cdc88654f589f20efa9bec5bd26f9506e38c941b1dc153ce0b9816f05b1520e2ce94828d4f18cc35354f18a860dbc1fc54ef88764382a2bc32328ad4b0e7828623258553b618886fb0a8a50948678bb90eea1ddc09185b707de1d341bd901d0cc94fd6377914ea48f1b4438e8f54a1fb022405a4e77852e39da7a1c48b05212d761988b5d029249da3d1c0c50f45375e95081569263052487e48c184e62302497c92f1261305e63a80db182d36e678680a692a74fd4296494d840e36a2498c94d12621b744a94ad98ce219e456c4dada91e381c3c645c98b9248cc1d1837d09e61842305c60d0c161c747a14d259b5a491c6928e089b5b36e46eb82011b5953ae744872d1d05372614d82a31b91445e21f8367222d484e3269212a9d30e0c21980c32265539e2d2820f2611539633784390e862d9c43b90c1904e3e9486084b50f01538e38e82dc8ad714fc2b554e18682))))) (q (q (q (ReplayFast.packedGroup 6 0x7400b84771259246e007802116e63eb40939219025a164c00e858125ae02d480886ff1236087418782911736236248dc35b16e51ab61af800f06c2005c27a86ad08e2246a603c35f001e00842a284a1180e3f6a44bc89710a1303e1778f8898170d7c007802116c62ee4603c6fb0249211e3a2854d078a211a5cfc07300c231425c4cde91996080c71a4b7391c204b449e494580c231124a0c35f219e3a641b388f6927b0bf448341e3864a078a49ac0c31a0524ce7138e4d04023a12490c32325a1247e23780b12981246e03883b891431c343a384e5114124665b18bd9177124560a4919c92271d747c690728d5b0d7c1b084f508e2511a09ec35f001e0d8c00e853f200e3b4c23584ef22fe0fe432b80b2825b23bcabf8b731226403421b812d128214d44438914825b04b45b986ad201a246409e891b0e320364007801700e623bc21b858f0b12247c0d58b8909021a2c3c98e8106a6365a48fc7190b2600841a1942f05ba4a9c1488357055a453a48dc71901b2003c00b807311de007448e80d10b12005c0d3858f003a07e42c9802125720a4c0628c07180a302c16582491ade247a09ecb7301b2003c00b891900e61ab4477900d086e1c642c7801d0b121604262813d0e7a246c30686b303f203440d3891d185a303c61a491d80c2017c490491b8d5a1c6409e84c50e7a163c2c486030d15246635687190aae13e48048919027b008400b942f0279246635687191f524a9a48bc4f92395244e35687190aae2dcc096957f11de3d748bc831f0cda244c49e90a1126a24649da8135029213e4a74894492271ab45b9957f11de244c21b91790cda3adc926884e9227238447784370e921c642ab90a1276a1364488916f122d24463a485570a8e3c8a356d0bd12262e7c76c88ef16e6403421b957f121e03642738563109e21548db887d123a244468386ef126618c439b891b0bb21ab2488c91d122e2444886c65f1a0d42f6806890f0a6a3ddc4664ed9a01a23bc5b984370a6642a442793bb121d2e662738ed892670d7c007858f003a160497c8d070dde0c44499922d229e1cdc1ad81f503261ad45cc819aa01b04b447d4f1381861d1c789491391de04b45b9890f12264032789c4390821244e00780211272049447d843721523ddc4288f8d12260d7c8f68fb51e264d1a806c12d11f6243c48588ef16e604b449c835f25f24d1c46c84372152213c7d28b6d1ba6403425c910ca01b1b4485488530f8a139c1af82f52002403446888e700ba42f29a3c00f0042007400b8022a16305249a34b73825a23bc45888fb16e624e468fc887119924ee007802112763d640924c978b12005c0d5493b8e32155c1af84f30942145c49d4b73885e10d44738b7311fd2e6e5cd829b1a3d2e7eabf88e092ab12e43c44943992e36ec6d781ff190924e647d85352b0924de0e781bd1bed23160a488cc825b2334abf88ef025a24dc4708f730a821d542a981591e461d043a49589078a05242a685371f3a12bc3e6915b118924de49b8939078a154c4aa8133029213dc2a9871912864ed428b942f0ad219b4212940b1161255600e8021029a05242448955173e14bc25788b0927355f40ac950b2902496c28b894312aa24e24a5c66f174d24e649c890e928713dc2a9871912774d3c9da4939878a05242a6915b0f9a1f447ce882b129642c44a14937928215340a483c528221d147ce957d127512be09984ae825b55fc477800f003a005c096893901b2030c06788eb28fa3b4c0398936a8fb561c29f84f70aa61224010801d029a2e7c38c93b5254e50ba49cc8eb09ee14fc49c958b117124e629f8ee102b222c2096d57f1ee62f54096893908da22c249cc93902b222f2096c8ef11d604b447f8bd5084a15042a9947c926f24dc0308c10a8fb052409991c701863c8c3a08749121e10463ea88ad0fa220ac337833928fa1042ac5c46d0ad125563a3874512a956162989588aaff5614abf88eeab0f13dc8034b7388ea2dca8cfc135233e3de2ac1c7470cde1e12abfc8cd1faa1f544568325001e008400e8017121e1d1c92a8eed0f0a1c2c7c4866f11fe55fcac182fb2a962342abfc2f111b2242cac486ef2afe13dc39c5585919a0bc4ac295872afe56261af800f0042007400b802325f2242aabfcfd51dee213cabf55878e32155c27b93b51216414c46c55859faa1f347c695832afa2f8c36893ef11ed560e0a483251f3623ea789c6d11e2556060a488a2aaff3af447d557d86be003c0108b63177255ee37a8124aaf31b449f7557789c2251aabac6f5177155ce34c9466aae313cc38e9008825b11ac096556f8e923c8a9b0c30f26c12e6e68f8299173552960ee94a4aadb148c28e84d6a0d3138c8344c97992e08241018e0a992f32840fe8c96838314640e0556b8a8a3f6a8a6c133229955a608280b8a64719449915567808e0ad40c754a78eaa0c6aa3cc4f70e692e9e1c18367174d4af62de9478a4f31a84074827ca3db14d4a5391eca21f3abc1124bf581ba2fd2206c38306ce0f14a0a904d081912ee1c184bb28293e9e3a3910f1f4e4af2767cecf06be4be2877d3eb095643ba79bcf370d712fa65f488409d9f13cc7675043863e49e2036c06d03251e7e821879eaacb195c35e5563838637da900c1df240207a2ab0c1ab1ddd404e2a39012aabf19bc860555d84d6) (ReplayFast.packedGroup 6 0x3b4c51b4b7988d63b9451b8b791485529e70994a185f22862a49c12114253cbe2fe8f2f28fb500c4cc544b93e6502617789e2a3cf0524a044f2f8bfa41dc27385fd27d6213c77b8fbd135517f63a4944b0bfa39a617c8a608bfb51f43928e690e9224244858e131436512c3a794c523ce1d8c9a48a4f14ae17448de8f2f0da21cdc2fe82f5138d3cbe3a489ad02423cbc8df8832a7b74f6c7b25491898a4f6c7b0547d8e92512ca3cc2e5141149dea0985af0d7139a63a4874128960c7c7098a1b068628244d68149050249dc8364cf79cd238e411b824319ed16be2d885af1fb551be77b91dea8bb0a846e5545188b246c42299524a8971d244fa5447866a505aa0cc3451cf9504617882e913c5384e70993f985e20bf44f94fc582be362a709ce1305e21d241a783190a2e057c27b904b1f8a27c29f1c71909ee2f8c9edc5af0e792dbe14c8d4a96c31c643a787510a46145c2ab8129169a13cc5b78f550de2166439e8b6124654f0e2778f3ea7770c944d24b6f8042003c1af812516dd4e4e5a694b2a5db45f46fd4f4382662452709c74927c533de67b92ed1c2512362468f42a71f529c564534781ca02a23cec5b10f394d061d69108a64f168c968c6990c2e0f7c31e52a7801207e2952c2111c0d2e8e11d8ba2a51f07840e589b0a4eb166c31e526583ae2a92930c35306894936408887110ce15d42f1524581f64d42407c03f101d48b62cf81b50b8a178a910c103045148762d686b50c19408602680e100cd392602094a09c13121c246940e9b6312f49a04c998a860ffa644ce49193e081c7044c7d98fa082410681ff1b6131f663e8c8903fa326263ec201041631f2753cf1726fa3f6a73bc2a31ced2a7e17d8a9e819b005c00e80cc9d3313748104d49a886213a690d46f1d791e2e268878b0835331636a8ea6997b10fc65e43d987b2330474c83dd1d390f661ec8ea307b6332a1ecc3d907be33125dfcbbf1a420a8c6a44161985a05828f6d0250ad13b367668344a3d714fc2a092fca397009c07380669e671c8479951b38236049a8cec391198545c61bb919729f145be36a93da9fe304b41af84f90c0e3fc28b4c08701f21054a8b498b81d6262a828c32520a13b065be8ec0a0e709b48394cc3806e330a48ec1ad1239324629d8c90a2cb02449c548358a6e20d26abc4eb1aad18be3a8862ea2a313bca654dad8e4a36b28a4cb7d28953cc62d18f30a26b0824a494b998a662e62823c48d208d0db62d5836ca2471c64a3c46978c3a1a5a881c03d292143ee2a0921ca01b0d8c806484d909a04b25cecb9d0259024e2908092967b088459e4097812e4f0a294c5430a512dde5bb812c96fb2df409650bd887245a282ed0a120b941ce06292449cc3111473050478992452280dc53721f540460589418a01b51740964ffb89c64fe254dc2fd153538362a092649c070ad4023812486db00dc1b647818f02406ca894809a44e06ac02c88089beb15ec2c3871b0be249843834da59b0a073c6d281a9183936966c281b71ad536860a491dd1a0b0cd4a8047cb829214d43e54ce3841e080c7064cc38b5649d40be4c71808a0dfc1fa928f235d30f62d28eb0823b0ab408e8f00985f0b945024ba18416083463843758a860dd223ed1b31ccd075623e8ba1090106fe0df81d503a2073c61741bf836e06fc0de8c3c8397072c0d881b7037e37020e5ccc30386072c6fa4cc39b4207446d24ca38b4a4c2a648c42d22c9321e6518c870416330a62fcc5f1c06090c6714c5f847a08ec6824c5798ae08f411d8c5e98af32441218c569f1306043064ed98682440a74dc18122e104f62c785810279365e26f84850a9a0e0ca9a4d578866454268fc53f0a5930b62a08c0f82b615ba0a9c3c50852054a5d6c4c321890ca621b83289757017c8f548a7818a33f2414c829114e448a5cfcfdb057612823c3c35f001e0084092939309491ab633c832b0f0d04f65d686ad02792dce0ac9480923b247403288ba916b247445a491b82b2496a254c43922550ca619492a48827031c33c83410952104a477cfaf22cd23161af800f004213cc2a18fdb2af6150c5b7413d86be0d8c236853f07f504b6096890716e623bc09e88c511fe10d448d890b0a6a347a5c0c00f0042007400b8c0e923710d448d884f2191246e0078021003a005c77b8fa51236243c85088cd22da3e22496c5572add246e3a39134918b23ec09e88ff027a2dcc09688ef001e008400e80171236008c605890b0e8a3eb446288cd125a056447588b116f314ec257491b891e164c096858112361d5437f86d5027a23bc3aa858f0b0224b447586611ff5246e09e812d123623ba4a2c5410aa655ba48dc00f091e0084093891b0aa6242c2a0892d11d625145d588b1118a23347918741095d25161af938f11ce4b8c823492d801e005c769938f11ce4b8c2188ea108da2e7c458491b86be14dc4758ed3271e4b8c6ab84911d351ab60588662827b04f447d8b7306be003c1b18017123614bc29985350d5a23ac48588b116f251445c188e700e60c4c4a2491b91de246c45884372152213c77b90b11199246e1af891b11ce492c17f88d0923710bc68f46ad8a6614d44758b81121504f64668b7311de246c0ac86ad027a23ac099814911ce4c9c458491b9236003c8af88ef003a005c49680cf00e64884458492d9236)) (q (ReplayFast.packedGroup 6 0x385a6a1cd2328ba350a691c2970532348a120c9dd13e607b419b82411c2a0a5c14c8daf1a6b2f6469943718dd60cdc18883531a6a429c4f983711863395414d8e3a86e30c441a98d35214e27cc18989dd06e239cc14b82991bc2353c9bc8eb31d1e08040f98e2a86e30c441a98d35214e27cc18989dd05b20a6c15182a51a86372cac690cd110a4de47599567149a39b42d983711ce2075c7378a29040207cc1ca8c30a14f0d4c375831306220be44e589990e8e052419c931f1c7e22940f5943490e707647fb46eb99c60d4c18889f70dd621cc6988a0b24e634d67b094e29a630b944fb48738622338c4fb88731fae5634528946b24e521ce69a8311214e1bac671890f13ee0c4c4f0890d06a6541c528887314c63d8439b812122d6130c27b84f914b228b4acc82e10b9a419487a8a3b206a297c0f682611a615666ac989f6a2d73d948b5873890e7338c18889f70dd621cca83959a9a6b0c4467189f70afe4dd469a8a512a0f128c9394d35862215fc2be86eb19c6243c4fb890d2b32298ca838d34ab330c442bf937510e61bac671959913ed566e52895998db25222439c6eb19c6243c18889f70626243443982910016065c0c7857d2a0e49ca439c313062221cc3758ce313ee0d4c2bf87210322566cacc82e0ab37076439b9272ab331bac1888ce32b3627da853c3110626429cacc559b9ec249ce17c8a6285170a34145858d24e55666375831119c60c4c0f880092b32065c2be81f2ab3327dc5bc8b9a84833c140f88be503e6381c04a927b0482121c29646eb8622338c375959794c6565617c89f68dd70c4467189f70dd6564e1728a0a8dd7338c3768a510ece1dbc18889f706260d4cac686eb1a6b0bd44e4411d823a14b2375c6ed14a2243c4fb89e1121a1bac0f694412b25347669a8d3104163472ac9c9af02420cd469954419e0a2f9431481f10482006404a8f010a5a1324a7146eb8dd61b847b38ff92881564619a89aeab1f0114a61558d891e0c44094558b8e8e0ce46a8829927f55536247831102520d4c090954c9a83350496782a1054a371c77d8e66ab0b32dc1058c84aaff4b341058209199544662bd911888cb433c29e84ef090e154c7c0807308ca432c1d68b6316f2521c92954fb8e3253eaa7fc5c729fd2eb65d6905a91df477422688eea38b11348e28eb8a8e33b1c7dd526385b21744a384ac58292498a354d2910ce221dc3544a7194e20d045625471834a069c3929470956b2b0433c8ab4a4c71d1c8c650d5a4c64352abdd011138d55be2fe934eaa6b1c642fe878eaa4b11a432f83fca6d3031487b47e38b421f8a98bc333262d4046808899490af215c75e51e99dee2cca808d011136946a6a6d86350fe646a2808d1e71381326632b891f016211bc808822b1e2a18b464c504f8836107433680bf209e1e22831c3c720c546ce3dd87bd1dee21548f4814ea1df13dc5f74ec586a21ff44018e419f4a3f648774deb852e0a6c6f54dbf825246cc15f4ce386a60b22543cec526d10cbe191832f066a2a1a643cc7d190e338c6df4dc59d6a3d3a6dbcdb71c820a5c6e24db785460a6c6db508f89f21c648475517898e3b6c7fc5513a29e475439e550796be1cdaa80cbb9216a3ceaa7cc45f21c5532e028841501fa0242557c695155d449e2d1803106d10b3634a912681a30b341658e3a8123024406851ff81ae47fa758c59f039a3ac2a60c6e10d9d52462a383fea9070764988450d8b72087c442450b8a161434a8383e4a8a34ac46224fe38dfa3f8a9a4cd8506a63932963c15d06b10c0618092c6a4c71d3c3929349285e17440d380130276520a89ec74f0ea23ec4945511d99fa3fd611d8dfa9fb7499c1138d2503353cbe003913c9c270a646e84dc99b0a08dc6ce46998d323fd25bcc0092239251e279894696c30d840968b77019a1a0c21149478b5e1bc439a4701aa8a4fc22fece130e022de47978749063217f45b08a1509ce238446f87190e9e1d443a085171f72251c3688a1309e61cec7ed929916be21ac6e44b6191c2237c38c874f0ea213dc39e8b5f12770bd44db47019e5e2de438c874f0e92145c2ab92631276514418f947d09ee542c5f193e316c215a49da873d0e020eac17288db1336257c4fd8f6d0292505c502545196f224ec797926328a216242c5876328f951465bc94c512762de479792630e321d3c3a887490a2e155ca3e84f717c64f8c2b493b50e7a1c1ca2886b30d1551f61728a0292770d0c5bc8719285e1d3c9a485d124c651f479785fd1276269aa3ec34329e61d3c3a491470ec64f8cabe8706a8970d0c3b1493b82920d0ca7987190e820cd47de87cd2046179c1858be104fe24eca7194911fd924ee49d88f6a4c71d042fe8f2f09ce251c5bc93eb1f72213c3688ef724c63ef44d252638e323d52906c2f513853cbe79789ef28fa17f2797ce1313ca26640a4851716f2542c4ae84f711b2235c38c874f0ec617ec39e831f13ce3db4a0b89f096f317f470987491e5e2de44f289f313de2664a258343285e0cd493189992a12433c4ae90252419498e381926313d9512ea258b799e5e2de4a53c2f914a92de617c85fd16f21d04abb8a4c96f3529c2fe874f0e921d0428b95092786433c08f842505f226ac4b78f950292281ca17866d16f2296ca608a4308b2511c51454c18266502c6ab83c51452) (q (ReplayFast.packedGroup 6 0x13246554207891a0d4c77d850d110a2d545a98206910b12344428b559c560a94699488596a60cca286c8850afe4dd2103c1ff040e34ec2868e5296a72d4c0ff82a51ca92d4e1528e55197208049148e8e8ee3385414d82991a6a38aa246c1f303e20fde2be954686032f642868c3104020c02199cd3b18d608049148d4c860339c414d8e8e849b07fc1038c310eda394a0bbc3130622272c0a28311023a0c4c1a9817713e60c04126825f12ba056437589ef11022662180c3370dd509361a98e5682ef05dc43982d91df604aa0bbc71d0e6e1cf477d84c529c504ae38e8f6105c1047618983110602272c08e824d066604ac104817686670d4c1898311167238fa0bbc24d06a60c4c4a18b5302ee2d545e0424d823a0c4c126833306fe2ce471a820b1b690dfe0fe82011bd10cce126811d060208cc189885d0eda1dc46718311175e2ec471b83f7267a34dc1bf8e2f09260cdc578424d823a0c4cabf8b5910ba07f41048c9c823b04741888353091a38fa08ec11d049a07a4199848d178a0c4c5e38b8704050936199848d19c62534708824d1cc92e1e7928bc28407080c6e3494d8c3a1abc79e448d86661da43b88313170d0cce7318333091a371a102cb89040a083c4a6420598fe081464943338666371c70882051cc50cce1898b3886032e3418983010666399c1598d4086672e341808b8b06a62e4c1508333046634dc1598e3686673544159833297272e2c1a98db50466378a5c6cb8b06a61b4419982a325950c065c5835306264b3c1808e7504663862180c301052e378a5c5c313062207c40f980190b1a0a445bc94b51c26349a1e0cb9b02522de42a28f1907821dca5acc313184655fc5ca8b971781047608e86ea90831b447b244c7820a1af2095c353171a2e2c1898c8512862f04420411d86a6047419b8de2823b04ac1898311139604ac18889b3038604745ac812b03922f1c3b4876d0ee20d4c1898311176e2e4c5da84c718712f0e080903897270ce45c94bb78ee20c4472483f697274cf41bf847d15012d6608e87690ee20c4c5ac8b930386080e708820319512e4e0e18b87978a2f1c9614b5982560c444d9448d841e32a208ec11d066e0d4c1898311091a127c5ac8177017204047f58b870416311c0a08d4c970f30e40a08d3a96b321041078e52891b0d4c189874d16b20824246958501160f025acce53041e08140bb81f71c15047608e827f01a1131e080903a82ef5614650411d86220c4c3b3876f06a636ac19b8177023a3c142468e53040a382a246c20b1b9505de5eb820b176d04ae0bb812b05660342095c12b1b8e05dc188848d0a8a04a2246c12b02ee131c188848d0ee61d2c3a6937516b20a6c6e68d45041a07dc6404b5998de07dc645412b82ee131c18882a317e22e4c095820b04122f0c5c38e4916b12f0e18985470ee231bc664808b1e9d04ae5c98313062236dc5e19375023616345c387710a8a31bc90f812a970f2e1c3b94b9386221d2c5ee9375041636da5c3c3130ed24b0c1fb8ca6891b0c442468b9718c912365c9848d05362e1a632c769098e05dc18992c307ee308e6468dc703fe36d21fbc76906260fda5eec3110e961da49ba8e7687ef3c946e294ad07ed2f063b88a878ed24b0a542c03b02490cce1998e92898f0c4c26741778626133c0bb83710eda2a142638d3d1a4d0476246811c898f0dc40bb8311098e051417c8de128d604844df4a8598ca0a8496644c78eda2f020bbc3710e8e0d4c1898311098e350c6918f010032002c0598101099e05dc9fd899482ef05dc6dd81cf1845133e17a89b0898f0ce470b44078bd23d9a1b8d48905460a9469343338546378a120c9b9137e27044dd812121e9051606886eb062252747eb814522d6128c27b824113c65534500424185ca27b44f78135080e26620a2c311028a0b9417789f2828b0c4426389e281a31bac19b83330eda1d9c3b786eb0e8e05141a9831306222f745438e531c7609044f182ef01a2373c6f983711b760814267899886e32a14866887303ae393c72890b718720e544f34241976a09045ec837097bb27344e582811ce92a1e199876d0ece1dbc1a9831306222f6c71f8bdd1d222a1c106820b0afa32ec8ed8de2908308241068dde899f0524a02916c86670c4437584cf0666353c7768998880f136c298848506661c543a3854f029245b45b587cd0f9e1094420883f07860e04203904f13d5353e1a98d4e899f0c443758145099e0d4c4f18d4f9d260a6c73a44cf8672266a263c2f9140d0dc669d82991c7509066a182411b762e346ef820d1b5e5614782808b295a14b2120c2971c76082c738414586a6131c1b8876d0ece1dbc375831306221d1c12084cf1cda353c0a28e6f1c762edc7298297040a083c4f98e0b1942538c782808b02724b520a2ca85098e36ec5c68ddf041a08046d795851e0a022c2968145061a1fdc3e994ad1a8627cca7193dd1c5139be0e1820b13660a5c7384e6d867238a64cc8e1785ea26526f0c9f305ea27126a7c2f905fe26ca267c37106220c4c37589cb2a9a275c37682f913b909062678241066e353caad4dcb83fa38a26d7c20124fd13262de91da898f132426382dc9a9f38fc5ee8bdb1e0a02f40f844cf85b2067ca79834f0dda538c38e84c5099e1cf40cd81291e4607643018f67066e350c4f881ed2882) (ReplayFast.packedGroup 6 0x544406b806d082e06f40ac90a10a221af423782408a230d3c08780d102da0094909951101ae01b420b81bd025a056485086251f42090220bc4630d821af42e3867d0b3200741b0836303f21dc407b822b0402066a0dec10f01ae00940368d0701a20d5c18f9511242605b4850812d08263e8423791870273189435e406d81ae043c068802506ae0c7ca88921302da056485086550ca619040de859904a201b436882b102720c041208413882652ac5218a37242226aa209d4ab1f4e291c51d9211135d09065248a3f134e29640a4915b0e8e1f3451981878a9a4e8209cc7270bb22cc435a85ed0b9a2cdc16f810b025e02fc590813914aa52ac2af884f1dee05544d5413982722964a55855f109e3bdc0aa82ff14e504e6386872f240a2222036c02502da544408780d1242619040ac835701ae06f42cc82510e4e195409c806d15da172c27d841282731c9c3cf82c1030e067c093813905bd01b60b6810f01a2009490995110caa194c0ac835701ae06f418086410b3209443939173069e066c18f90a1059e090435f85cf082613ec6d9806d07750906082810703ce0902209c2d12ada1ddc28885132689090642e82411642064c01e81bf1692042c21286b108263aac55a94ab0aba213c7d291111391104e55c8abf14de104c561430188c63fca128c6ef241106f632986552a220d840108363001e04b45c18127032615543b881bd1b6603ec0f382d705aa0b3c80482c10dde13ea06bc10f01a200941ab831f2a22484c0b6815921421514a3586fb0eea2dd4955819301ae067c83088fb120e2334440890e8483392c65881ff1c49035e82a85450df6470415780d124262dd495581930eea4054293951102da035c0de937b26ca42ea0dec16d16621ad435785ed20c2005c00e836125cd035e0808b8303ce00b62f69064804b05b408780d12142035c32a825103821dd42de8025251203dc08280ab015e1af40ca85c703b2180c823802d0a8a545476d852720ca1a441b08770805b16f40ca81d902da514c93d8ef11e063ccc16f4025821e035c32a80a301a21dd40ac80d9045600b4435937d2662247c00380090016009408e80ff08ea3c040de868f0d7106f60688655084a08ac0fd834f0d261acc0fc85850e9a319c0d3951528d614bc1808241082e15dc03f8bf9037a323a2bbcce1037a302220bc1cf036e2fdc03f8c04848309042bb43018602105c0e781b718550c062bb8301083115de54e888714cd0c0613e87e90f62027c62b40a3820e5294360402d858e043c06880d70caa08ac3169019035a1dd42de81c104a207ec0b690a1069e1a4c06c811d01fe11d42318f17025a0c0435c81d90bda180c82390650a5a1514094927b1de207e403e841704fa1f9c3f487b11096315c31d802d0146317c67b83df02260a6462085771bf118ee31d823d0476334a31dcd2d1a564c9c69744199a720a6471c44178252105c6948cd104a634fa20bc141186d0c0631486b327221a4208ec10b21561af206bc16d021e056406890a1069e43346bb924b091a0c04329864d24524cdc9bc80090016003c01e814d0c76042c06b8b4b154610640cd84870a8a047419984170986131477d86bf10e60b7a20cc16d069e03446bb848d0602193499b800f15462d2c01e93792452194c1ab87690a2614542a2876b25ee453c83084fb0e421b3c9a282cf08324d24442c88516a307fc6594aa38a4e4bdc8324769891a1da455181ff18d205045fd4aa3975e105c35f8873110b388c11e8dec8ed330dc0a08d388c7719043268653021e03441ab834f08c61ad41e881e705ae0b3c0cf906120ca122c367876b0dce14b40cd84c997662ea40ff8b50860335dc0b68775099248e477d85bd001e08040cd8545023a1de426184c5274a4192100cc8904020c040ff8cae86033884100c20d04023252087d0a12aaa0c041ad83130c762214375810f00d62cc40cb86c10d7215ec2be84630d21043e375810f0212118c8ed857b0afa16cc55146eba4521da499b463b86b60c4c180835901b21bac31d8d8519b6381c1218d9c9583002c05d4a6d94da07b4844823b1bd929b65608a6d02921d1c09981ed061a42140ab47eb933227dc44089f286030c04375c20506b50fde1528d6481af2d240cb93370b661bac35c86c101fa079c0ce819f01ae0fdc34846eba5823fdc0c886b9255a15ec2be869086032e143758be506b60c448668d7d1b0a37246c982311ad64c44a4183012496366460e839513a11bae1ac80d9170a2f9431dc34f0d261d545a98d671afa36140d6827d06b61fac3f487db109605f41188dc91b2635ac2e8835f02de0b5c16786eb0c76366a5a9c9b11ace070c6c248859e42063c3b4c03d02111bae3b687690dd51dc6231841c8dd71b3c830450d8942022c10344a1806a129c2508d82894f00d46bc44a183fa358a102c0d106260c44102885d091a082659c8207840e2e846b1820918f1081e6ae942718e908160f680d11af905de63e8204828b1d1c0f6833721e640b208ec545219a54c4ab540d186260c4408e81450a1a03420a2c6eb0626081c0bb8311023a43341a98145094255344eb44a18a8a0ccc2508efb26ad081e10386ea866715142534301807a075c0c74207840e05da126ce0f193608347194207866e04741a98313062212341038771049a0c0419988850532)))) (q (q (ReplayFast.packedGroup 6 0x41947d080bb011a094c3ba82c10d5e4184365839fa18a0d32129c16d278e1904317834c805b00b411cc06d046704e47264191821e00b42a5806d10e6476c10086af110a393209ccb511c4d00b6087835b02da152c1a7819b0a8a104c46a81390466064401685ed20c21de2119c16d0a96405486c812320ca17b40c941a9835237f41198dee835308c411c8e2c821f01b41299243004a0d3c1ad819b11aa151420981b71362043c07d81a9073e384467a82471bed0e7e67e828b846a389a0dbc1b7039206a40d8c1b12ac506de6e381cf036e309c0d48da684a701b41a7835b1706040495d819b0a8a104c08789b1049307246e381cf184d07260e481c3187d043e2a585ed03be05bc83090c281af0d841b1841b025902260448095820a0d6a044c35b0d6a01b4100877508c604b42a5834f0336151437d8779139600b404484cf20c900b60b6802d032101b6129806d01ae01b4145825301a21dd40ac8249021e05c4012839f012a3ecc52a83c185de280a1cfc253051601b420195691ea21af204ac28b01a201b41a780950336094c0ac810f08060e7c598811d08c60902124c36106c604b423183c0812b151403680950491094635f810703cd0256068831100da3c142a2840304a21db43b3810d08ea0252128c54500da0942201c46f0ca63c1435e8f5120310f0620d838ba22a3c1420e410f821e094e036864103e5043e145810f09ce01b40b880250eea1b441c5842508de11d4231810504a604b41cf8e070d7217641e084030e9a1de429785450aba21442f3841705de14946e986210a560d9c28f8a208a5727a46838a368a4b29341758603137d147e6e988351452341c4f3441793fa27ec4ff88351401100e3ba85bd02e216642f6921f03250f062c686e9243e48e21c5c06d02e20d3c35e86c1098e18a488a854b1ea2042c598839f03362354180c4130b310a2e087835a84a727344e889d31732275c76791d8812b02540f842519ffe07ca087c0d1062201b45f2810f254a1bac35e86b908de2cc45f38108821f01b40ca802506220a2c1e0876d05f20b9417a8a07136a180c0874195862208144e5410f8d72100c0f0410d8d7a4454969810c812b002404a8b791b62439a06bce070d71028e29b8e9880db0094189835b06ae19543ba8171069a2ddc7d98c1500da084c2de80d703f2407c0088009218a436c33f93c70146065408e86b303cd035e18986550eea16f433d927b0d7a1ae4862818108ea421a036c3130caa492493381050cf61af2012c10f01a20094036854501ae092432a932b2a29092642e948f0ef1035e012810f01a248dc20b86530492035c92188d28493105c320864d021e03440129237071601b4209859904924aec28f4249882e19043268653021e03440129237060205641ab838b00da104c12486bf020a041c92181e913624a3c17a82cf13961bec15f42498b321ad42e68251248603dc1248e231bda094c67242498a4a37641248da28a4b07f48444417821e0344012923706020e2c03684130a8a42843ba87790df61bdc3a684170b32107c92189cb0a3e1ae4267c5ed099d147e2e385d1251d131e35e85c70d81107e08292890b8e1af220bc58b01121a44263839e8603118c08780d100da151401283010eea1de437d86f707162a8c692808887172e0c92188d48603043c068806d08260094329864d0aee0e2c94788d502de0c02209c5450e961b9c3bb438b8c9a118c08780d100da00942bb88d511a619043268aa30b3240542f6955684a304b457682511c623a941248dfe84a31e6456b8ad108762b2a0e0cded03fa37c2055c3610ee204b2044c17327262492036c025021e03441a7806d03361954924822701560414903406d804a043c06881fb00da0e7c59c8d2480db043c0e082510252034438e81fb00da009485086310ca62174921809b01ee0414044874b0dc21b3c3bb903f177e09fc28a841f0716104c5c88af088272e445738b7b15d50e2e5408a7d16f629fa044c65303f6217492180d717062d0404486410c9a15dc83085e92a361cdc25e87650ed6254a128c10f01a2544468382510b0a105c0969060838301b408780d121420704909951106ae161418f8417025a104c09ccfa108de461c32981388383043c036802501a2428409481c107161494295851f133114ae3688bbe8a4b27dc53186d914a10e2ea5590a106ae0c7cacb838b1f4e26aa1c5c38b23861faa28fc3410fd50e2ea708a4c83833e848c386530e96152c6c0408983f61464292851f0a560704961924301122b040a6406d821e01b4231802501a20d3c1c586bd0cfa3f6a1c5c10f01a20d5c18f806d082e04a4231802502b242841a786550c9a21740cd92430aee040407b858709161d2c1c580070b961abc20f85150eee1b8428845cb83d2069c0d98a6c87171954329924301ae2e0c23185550176006475a931b07161dac4a68bbf207e37540f48a9d0bbe2bca20bc025021e03441a792132a22161420b86550aee066a2c2c00d003e049c97245778ca6190442e924301ee2e0c06b889910d21662288ca55037b0be44f7406d821e0564850806d0ca6090206bc01b167d01b60878159214203441208fa108de461c3a689230d790096087815901a242841a7816d004a484ca8880d700da105c0de8511230e0902288c34f021e03440b680252426) (ReplayFast.packedGroup 6 0x40ba309c9a50b9e518c5254521934a05249dd874527c90f2e3928557283e431c1e585208b9f173c509861311e626949dd814905fa3e6c31246138b9e284c30982fd1499184e47888f50b9e284c52886df149e184c1cf862f85e227b2309c613140118965269149149d184e2e785f985d2284a2efc1491d75173e2e78a4f0ba7500c4d245cf804a194c4b489a5029215640ae84e70266173c50090a114a21d1c856915b067229343e687cf2416341c81187c5144651fc4f645cf86b60c4417289ec8b97419c44f45218e4a41748a585108797195c23780b1123e524429586c10a420f2c8ff83a30c25171605884250a8e197c91a949115d2149c377877a8b7b0f24348457784be36122a5cafb164e3e54577452b88de195c48f92f50d81129e0f684a68a4b1d1c3a28b2a8a3f376ca9a439f8e3a151c5be90532a221bbc262914b073d146e2a383130cbe4cb2288d41f0df21d245be8ec11d9a1c8a27dc11d04511356377941e899f47947d79454899317f48bb448b8c86193a1c6c46f0719107e61084179e924aea203c4230259100e8ea8736873f3b2c39b438d8ca6406436090350792101a199c4d5098a180c39d42d787e208ba16ad0571d710abe7db87cc854f180ca89429380c2375a144c67104d65332129c7e328cd09468df889483933a849ae8ea28177072405d4239845e0894a09935e83fb0c3c93441cd85aa0b5c1c641c99e2e2e7a0d0c3830e8606820e0d2a922a506ee29e84ef233616bca8041b5870606861a080c721ed063e8aa850322ad043e33787430a7618cc1e290c1103e22543ac41098672560a05dd2a91d4e4cc48e0409989de4a74a099500812b19cc3524093a36a0db2044c043294501a6178806880db52ac2af406995362a7c571402d9bd637441518e7a804b00b4189806d246e05b432a822b015e1dd40128069020a107c07b86bd011a53740449331278e19ec1a64089805a0c4c036923702da19541158069083e1dd42de80f7011a4194a8a85450a5e53740828159016200940c094ed293a04a438286c500d60d348c58e81011249f4541408996423ef477b884f0abe1442035cb6f1cd501a65c2802d804a00b418880d100d206540358d671b1252747eb8d9f054e346a035c0d1259101a6016831100d2063cab3803d00d501a60168069007a011c035c0d11a36050460e4069805a0c44866924b00d200940688197266e16cc35c86c100d6440c07e80d1110603446c2406b821245f42fc4069805a0c4401280431e42476c91485b30d721b048c381030176004486d85f8805b0094016918700d201ac02180932426064c1ad810502020222049d33724721dd2044c0430d7e02ec0f3801121b501ae034809501260224016806900d600940368da90d7e357407b8cdf048e2acc6d14093813201b40348089012608ec66e80f71ab5024e016802500d201ac0448da3012a024a04cc02d00d2009403580890462368c04981051abd024e55986be811301b4012802d00d201ac0448d250c9a37548c3809303fa02641c791591c360e441ca8e1d020630ca04cc025005a01a40358089012607f40368dd50d26026423a86bf021e06820d4cc710775043e0e3859f01b208ec67280f5186600a40554099805a01b4012806900d602246ea8093038e07f42cf8d250c9a461c34980d922b2386c01b80990d7e2acc0e080ab186603d411d8ce4813304146b8409380d202540368025005a01a40358089013230dc0148dd50126167c692864d230e1a4c06c86bf021e02ac0d0cab30381064600380110175043e1c78397072a456472c40ab809e1714937409982020d6a049c1b5039a07045348c36811326c404980991cbe06d40e68df7011230fa04cc1c7038a06bc62880891c01024e6f28dc703a606ec6138da70113040c02a90db0d7d01ae012802d00d60d6a034c02d00da0094034924306b64a3c0358ab313621afc23a908d0392379461381d31b8d01ae0f081e900aa436c1254069805a01b4012834f02da01a42de806b032e003c04482010d720d6c0cd85451d9e422c3bc9295069a174453c81a91cad02261ad802d230e01a42de806b032e002401e864101261dac3b2800b00da053404440938a360f4423186bf0126042a044c5bd032e003c0b6834f1b6254c40cd80890916132429640898e0a546c2cc406b80d216f4012808902da00b4036834f06ae1bec374835b0336080432087650ed601ac1289227069a3c8c7d8406b992e16642e985d1073d01a6044802d230e00943ba8069009646bc23a806f250219ac08540698eea02240b6802d004a01a49bc82af008e0d5c1ad806b04a2026480a8749069902663ba864d024e00847df834c80d71dd4034808906ae05b40128c9700d6068496c841320c101a6044924b0eea05b4016802506660d6c1ab873702b213ec0348c9700d6001c0d0933720c20b0424586cb101101ae01290db0356174c1cf406986b61dd4044816d005a079c12880fb00d64cdc1608069011b0d8c055406986b603ec1ab87750c9a01b4012808d00d202643bb874b0525026628a8519013102361448fb10699022601691871aee484c0c9804704720d3c1ad90d9033500b6044810f02da152c0128357032200b45ec82af0eea1e7c35785ed01ae41847f3834c805b06441ab810f02da152c0368025005a2cdc0218b830bda)) (q (ReplayFast.packedGroup 6 0x135c2ea94d29013176476f4499a44612623f5c67106561d0caae46f98ce20cacaae465d8c0a4f9a325c65d0c95196637c8659093d1fa6063838308624682044c227011208aa3f3c6b50d5e2b3c88047b185861ec23f1c36316c11ec639b85e90bea3db47f6912c8f4707b468e479f9f1e4faa161c173001a007c0b681270585095e12b82cb060d1e662c6868a8f03197c24f477b88da42ca25bc3c5018e468425b913a8ee33f045f1476b83c61da60c387cc8ec71bbc5f147598a4e45da3a6c061086603c23a5d53718a91cbe730882527611c9e3368bac8e472254a3346f7889620a440c86e88dd73baca6a889e8dd313b4030902a8dcf0c94099826b1f9d1aa604e8cb68c9b180c0c093128a4b06049b092af044d0a967bd931e829f1c3422286330e8614ec447406d934a053c292802512d20a94518806d20be288c21f806111e623dc8ee80c10fa220ac3de91a701da28f404d809d21f6117c4eb80d11c1a195492488751545149652586a912d201b40a78541134a04cc1528a310292193452890a105920c7c2929397219628f2326c9a502921aa44b4806d029e150409988f311ee1d1c19c915b0f9a1f3c78990230f8a28f48658a2309d601848f789ed256e1932354c06d029e15044d2813302b2496c6ba8a23122a28f20e4c26d0d51053e4d28149149e1d141528a310a7601b40e48969095e28f40a78a4b1dca117c528888d149a1b9c3008fa31bce4852373c06d09ee25a447988f7054a28c45118061087e0a9c373414f934a25a40a48745054a28c429d84af147a04cc03684450dd2288c27a90cb08b20e1428a841d017e053c3e887bd244a47c402e90ea8dd326940a49446839326940a48a4f026601b41528a3102b20724852847716e6457c2b885150a2e293451184c109861ba45288ee50f1e1e3451e93f3063e19b492046e982921d1429d855106721c34878904f114a28f49f983c517d107260368159134a496c52782a51462292c319806d02b204cc511843d122a28f423090e3149a176c0e446e780f2313a36cc6510bee1b02367c4590ae11896ab7830f2649187e38c85d3a5e6187a036c5d3149e292427382a5146214cc4d2806d1eee213c5288ef70d9d174e52484e7054a28c429985d3134a01b47bb91e710a229445008f8d0c4a493c4eb45d3854a28c452485330ba61b645278a4d004a25a42218eb7109e3bdc36788a114a11b7e0ae8d8a8db329242e98b21054a28c45278a4b256a213c77b8fa50d9e3e6452846cfa14226948b68a008ba7174c52446a584a23baa335c745235118ee061838308664682309c455241e307c55145bd898e1af42a583c70b790a96309863b24320a94525463b8c260a940ac89690c7619acac3864c8cd714fc549813324aa42b43858b2509ee3b4c87791010e7a2c5c58e84250bb2453231dca51054a184c769863b02b225a451189a5149611ac7728a3d01a610cc49a463b9da614fc8ae856d0ade495c90c84d9084a114c4b48a93162e2c9458e8133229a42c439592a08a971b041fc958f07fd148689e8722854b0d3c15286130cd614842a5915d06a6066c187812914a22694ac589ec8a9719ac15289d7149a0c3c17c89ec8a43184c29f82a50d263b4c29090ef22ba542c09683530b1514863098ed30a7e19ac15285210ade495c212845312d2152c18785fd269e14922a5cacd15ba29d456a85db229914863098ed30cd60a941a780d106a6066c0ac830f12d217f49a7878f0a42130c2a590b317de109451185db0c7519ae309853f0d4a542c4b482770cd626922c5c4f70ec61c649f180150b1605bc006816d0e7a183403981de8d4b184c29f8ed3149a288c2ed86a50ade495c21284530c7625a2352ced3144605644b4827708963974229863a8d230c3cab742a5854a362a33ec66f0f010a9615289d70c2605644d2896904ee19ac5268ed31446176c225863b08a63a02335c53f1da643bc8808a23147a109403090b101864ff2320c5db070609b43d145f9868647d2152c35b0c263b4c152815912d214964d28a01144605241989416854b4c9432082a50a4a2bf41778b288a4b190415285211dda04cc8568afa8a432a241778a94854b0f4c29082a522ba2922152c3d30a420a942fc8968854b19041e98521054a2bf459181350a7e13dc76990ef22022c6458f8425152e13ac8588fab22990a96152910d0a4a19041e98521149214fc76990ef2202109433583391dda44ac57c466b95122a3c54884eb0cde0e0c5e591568c9f112c81b464194a21904326c9a526522932320c3d30a421904524853f08da4402320c71d12d2184c29f84f71da643bc880873d084a176431dc9a51446453451e461387a6148452442a587a61484152835b0bf3056452442a586b627b409489a502ba14fc4b482a50cbe1de43a08a510b9f05248c642a59a9601ac15282a11d124af46ee45c59e023a22290ca310a4228042fc8521140204d44d283310292054477b884f09ce184c2e78a4b23ce3fec2b18a4f144610d428d8a3d13ae3b5ca1c826103da02fc33682588a43173c525863b1426139c32089a5277614847ea82fd05e204cc5278ef7149a224442794290ac617144eb46418c76284c2e78a4b12d23ae44278ef71faa269231dc9a50292184c850943b149d18961a1851e8c27184c52844ada36e213ca2a84ad0956) (q (ReplayFast.packedGroup 6 0x352a3e0ca0d142e2a2450c468d868e50cc73e4673829250aa327c69d1d0203fc1278cfc876713841d944ab87fe2dbc5c185410c9e13dc5ea950b0ce612ac94f946b0e3a451c03686d10e7a2be42ec8121028227a44ae8c451af60ed44f344ab8a822e2c865868d02661504a8581490e8e3bb48db925522b60ce446d88dd12be27ec3e084ab0f9a4adc030902323de278a346c90f0d192e2e2a0950b025a1a34776915b140a257c78989fe8d1b243450592b71a6119ce46488cd256e2664172899b28d601b40908af88c9f0ffc5c18b6f0a82193c339813317162e346ba868d1d0e2e4c5caca5b0cde290a5c9c7470672052498f88a51156408c3e9830d049e055a5c6c133215a393452d826d12dd2e2e0998a3b14be28b40a48335272e505c5238d7512e519ce099854121a6432c34680d31d0e33f433990ad018225ba339ca5f0ce6291a5c4ca3b06ce28b25c3ceed140d2e161a68e7d066e0cc4505464f935626bc4d483370ce23a1c3468d752196255c327899e97072dbc5bdc9a714a629648e78f9896df0ffc5e68bd10e922dbc2a0932d16ea389c8508e4d158f08c411a8237158d2dd6311862d017b02f40fc4b6f87fe0b2418f90a111f628cc4d38a5311f2280c0a48133272e28fc17282ef13de29549d78f59144a4dfc44c806c8b2316442964b65869239f44bec32512f92d864b080c314212d66197941896ab41cc4d14723935e0c9c3914b4b8dba3a225a4ca43167f05244234a9994321b5450946a5a77e3baa2e9ca0f1fbe25921ffcd8b0d4a2cfc1ff89a702b226a446489a1135a23344ab8633088a3a14740935b0ba6159c2b289ab153246f4581c2ef13352a662da94131d121b544d246a5967e0ffc6c58a9914ae28cc3528a529533056454c89711606297254cca9902b214ec5a4896d1696296c2fc8b5385de28125a5c4f723ba1f347c68fc320812d263528a99946a056454c4b3f967e2d244d489a10dd626b259fcd8b16920ffc0af8b4b0dce297417e8fd514b61f3459f8be296a33bac8fe8fd496971b9c51a4b49933a283c50d86a5142d174e38c84f70ba50ffe1ff8b490e460c9419389ae969326745078a1b142e2c7450e4b418a76519a59fcf8d0da24f2a391c3491cf90ffe1ff8723163705646c5472387fe2c6c7268b3f146a26a452e872314bd2cfe59f8b0312e12cfe136895723a225ca597ccfd28a232ca58dce4d163628d44d48a5d14be14ec77691b7111a281444a946514b52c6e58d826d12e12cb659589db146a18e452e4b2b96562b2431b8a38965718d48dd4b1b8c662a66581896487ff0ffc3188a9914ae28cc4d38b1d14b12a665978b1b15322cb4391c53b236e1c8a1ffc3ff1d092ca63168f2887ff295c9eb8a32856b08dc74341f7856e0ad48e040459e0a0fe41ff804506fa15f40fb47538c561d4a0c3c2b7269a12840fb820682131d1c0c388a5021110ae21590c0963b2c74775420f83f6371c654820f04052c9e0fd820506392c967aa806c964742048b74b218c72332a58fc0d11ee52c768db8894963305645c24a91890e2a42584c6671d392bbe5778b08962f3c4c33791c7217a12e441588a9226d2c0e1368e4c95fb08d467e4ae786de2b9a39ac71d0dda1cd257dc3c729e12be636194de95e737ec11d8231047a33f471390ab1d0d2b861368ae0831f10c42758715031d2bc619b8952821f10ac087418f8cde0e0c0c74aef8c822c0a107cf19041e398a563ce8725da33f2544cec3158d14ae9e390610ee5126626f86d5093113ee32b852b016213ea320c4390c81078e0f180c715121f42576cbef02592bae1358e5e95d344fc8a847cb864a1f2a53ac20d24f102b60568a7480d30d3c0344aaf8b362aba573c0b12a492b8e07b918e95bb1c749ed4ad78e4a4ae22ffc0250bfd0656189819495ab00a47584ad187be449a567c2b1267d2b3607d91649597561c8dc4ac380563cc2560c59f2269284e0368a128b7f01142df4abf8cfe19ec341812d0b312ae68bc867b0cfe525c0968f66956b13a48a245c98af61722551c38f234510463a38410953f112ca1f44b3867212ca54ec42721f10b362e182cc952f10cc8a64a959806305c0708bf4952714f4277822f044e022c9464a919d6a4a32547cf5305723f82544c82b14452a0e2d7938c950308bc112864503f11bf615582ad1e750dce37e83728d5b03143564a7f8b5e182253ec12306e929e676381088d5b19e4195826911121ab479387fd096a14249cc4a7588de3c42511c3c5144521ce439884e880f0d841b184068de31c6437886f50dc61c642fe93ac94e754bc61247359e762ee402484f70e69067609d819d05bd1cd67d690cf0e6a056c23690d094df01bc8574a6da272460234cc7430d325262534c2991b11251e97c835f09461bb42a284f30e3245e43a4948b128e1cd430e8f711fae53045a6859894cf04b423180d68de313cc3789472947b04b42aa957090e721cca214a23884e442a190c347064239f243ac32b10e9254e33c8f6326051cee38e873a926b121ca098f1c924b091c6fd4923883a04b247bc171257523d638e8f56881b1374213840c91e3056c6c548a18e8655da44cc3671cfd223e2a6918891130cac7e846ad9ebe1ab2442c60116c9220e30084f916c921d61348ec490e7090c5c748698baa0b7a425c3810739209622990e48bab) (ReplayFast.packedGroup 6 0x3112611c2311bf511fe7268039020611fc99a80b71c4e021e0438afc88ff1564081821b1c4e08dc74386b108fe2bf260fc6b122c5305e0e28ab7009a2e7a60acddd0b3e31140268e4d038a00a473f94b120422adc3d692bb0ff61a6c604cf511d0d17e62d686b50cca458c31185f91d0d30160e286af0c0a3a1c4d88bf184361de25c6c59f038a00a43ee87df0f561fec810869b19fa2fc474348639bba167c6228e4d038a00a424186b11d0e2ebc73f94b10d36218c43387d90f5605f481081fb25762ab6a3b8cfc9553377472685ad0d6a2aa40fd8b8c955316fc73f85ab0ab21ad4241838f038a00a498587dd0f56408467e8bf11d0e08dc7a48e26931700e40818aa886d739347428e8117522b0c8108e7f19fa0dac6c58e830d8203dc4c546958d2a2ab2601c2371d0e2fee11a823119fa37ec0eb93108887027c22180a6976f009c3da87ab176e027a5fcc02716b24ecc81040038f56027c001806697d3389c5f48cfd01fa0ad65f882b497d308ec11b8dfb10b23a1a5d8ce4d19663a040748be903f608cc59892e91d061afc5d8911500fe33f25f4cbe90b3a3a0c5fbd4bd15a32f5c7134927871e2dd42d18ad1041a2f0c4088be917ba03744388e81010233f44938e2697eb2b040e387dd0fbe1ed43fd8f2b0d3633f474380fd17e31ac423f4be9806203a41ed91cd01512f760188db906d1249e1da94cb1d062abc74347a983a621943d4869b00ce4084743804f19fa3fbc6fd45eb871e31140728bc31d0a16e40b6803106ca3a041dd83db01521ecc78583690b4e3a245eb8e270c464ba410a86690bd6181449393c725c12f5e1188dfb046a17340ec8bc79e3e33f25e1c031041a0f7c5688f0d015108666598e4d01ca00c46ee8c21038a05f455b87dd000608625dfc0fd00e92e160188b9b177e1ecc7858b851d0616741c88368970b1abca5e8b84838737740e1817c978302040748bb11d061ebc15a487f996600c472683210ab23774610887f0fba1ed47958cfd177e4bec7404bbf81d22e6c054487f82fa2b040d681af1d0637ec2d6900a8d033a142d18e4d041a00c4190855908f621fc67e8f2b0f6e1e849688e870d0249947fa487f807a014495681dd00e9041e0838d8a90b3075c43f47af8b8e077483e47979966009c72680e51bba30840e285ab24a202a208ac35d1d02009c07283210ab208342d183df01521ecc3d787b71e161ee43d093b710b24b4474190e11d0e213c3598ef708f2101420a8cfd009a01fc11a80c91c4e08ec11f8dfb1cfa3cb4735816b0f2e04548364bb78006472a2e2cd4b0b8a37725dac1d3046e389c31183950b3a1a6c43188670fb21eac560949b1bba33f410a8f388b8b4c3c0bf82950b8a52ca5d8c39117612ece0548f0f296d2ec61ed859d26192ebe2db915897530e5c1c98e8306d639fa5d0c235173f33f407b8d8a97370f741ed8e852a4e39fa5ccc1011b152e5e2048a4097270f743508a34971b199431192ba971704146c54b85856a389a5c1c26d14a5026e04d8e85045e0f7c5974b7587ba0f7c74083ad875a39fa5b7c95900c226e2073c3dd01cd2d9674394cb19f92d6603f80db013d039e0738964965f3c5c73f4925924a33f258dc5e7014528fe20a8bba92a70bf44b748f1816a022c14548a7847a37ea0c7c747031d1c8e7c28a1c8d9f09b4135896087af111421e896287ab13d4367432197962f3c19083d50e46229c5ac88f107ae2d9423b91010a5e145caa58bd51dca2ddc8d2867f0cf6254c17882fb17c6233c7e089b292a7283c50d8a1102923ef43a294a887af0f5c5b244aba86228621ebcc731dca12ac23b8e8107ae0bf451b8a4305e2109c4f982fb145236cc4e243d7941e28645098a11029204cc213833502a228343e6905f07ae286a255cee50955229e1ea8fc48ef308dc713472386420f544ce89a70e46268477289a3095611dc8678e81134a109c4cf905f135a1d14abb89991b660bec4ca46f1912a493a1ffc1ed139d0f5619083ff0de20f543bc8e4d16e62e14255920b2a96117c03c8e81188a1d2c44cc1cf12b11de65b9889887ab0c841ff86f11b162f2c5e78a591466269c0a48339236e3bb43a388951406482c5128953147e0574012846314ae3a0429d946722b60f549d546f187fe0c846c586f102b2229c726877912de4ca44b948a782b222664ab8e4d0ef31d2c740845f09551d2e07480e301d62cba378c3ff0d1b2954327ca592652269a1ffc32107fe1a347728b730957193c255468d86420ffc3f18719134e28cc47c83351cfa0d0c3468917229e2894378806d232e2262346ca03138206646fd8ab31562217c7438cfd0bf3093c71343ff86420ffc2fc8ee51636193e0698cfd018f030406389668bf33b944d189a1095611dc0ac8e8122be109c4cf44ab9346255c06988a687ff269c52a85f907810c861ff84ab1f8a15043a5868d0ef20c84327873526fe39fc5b28af99342267c1b389a48c9f2a244be8d8b02b60bf452d8d8b026605247ea82fd0ce61f343ea8a63204622b43a3830d0c9e1e12544c2fd13551de634685410e962f345e887490ef22a247b98bd502b603fc7268cfd16ea0a2a544c5411d863a0c3e086e705fa296a3e0c9a91356176c4cf468d8a821d2c4ce87c1143a1a349948a19253e1cd454447c18a823f4c3e087630dda2a264f281292926)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185c74340038006015c1908e4d007e16e401e808b1d06026c740874b0d46024407c838f176239fc1d28107032601bc4ad896512da04e421486bf0716259a083c03f0006015c72682151806389a07cc0911966026c740808b1d0600fc0018f17173639fc1c88a1e8137000c01f803d00ae16e472680f9183e064c04d8e8681f3000c01f80571c9a0c842ac821517d1027e0c9809b83ae229a045c03f1c9a000c02b94bd16624bac71381fb044239fc659808b1d022ec41c78b851781022e04f803f9c9a000c02b8321179a2f446ee808b1d0202446598c21005e026c73f835f25d616dc4079527007e3a0c278838f074a167c3518ac1038e4a0c3ee87df1d0e1ed43fd861d1e56110c91685e319fa01f46fd85c102de45f42cc872126d9026e6ee802f0e960f6c05487b30fb6070a048ce4d00064ac467e80571e920a2a045cddd1c9a000c02b83210ab211fc6598c21005e022c1c783b51d06167c5fa408b9bba0c84001805708fe32cc0178c211c9a549c73f81c310fe1f7435887b51d0e3cac67e82370087389c5668d8a8007311402b83211c9a000c0218cb301163a0404d80f91d060eec0e986a306be45cc2788f91077e0e1c0838091010e188c09c410781360e3c07283210ab207ec5db87ed04fa0d3c7e240f9988a000c0218cb30116015c72680f90216041c08a9477027104560458e811c9a015c0838f4b1d0e1a746228003008632cc04d85eb13b64f7c73f4107988a000c0218cb301163a0404d8e4d00ae16e40b681fb042a17ac7138e7f06be45cc11b8e870d5e171c97e84131d7d03e6740809b1c9a03941908965088225b4302889881373c5c73f83db0726287a045cc451c9a010c659800300ae026c1c7809f1d06074c07c847525d208cc04540f9988a393400180431966039404d809f1d06074c1c7805701f2256c42e813881f3015c190855903f608545fc8e27056a33f204fc0571c9a1ad49748ad0813731147268043196603940138057000616e478b8e7f01363a0ca58859d0f521ecc04f8c1f176a3a1a04fc1fb042a027c0408e268137393402b83210ab21ad497484791c4e08dc7438edd082a076449240918b7205b41808668810f274c21489d48087393402180039c9a31146ee81c5010e0364048838f00063a0404d8cb3184208645db8e7f0fba4c24083930e8137311404380911c9a015c20b838f1bba0714014809b1cfe03e49858179020f16a4744873f0542352a07cc7dd0f562e7a04dc0d9182d000e1c780d91c9a37740e2802900ae026c6598c21043239fc1d58e830b3e2b043d487dd0f66000a04dce4d1bba071401480f919fa40843d387ad0fb21fec04d8e830b3e2b5434d81fb18124aea04dce4d1bba07142df85f91cfe07ec0be4091810e03646228e4d1bba07140488e81013632cc61081071d060e5c5608bb70fb9041e6108cb301b239346ee81c500520c840838a1f13722edc22087dd0fda289c0bc827d0c060bcc514410780ae16b406c81c500520c8421d842f088e0e4c47488eb137602a44e98a2f146a39fc3d987b50c8a19542f68603216a1f6c3f692ef1472268451b8d4b02fe09f451d85351e0d026e0488e81188a39346ee81c5175226e40f480911d0231145d48321143e11045138e4d00ae1abc743841700ae2fc44e84091810e31147268ddd0052015c04d8cb31842041c74180911581041e02b8087013630846598c451c9a37740e280290b5a02440be8e7f235e42d400585c4813703646228e4d1bba07145d780f91cfe33f4026809b1d0652c460a81fb156d026e72685f904360a2a043cc451c9a37740e28057064215640438cb3184203944ad896512b2041c1c782191cfe026c7408bb708821f744b68ac10c0a3a0a04dc38f0756026a083c32112ca14cc02b86310ab2258c21d84e31d02157424188510d6a19544108f8d1d0625c41ca90b8810f37747268c4500ae0c8405c81fb010e0e3c0838e810e962594214844112ce25b41c28c050351041e6ee8e4d0ab22aa404dce83171a2b52043ce4d188a015c19080871d021d2c5d48962810f31142ac8aa910c63a0a02bc08719663a14726820d01363a041ee8b9313a61af4263822b045e015c93290ab2239039e11d8cfc80af021c6598e851c9a083404d8e8107ba274c1178b930d8216cc35e805701b231140858027290602a46fd87b303723c2c4dd8ac3030618141bd8e7e8137015c04d8107188902ae35987ae8137109402b80d9010e32cc7428e4d041a026c055838f178639fc1d58e8303a6022e0458bf919f902ae0438cb31d0a0454597409b9966009c7428e4d041a37740e294e701231f743da8b5919fa022e07f8d8a80af39340438cb31d0a015c740874b07ba259202bc057188a39340438cb31d0a0c842ac808b045e4c1473f89270d02120a045c057188a021c6598e851c9a0834190855912b6274c06e83df16ea33f473f848308f64bac9564057810e32cc7428e4d041a009c07280e712ca256c74083df013608ac73f838f07563a0c34f859b03a602ac4b68bf91bf6116c67e80570121021e0438b99010e4ac467e803911e23932043ce4d0116010e5f380431c4e2e84043436ba906308a043c0870169022e6228e4d1d0a377401481c50416328c3ee88110f56022c5c58e4d06d60e3c5cfd021173d022e05c8227011602d40208d4b0282) (ReplayFast.packedGroup 6 0x16cc01e8003076a012c6fd80e7009b01445df404b876a01542e6807508de183201fc3b5015500ce7268027000a2cc41098e2703ba25d461140279d0a393400183d31bba082c0138e8100723a0c0198cb3005f03a40179005158100ce6ee8e4d0072009c3608e851d021a841058033007e089c4ed403f8c5249a47a840339c9a3a0c0e38e810d42082c2d2800307a63a1ca5b82cd0b8621bc1c783910fb6219473f8c3d0bc200cca7583091a9500e6726803715e500ae7438e81000633f4a278b96804f3a147268ddd0416000c1e98027196608bc017802b1bf600dc741869f038e2b0477f87dd0c2e186c3da8e871c4e029c03e8efc805700bc726820b0b4a001400183d3035e30f43ee87df0f6a1e84118802a806f5474002402b9e5652e45b28e26804f3a147268ddd04161694002800307a600e41f881031cfe00dc0138e830d3e071c61e8cc30fbe0e3c3d08aaf0c7a3a1c30d8e27299633f411d8dfb00aa01ca013cddd006e3a14726820b0b4a009c6fd81af187a1f7c3d094b91d0e00a602694cb01cd009e02a81db13150016726800307a631140028029007e07ec02b8e8101d600ac65981390c46012c74181d3072e009c79c8cfc804f009c03f949b27660282025cc45000639340028029007e07ec02b8e81005604e40258dfb047a013e743911501cd00ae07583d307ea2cf473f81ad072600ac74186a3276e204443385e529d605045ec8d4a805700ac0d681d91bf6013c03387a50f4e1f8440583690ae6169c0b48e89058e0b2c1478e6a80af07ec00183d307de0fcc73f8cb3027200ac07280571d0e445467e807f01421ecc78593b71d0601bc7fa405780060fcc65983ef1cfe2ed474188a7009717340ec94951e3100fe0148005188a393400183d3007e3a0407580571966009c05487b30f6a21943f6804b1d06074c1cb86a30bca0bf413e404b800a39340258ad080df1abc2e3861d2906076476e8ed70d15012e0148003000a3934622803f00ae01bc3578215222a012a037ce4d1d0e1de47438e4d188a3a04075821528ee33f4085944f0812260202bcc45007e3a0400183f504422cf473f839300ae0eec4e8405783b237ec11e80571d0d00fe00183d307de0fcc73f8cb30056039405487b31e164edc741803f1bf608f4743806f15a100fe35a83ef1cfe05b41e985cd03b248747a6838f08a20da409685a717ae3a2471386231f824b82014c005188a393400183d31d0a00a46598027041a039405487b30f6e1ed443287a10fda020c713803f1d021a842ba808501163a0c2cd81d31579022e659820d004e000c1e980e501521edc3d087b310ca1e6c3da87ed0106389c01f8e810d4215d40458dfb037205a41748a74811718a42e381d9292a07e2042ce811d0a393474394b7047a2abc2d08dfb1d063a240ec937d0282352a041c20d0c362f5c741869f24e900fe1e9820d007e3a1c072806f1d061a7c2cd81d30aea09f417e85e080df1acc2e38a3f009733f47fa85c70b66428c0ec8ed70c1900fea5c823d155e168c2d08dfb1d0639fc74485cd03b2012c1d5860f26621bd48c140299d0a0014726802903f624cc7a88c4501063a04075800307a63a1c0378f09035a00fc741859b072e1a544338831089e2f9467e408380060fc4604806f9cfe168c622800307a601bc74181d329624edca22869480df2cdc01fc1d9114d00a67428e4d00523a04350803f13b61af4360800500de393201fce4d188a00a474080eb1d0a1a8400280030162084c4b68e270d7a1b0457e800506d63932014ce85000a3114726800307a60fc473f85a3007e00a4741869f03a652c492693b68053393474280291d0e01be59b81d91bf6015e7a8804d8462389a01fc00307e239fc2d18005188a39341e982131c4e186c01f8e830d3e20349db403f800a084c71380030162393462280291d0e00fc0e780051c9a25640ec8c22807f39340028c4501c20dac67e402987e239fc2d183d3297221bc785823d276e37ec74185cd03b22cdc1098e27046a2f1a002cc451c9a000c1e98bcd17a2377401481c5000a00fc6598c210f2e039473f80a906be16dc3d987db15824c2c9878e830b523a2402b804d1d0e187434b86af0b8e1d940378e27046237ec563816f129a3ccc7b38bed07464e8a037cbcd222a25e488e404d846e0134713405786be393401f8ddd26ce08940268e870b8e192c36482971cd501361218ee919f900fe7268ddd038a00a41e983f307ea3a0473f85ab0726330c1b481fb2576204c3d69021155900166228e4d1bba0714014800307a63a141058c3d0fba1ed400293471965001600183d31c9a3a146ee85a50416311401481c5187a1f7c3d080051d021a8431e86150c36499c713400580060f4c7268e851bba16941058c450052071461e87df0f4252e47438005007e33f411a8f511c4d00fe726911522d2308c713400580060f4c7268e851bba16941058029038a30f43ef87a129723a1c3ee881107e239fc9db8e830b8e00fc1b4838f06da0d740b38227016205c43148a3f19fa038402680051c8e25aa002c8b100060f4c3ef87a129723a1c2e3803f091e10945e58bcf0ab214c48708481109e21442028ef70bce00140428083108a1d0430c92710c7e2f843ab895d1d123f0488d40058fae1ee43ee8005019204c411f814702a100fe34986b30c7a)) (q (ReplayFast.packedGroup 6 0x28344b08a191422018421982f913ca0c5402283ff018a03ea0bcc0e708d6401c27786530eaa14fc76982fd145225bc521806108660bc44f983151592011406281ed01f730d46418ce881cf14fc76980e701f605e47728453078e433c509831b04460d945068a1b12c2286450b8a990a720b320bcc17901f63b4c1c3ca0d12c228645088641142d05e607d8ed308d628344b08a1100c210cc0628c4f1906340a07dc2fd02f1039e29f838701f63b4c1c780e71622261c5778b1481cf0e3c07d8ed307221d141ca8983161a2bfc582844b01cd0e567698a0d12c2284437b8a1687271c8c50b4391930a2c4c5878b070dee2c021c7c0fb08d6286c867836986d2286207dc53f01f60e1e2298c0e81f73b4c1c3838901f60e2e17e8a6281f71d0c17e80fa871329745308a65145625c437b8a44870f056c90c437b8d5a290a1b6c2fd14c1032629c80c886d70f14337872e860342c477c8300856b18cc09082b482f71d1c18640df864e241448081fb052a293429c82fb138a060413488890d5a3c9c91787ff148619dc33a86d30db63e3422f88611092037c3ef946702f618c41d78dc125ea36f21b4ca1d0e86284c05488951f4a25fc878433f85d2281a190c2e91415059e0b381490d3212ca180c4391ed50b362ed844b1115059e7e683512062059a111c3f904460fea165c99d1dda27e2029cf81090e01e4039916100a62a0a163c1490289071e4b78a291356082c5ca8a430292071ca7441098292042215ac53b1516406c41b850911361d7a14bc745090a14e405482970c62501c44a42978e8a121429c86d501524d0c8e9889c851f0524257428b8e8619bca7280fc84fb13f47ad42538a9e467a11fc5830b2a1bfc161423d92fe4da211dd471212d08ce50e897d236e12a444a8a1101fa15ac507422f94be4ca44d4421b8bb60be44f3421992ba0b944af421594ca084e99489ac8417298c19c89aa83bb42c48fe944883af1d1c57841d382920cfa0e3c0c3097219f20abc1490822055a0e2cb1d141d070e17c89f4833f077c0cf8a7e83732ee40f481df0756173477a41af93ba09dc4b741a994f2456a0c9c0fd0cde10ac44a417f951e267a0bcc96f1fbe26aa0b7ceeb146d05a637589a082cf3bac4d0414785560b7209cc2f113e1038607087eb135e04c65a88a3a81c3297c4d4832d0e86038208ac2e91409042e13d85cb01f9041e17889e881fb18cc5a040fb8df2296a07cc13305e219cc4f98275062a277207ac1330ce503ae17c89e481cf0e0c19b936881cb493c8418c9081c714dc82440e182923f34259949920464ffa06fc2531eb50376591924e819314ec51840bd80c228aa055cf7b015314e49ce40a58152029405540bb86c20d8c49140a981523162055cced01be3912054cc9f01c632b2053c01123f1029607480dd19f5028648b8072813f106c3c5838923c5026e2da94c6812f016459a40918d8a4c6202cc5cd0996016c02c408b80c23062042c3952a424eda041c03d266102063988733075201e203fc4f309f23c5203ec5170ef901d628c918480b30164305406f80be2632033d48f0f21015e27780ba80ab018451640518c522eec98d81f8809f283450c8a0f14264e5450840038d9e000a026c6e31ea9010e04b80bc807f37d439b4005800a310c0718c0c807307842e89312806f3c0c16f4033904a13045f740318ea23fb4945819f068900be460893e8057130426185d723c500a6061840c804f09944b6400581d6038467d400392da09a450b40019c9a000c0138001000a00a42dc803d042a4454018402997f6389a001c001083e377472680391d06071c0148e810002000c1e9802a804f00040028e4d1d0e009c0fd841f007a16e404f40279c9a3a1c3bc80291d0e009c01786bf00023a04726869d042a276a017c001000a2fdc726402780523a040008e4d00060f4c6ee80271d06071c015c02f19660fd48ce8e7e804f39340138cfd006e3fd2013ce4d1d0e229c0138004805300040028e4d00060fcc014803d0b7200cc0fd81390326075c6fd802b009d00ce0008029000a00f400183f319660fbc73f8e4d07a600ac743803f1d0616740198e2701022f741c788591bf608ec67e80fd228500ce002802900563a1c00085b9007a393410a94cb0063064c67e81d71fe900ae00080290b72001401e8e4d046e389c10a809e8053000400183f3184232cc1f78e7f0062001472683d303861f743da8f2b014e33f40408042804f076c4c44001800a393400183d31d0a009c0198e830d3e00a474086c1005632cc10680e900023a1c42c8dfb047633f44b680fb1b1500062cd8aaf176621c400087b5014900ae7268027000a015c7428e87005200cc3608e4d1d061a7c0028027005603d4453803d03ae4d42014ce4d004e00140268e8710b200a46fd404d9d0a000c00280270066014465980671c9a083474183d3155e21c43da88a7007a000c1e9805503ae013403a8cfd01b201fc0524067800a393449383ac80a30144726805790b237ec1188e2704263d42028ce4d1d0e229c081804b807a01540eb80708067009c0b68005000616cc59881dd006608ac02585c7007e18a41fe835f25ea52fc2cc86e309e63fe439c404b8066009c00294a503ba16cc01e8003179a2f4402586bd07fa4bd41d8860d0c22172496f8fe480973934002802703ba) (ReplayFast.packedGroup 6 0x2682085c639199a332c9a68f4681bf037c50c813f01be042c18a80ea8217037c50e803101b202e406f89cf062e04fc085809d03a6433ca1286fb02462ee466690d12391074e01880d90172273c04e8a1303a6283403083671802442466041d38a6e273c2a0905f2196285c1b58a10827f037c50e870d0216037c0e98a1b0e8a0da4867853d084a04fc5068061142e14ec27685db1dd6244c44e87c9103a2ad209fc42508be283409f8a1083a7286c1b490cf08e2116450b814f1421042e06f8031141d037e06f82fd0062042c18a81af85e227ca085c0d90172277413995231951037e17e8a63006228dc18c831b14c2042c52d8a6301be433c22f837a81bf298c3a3833f064e28dc2a98a4d01be06bc5148061087e0d9c60e8c49168a313c62682fb0ace117c8b99033138a07340f241af85f627140c0860503d104de779950081ab1c643f440458aa204dc38780d522d900ce1c184e90aa204dc3878507220900c60228031006606bc3bd84f724ae05640e3c9f305e228620d7d25702b20c549c7877b09ee1314261925702b211b48678ed3120e2864514890313563f5409987cd2046071c5318749218a06bc32c8a5b05d2281ca8891b1122a290a0e3d2570ef613dc4d5814902b228643a389208067071c01880450ef613dc26284c324ae056423690cf062e197c05883fd00fa52443c083c90b761c142c381d305fa284c242803283a748d486281af0d15071e022803124ae05643bd84c5098611b48678ed305fa284c47088df133a2834242814900661d248629017035e196450b81c7142246c4a889260838f1d243f44033a4ae05644ce81330aa23b4c506877b09b225f450e8b330e1a1d1c3e787d5107e22b41c18789006628420d7c3cb27a106864d487c11d8609d472f4031808a1dec27b925702b211b48678ed3034200c452d8a190dce26aa019c66d00650686022846d219e068417e8a128343011492b8159063602c423681a10ef6136429f82fd052e26720d0c0450ef613dc530804524ae05649ec40318636247c78a84fa805700c4015418f8e3213dc39e41579f8e2a5a074ccbb1d1a03a472b40458a7e011427b856d035e0d4cac38ed317de04b42c581570a7e13dc2b680d117de15a42128ed312ae25cc4b18967034225c20abc53f008a13dc2b681af06a6561c7698bef025a162c0688569084a071c0e981db03ba055c4f582e513fd055e92f8157031e26bc5328f9513ed055e505899b01860ce40ab41dd985e27c20edc1c71eca1c74368873d0bb207740ed91fb1345076e03084eb07062a5c82289af135a205440b866f104e3e3413e840a83a73b4c27b958717de14fc2b484250ada03440e3830f03b6074c52389ff1dda268a0e9d58709ee2fbc29f856d09d6074c92f80610706088c7f286f51772047c39b8365200217643e3839c84470d3c036819b090a09dc18089af04a6266a0e9ca4114be26a40e98a0483b70c3c0308353069e3d9438e8add11ea0ab439e819b05b217642e6860d03b6077413b8c3e83bb290454b89a8838f28ac5108a2d133e289c3a1866f018650b458b8e43112a14044fd88411eb506be29f804509ee056c2b6413f870628743a3823c81db0bc44fb40e785e22572055c6ad05e227aa022c53f1da60114073845317de15bc86784c1098603446e180ed027e02ac03689ab14c227cc514896f02f304cc0308ee681db0d4c1e3878f244a17f418780ec8157039c022853f08a615bc86780330cda04fc068806d05f227d44fb87430156449209fcbef0982370c29f84530ade433c1e38ed3061e4894076cae322fd039e0228ed301ce28a44b78a4309d601842a68433070604fc4d581330186355c882811f10320e6c1b28b6300da12140908491092620fc4f981950e160c3c53090df13ba1eec44a87450e9a03b41068760827f039c4b78ed31452290c2198061008a298c09f8a5b172a05e418981af1ae626aa0bcca5b14c629843a181c6827f3b4c5148383086611ac4d5813301862a5c2ec86bf0cda082c0a4913281cf011407380fb85f20652073c0e7008a03ec09f817912da259c4ab8133122a255a0bcced302f229144d182ef13fe4d3c2fe830f1b4227520bcc43302c226b44d487c10dd2206443d943d05de265c348899a82c30e0c219854d09da04cc0618a97220a1cac283413f808a039c07d84ed1da60e240b0896d12ce26444b985db070610c4386866f10521d0c8a09155103222ac281813f108505860b0822f0bb61bdc54b89ae81f73b4c5138a2b12c628844cf80fb00da3eb41a98ed323f6267a07dc53905f2279c18781dd13a1039e09680450a7e3b4c90c900708d603441a984c3098a13bc07380fb0f1e1e4c293874f0bfa19fc2a5823f091503ee036848501a213b407d895712e2259c4b981330a721b541c186ba81f7034407d8a4502c3268c4468a4681f7018403680d108660bbc07d8703198a070a07dc353069e376c0cd80fb05c20b741548c4f00f2029c81c81db03e248ac64340fb9416497492a899a81cf0d4c068834f1456267c4b182f913ce376c6d0819a808b14fc073804508a605842b74045808a3b4c1c3804501ce3b4c4a98c2d084a056c17e8a2914b6290c4d5806104f654f46b9872714c50116073853f1da6401c329846b09de01141e3854a808b039c235900709de14fc76981790ca6))) (q (q (ReplayFast.packedGroup 6 0x150482590d30062041c507899d141a0e4c50881672301041e04c80cf00522f54230854121a6071ca0884f70a82412c018871d0e6a45c40188107025200c4106862f05e227c408489ea841b26644d28af9024235520e3c099019e3dcc0148bd5020a4a7c18a834715764e3c0e2c5410aa62f6c65d8e57041a07fc7488a871c59033e0678a65038a297c0188a3b143a2d444d741c5813200a4067890d121e28741298130819f033c04c80291436071c50b899d006207120e3c8df11c200c4507847718e6284c0e389f904a60bac4db425388ee180c8a791d52a81082e1e28383084e20f440f83e0838f13dcaa589b7038e0bd44f241c78e3a138446f88e124164c7439c873d141a1b442ec83670146019441a88391422206c42583cc81c3199c5968d9a819f033c01880e10415033e04c84f7005200c4067831904a60d1c195904b0a2a11dc18d82e903863a349d392f705f6071a129c4f7209614bc639871d2a96482c39c86d101ce3d6c44a889d107646dc4cf80a31349082e52e82891359039e17d89c6819f28e44d0832d020e0ba44fe871d11ea032439c86d11eb6225444f8ef7171e2014a2d824306a102ae5228a2b14ba263c33781ba805302ac50e809900520c8427b905301d9015602a805f2a322722055c0ab01ce285c4b080990052033c27b820b13ca0b944fc871d047a094c50680610d861cf44048a1284a7546449d423d823e128ca49420b819e00a405580e712c2285c3aa8031062a02e4564809d04ee32a2073c0ab01ce535c4b641d7a36e20cc05140e78156039c17894d713e1039e0148755019e00c418a80b9159202741398ca881570264055820b143902ae04c802917aa117c82f80cf015628340eb8a108157026401484f701560ba44af905301cd02ae04c802917aa117c06780ab20be1d54018831527ea02e4564807902fa0274600414f8a76053a119c43f085a2882117c53b29920f8210dcfd5042b05243b4420b8642552c098c2fb1391038e071907f14260d94aba4113813a2c82014c113143a25cc53280cf013200c40ad89af005204c452f40299f5a29448af94f900aa28b40148a4682270c640898a1b12c2026427b815b133a08cc165820b142d01be38e8fad09ee457caa5807922e2085460e8d9300de25ec02f88a112b908564d989c7114226fa089c113063105f602f8b6e8227026427b8031052a056c8718fad063607ec17482150e3a1ce439e82b9055a0adc17d879d1a3636246b38d930282044c0be8c1d0fae0ed43f78af905061c4492a421586564f32105d15f09ee1c74aa5873900f22a8c4dc82b70491071e32689b483872b2c04c40cf819e02640188a0f020e283c94f82e913f906e651d88a113d1033e01880cf037202640188a0f05d227f417d954b137506e65078a3b0fd628d20b3c82f0faa456a07dc427111e207c1f140dda6c606e204cc0310132037407d816683770e0c5e4416792de059c2a090d313e606ec1789509143106ee51489f3146e2934094812106ce35548cb917306ee0de46ac8d270afe002c14f82911a8d059e51b8a610a7627cc53181c7123654245148a4d029f0d9c26e86dd2446125207dc16701f6059c06e8099029e542417c895c829f059c06e8099006201b4381820b0376053c53241bb923606ec0e1420b92e62574450897082cf03740b3416f8eda398a0b3c2fd01d5053e572823c81f32584179895c81bb00c406e80f9061e074c51b89ab041605243fc89dc81f3037404c8031143225bc5318a37135603e4530853b02920cb40b39499236e296c336889508ee4f54a3340f981ba150453189ab14322e4413f80f9067e495452d870b2096131410b40dd813200c40a78311061e08540b7891b2a120d3c50981bb1476278406e8a2c83770d3c50986d509be03247ad8895113a3e9441d849527362be20b7c96512ae25cc4ad82a5249d053e17e84ab1339042e1b68a1a81bf0bf450740cf806228e204cc0df02163eb406890cf006202645308a63146e26ac3a1853b04fa05243e684af1f1a290c22f816f14b5026606f810b1f5a034401880cf052e094c29e90cf029e0c041bd845f013208bc0dd863304363aa21bdc53b111a0dae3a2814906d312bc523430185f226620a7c47108b208bc0a7888d2b29053e4d1814f135d0b364cb89d502c22742129c0df02163eb4068803104a50a5e7d680d10429033e06f810b1f5a034486780d900620c3c05c8253042a0a5c0ed847108be03640188ca9059a333415c937322a2001c0048c01019e3182166d0cf0da21cb45dc8f3b2a86331a14bc09d13c222344cb4253947628e444689a083cb346ca948d9e8217079408580df00da298c12989f317c220cc77b827da2b626aa129c1e50216037c18789dd1b4226aa0f2c0df021600c451b81d301b22984189854101a21c240ca80b913ba01b40948c552a460484514806106ce2fcc9a08c6c83a70c44530410b81be042c3aa8313040a2b22085c0df00da07940e9810b0e06299436a823d8252508c6ac410b81be0364018830f14ca02e44f086d50215088e515898f00c210fc0718bff08be29120f2c0df00da4ca40e9853701be07940e18499024226620f2c537069e0364018830f017226b43a186d50eba227441d916f0216066c5de410b8062027408541db8cce2cb466541d3806228ec994813f8062) (ReplayFast.packedGroup 6 0x28ec18789e10c7205644b981c314bd026e0148b1f013101be01880990052026c03780c301a203647d6806d21c6038c05580fd021211840a789f1129627aa084c14f12b903f601480991f5a01b41b38f7300620c3c0b38667165a3642055c0e300620264014809b00de030c06880d91dc214bc7d6806d21c610947b9897114ba118452280ab0cde2cb4a86830f024227d2071c031013200a404d806f0186034406c8fad00da438c4cf8963144e11840848a2081b3438c2128f73143e268451c89650e8611840da8a2e81a3030c0378029006203440ac897112ca255c58e896c81870264014806f16e6255c018896509ee030c7d68ee11ee653e4036852f12e2259c07180d912b9038e1e28485061e256c7be86f081870264014806f16e6255c099809b12c613ac27b80d112e21d0c061895d06720524172915b12be1f343e7946d20461f144ac806523dd036617282f512be51b44ac40c380520d4c04c806f12ae00c44b2809b12c60c3c06780b912b601b40b383390292456c1b387cd1c9e32d481181ff02f501be014809901c63eb403690e3084a026c03780c301fa0364089813302fa01847738b1d13e105f645089e6822726a44cf82b513310366061806f005202640718fad00da3dcc06c809b00620c3c0b380b9038d03f603780990052038c770852f1f5a01b47b9809b006228ac4d680610266038418789f51722048414d87c2818701bc014809901c63eb40368f73006228e4070830f037101be014809901c63eb403684e1090a438c21280d90136153c27b803129f2030c089813300de0a2c510806106ce3b9c4f5830f02ce02e44ea809d18ed01be018809909ee00a42a7809b01c6438c2128fad00da121427094f901863dcc06c80fd00de0832089c031013213dc014854f0136038c87184251f5a01b424284e129f2030c4cf89a300c209ca061ca1f134228bc09980c304f9038e08980d9013605f40c983d70c660724071817d0326044c31981c30052036404d8031133e01844cc88a100da2ba41368c3e838700a406880d901320d3c018830f019e02e43338ca50335064e08980e300520d4c06c809b0062287c4d08061032606e40368ae9067231220c9c029006226841a980d1061e199c596829682fb038c04d8a27135204cc0be81eb13e105f604c8029006228d406c830f019e02e40c940e3822600a404d80990062070c071813304460a2c0be90cf08be28844f581eb86722ccc5c887cf05322b620bec0d909ee01b40b3817d00c210fc1b38ee713d6235c46c845f054e07aa0bec0d909ee239c4718a2113ce117c77382a702f90a2e29d8743051d09f60ab83830e16444a111c0e30386044c014835301b2026c04c834f09ee00c418780cf0172066c0368167013a088c13e845f0516018421f836717fd0a2e06c88e711c60a9c19c807902fa2ff213eca2106ce0ce465a4223813a18e429d8743085a142c25741eb80f2312a071c0990136070c089853b133e018427580e3133213dc17282f5133651b44ca40e3813200a44cf843f01b20d3c018830f019e02e40cd8af9013a038c5ff845f1345070e089809b013200a427b8031143e26840308133038627a4773806d219e117c51781570e3a0b944fe41c38062026401489a106a6036427b830f0172274c19c814916661f34811817b03d6250c15b8f65229e27f417589ba822700a4068809b145626b4089829314b906a60a49416822700a40688031013228e4515843f135a13dc07e89f50226291422f90cf020e01b44c781290242354a089c1570e3a51e207ec099005228ac27580311472036418780cf01722b24036809d044503a605c866726de2b2204dc0e9038600a448d80990136438c7b983d5084a03f44b38971051625b207ec0990136438c21283d51ee603a40e181130e8606a407e88951dee557c8ad89a2835302640e180e901363dcc1ea90e3084a3b8429781130e860a22089c9ad14ba291409981a8813703a40e18029123602641a9827d0226432c494809b0522255c4b68633052f0ce474842918132070c08990cb1252026c22c827d01d20a4422290988137026c8f542918052026408990cb0a7a13dc1c2891b1daa00c422c92b301d2070c0c989f103ba54649064193805226a41a980d1069e00c41878667165a066c19c86a8822709f43a180e9038600a448d811312ce064c4b6411384fa1d0c074853b02260a4407e810f112a46dc4d1429183860a22089c27d0e8603a429d802901a2070c48d834f006201b4089830f051203f44508895236e2662144c9a9051e2902089c0b90cce044c0cd427d8052034407481c3123602644d68a5d12e204cc222827d148a116414489f505ca0bd45049519138d0a2601480d114ba26b41a98031061e199c59583391d1509f622281a9878a19bc0a4940a81d3070c0188a3501d20f540d48a2e81d3026401481c3006228d448d8965134213dc1a981a9145e3b541c2845925660ce407441a9806206a44d04273818a1032129ca0905ca27d2106c54f090a263c5158a09148a138409a80610e2a12ea0e3c667165a46ac5158963022627420b3d19720661cda076ca2b12c627440728a20819f1bd406780ec820f40cc9e986c081db1bd427b80310a7a42ec2d78736819f433c5dc83ab0e6d00a60148a1d038e03b2014c0290132033c5ea846109ee)) (q (ReplayFast.packedGroup 6 0x286450880951419036604c810b00de01dc29d8a17153218cc3a282510ec101de04c810b00de0bf4033cb5114b5014e00a80290062056c1a7830f06a602e4333805309ee3d6482094c503360adc0a74053802a00c40ad830f0cce02e41a980d90052154c03b8487219e13bc29e81f70dfa014c06e861101d2068c947806702ed03a6931942e80ef056c018806f002a0c3c03b866701720d4c1a78099005201b40cd81090daa03a4033ce0700cd03a60bb82b703da093206cc015005200c40ad834f061e0d4c05c866701b213d48658ed512520e1422c86850a2e14f4912923117ca0334875878f03364d4480f818902ed03660378031002a0c3c03b853b165a199c05c835301320364074853d03ee1bf473c8e631d2255fc182830312b612bc4ea40e98a760d3c036819b090a4dbc59f896681b314ec4b68745051101de4b880e914b9018e52084b112d90056037802900623b94096806302b211dc63980d901ca13dc38c818f20f645c43018015001a238c47988ed119e01dc1b3842700ca312a072c0d9013231cc0148ee500de03f407682fd0225036601480e5013231cc0148ee500de042c06c80ec8227293452180fb8e8a086a076ca1114263ef43a2821481b300a47728c73063611dc36c810b025a03641a2823f0a410366869852f0a2e144c27a80291dca04b404c80310aa61c946d9823f275a44b414386d110d204bc1578f8a80c700a4772812d013201bc06c80c701da13dc0c78f5920f6180c45788e311e623b44678063081903b604c80291dca031c06980d900de00c40ad830f06a602e407d80ed022615942b3813703ee055c09f89dc82af055c3c8806724ee1d44334817682af1ac40a7ce0702ed04fe166895a826f0d3c036819b021245bca37883282270d3c772812d219e041c036819b047e14842be81f306ce33c462e81ff19cd04266d0896e81fb29145158a1b0292078a07dca61148a25c40b08a2a80672d8450c896113f2283450882330065036601480d901cb18040c740d982b6407428b802915a611c427a8ee5025a0d4c11f878f0a4213442fb8d68813300a404c80d90a8215bc072847708c2416c25e8749062a154c5d692c50eaa2b2401893bd094d039604c80d920b612f40148749062a154c2a08bad258a00c43aa951f1591036e3aa8315159200a43a48541270a026e04d877281b302647d6806f0052036438c8ee1031e438c28b878d0cda1acc06d925b08c226944d689a9133e2e9c4d140db8062036427b80290132438c0c787191dc2145c3c686b30c3e19b47d6879d0a5e01bc4d689a912ae18cc06d8af91d39036e31990e3084a17641ea83b50c0e268c4ca83c504f21a9c43b8879104e208493583e501b6306a06cc0991f5a01bc06c80e524b626944d689ab1352264c4cf40e581b202647d6806f134a26b44d589a912ae264c4cf83d516a9038e50683d51421037e6c983df1b35036604c8fad00de00a40188ee522be26944d689ab1346267c57c853709be1b541e2842722de2a7441a9395106620e42ec866d104e206c4118a23282a0f8406d863112ae11dc35b40d5931e291451584271b1d02ae17e833e813300a40558159133a233446480990a820c54869938f0ec60684067c7490a82412c26190c527a219fc33d95110a55026605588c9119a05644ce8029006226b406784f720f60262067c0ab02b22a244ce40ab81560c440ad40c389de1bec09b40ab80de00a401889ad2a7e26744ab830f0172265c04e81db1dca03944d1409982d226a2037c099005200c447488eb00de13dc770818f21c6506c28b85d920f6109418f9177146a19b44d080c30156496c2308a1f145e052406a40c3806200a404c806f11d223ac27b907b146a2684a0d831f1ee628e4770852f061e41044e986d1029219aa055c965141e09ec400835080df00c4055831100dd02ae0188099146e28e417e8a0f061e274c7d68a310daa0c3c7d680311b3e4d347a38186813300a401880ab146e02643b18a38813302640188029015628dc7ac8a31134205645078fd50f9a3e34abc8be2815700c404c815901bd026e15b8176813300c404c830f0622259451c89a11b42274a04cc13f0062174a037c0df146d00a6037809b013200a40188a3b14ca14ec05590e31f5a109403680cf13ee1b740618a2d1712028c41c882301b225cca40846114be424452340d9805202640558fad00da01bc04d8a65019e27dc36e80311476030c51680a3106e226c41988270a7626bc27b91a7148e54e47ee8a5e81a318cc3b040cf805202640558fad00da121403789af013629940188a3b09ee0c3c4f08745029218e40618a2d02ce2e2406794811611033e5328a3b13c218e429d89730172027407d8cbf148e54e433340c3805201bc4d78149013629943a280ab006228ec29d891b07aa0da44b940ab80de026401480311476026c532853b135e13dc0ac8973026602ac4fb805500da433c0618a2d019e291c22f8a5f0c661d147ca8a0b1eca1b443b093ed1129033e0ab871d2b25030e014809900de026c532815912e626bc09980ab13ee015403690cf006228ec29d845906d501561728ee700aa282a055c06f013200a40ac8973006228ec04d8a650a7626bc18780cf13c202e40368745029202742578a4701562b2c22f8a2d02ce2e2465e40ab80de00a404d8a650062) (q (ReplayFast.packedGroup 6 0x266c50289fb00ef18cc06083671a0101be4f9806794c226ac7ca8a0680c700a400a801f00a6014400185fd269e018c27b87192a6a45dc1a990e30d661cf2031ca611356281c6e7874501822d72029c01f0066014ca6c8a1880a7000c00f803329b206ba019c0030631007e00a8003005217f400f934f00a200cc4ae82e712bd01463aa8313159100ce00180290bfa007c9a7803100a2014c17380310052000c2fe934f00a600cc4f889990d4a27d2029c0330e5228244f18a050dae18cc1368e63253a399a028c031000600a400f85fd269e00cc772805305ce26644fa805113d5014e2fe8ee5269e28244cd89ff00a314ec0a48745095d00ce4f482e713f9007e00180f900060c642a080290bfa00c400f82fd141e285c4f28445133a052417389f90e4a477425b87d114221ef48658a9f1419007e39485fd1dca417c00f8051133a2844506814900661c9431d4051803e417c772805100a60cbc069834504d24a4a029c9eb05ce27fa028c2330e4a0bcc2fe899913d6052425b401f93d20bcc507401580062c9c0fd8317000701bc01480310aa602640018fad002a1d542a08f730e920c4482d8315175a31542b784bd1592007c33692c5084a547c23080510c6e014c0338063149a51d45094067942251d4521406386ce14dc0dd4053941a51d451440518a0a296a00ac0031f5a01bc0148031002a014402984f71dc2063c871861f0a2e17648bb8063061e01b48208e07165a1b4415b82b900cd018e03780031f5a005492d80510052014c0c785d921c61184770851722ee19b4031871909ee00c48b8861f013201dc04a91ad16a2284a04acb51141901de04f8a1680cf11849a5810302ee2ef441a89d480c7293c52e8a2b148a13741c19181209a40f2029c0510006005492d8fad013201bc014803100c60c3c0368667165a014c0338d7508c2145c2b8934f0982032c0f8807714b60f3c4ee40778daa2d4c4c98ead1c6a398c4e882b706fd019e29b848500ce2d2452d40678a6e121436a806713264ea45104067944e29041b383c5084e1d14117405380de000c7d6806300da14dc0188051061e2cb4333801524b600a40e98a5d1456263c26f843d0bb6014c9e08a4480a710f46ba84610a2e014c74b8f711de9018e04c8003002a014403185051432019c0374063943651d453040518006005492d8fad00de00a40188ee508ee01449f0856f0986145c3c6866d0cf619fc031830f00da4d3c703810701aa01dc360809513ba2ef4a9989d4812b18e404a8fe926962cc4250409582222cc40bb40778cda1a5c33485b9262606940e589c5137254cc4de406380060144072801580620054031830f00060382031c01500063eb404c806f0052018c4708a171426286c46f8961090a14dc22281490e8a01dc50c8ee1031e145c7b891770cda02543428770812b15445b08a11078a143c20740779f5a284c29b84851326211c0714063802a000c04c806f005200c403b84f7031e187c87184f71f5a018c1ea93e317c61b4437280fd21260362031c1d50c0e039c849806280ef005403b405180523b840c790e30a2e1acc8bb401580523b940018099018e4fda001c06f005200c400a87550a821d2418883151592000c86987630186007c7618051142e28645098a0d0c6e13b429b843d0bb60d9c029846127822842029c5db087a3a5474f4051805200542a0800321a61d8c01880990622007c761874901860c543aa8ac900de01440298461012a18dc13a809b0cda431438580cf1cc61db405c40cf8aa229345218a29090a14dc270813306ce082a05cc275293d026e04d816f293d026e5218a2914da3f5204aca5b1496289c5208a0509da12141c1804480a741c48984051806200a400a83110006007c18a875515921d242a08dad234a01440828461277a026a028c01506220c5401880290006007c3a491a5204e1c942a090d30ec63b0c06185531e4644c426280510d0a1a1c04a876d22c6014c2dc81011fd207a453581b305fa271204ad52b0ee5014e00180152262130402880cb06220c543aa8ac9006200a400f8749234a458c2dc825d041d014600a9131098a00a43a491a5062a1c942a0800321a61d8c0188311003e3b0c061806f277a1dcc15682b7232e0b7c2e883d9020206440f481a6803f154c2a087491e463b9482580cf097a130c00d801f218a189c96a4003802a0c543aa8ac9062200c405c805100060d1419781c4800700a418883150eaa2b243a485411b5a000c04d80290e9246946d68755159200c48b185b90405014600a8315006202e404c8311185a1d5456480291dca01441a2832f01a6031c86b8c5b1c0e1ac48838cee80a30c5401487251b5a036a00ac029002a014c0ac809509ee1c640c78051068a1e3c3c985170ea2171c92c8568813f292c07d8a4080a300c427b80290c3e3d640c7809900de4f8c5f186d10dca0ab406c805111c2237c076911708c246c43ac809e80a32f8c368805116a203f65258a271faa3dd405140518a762f8c36893e30e3213dc2a990d32a3217bc289851710d2025c8bb878f025e014418f80fd0c6638d470282af048e055207ec8fd11fe292c3a2814923621dac52040d99212242c50d8a5d149e04cc0a483251faa4e5c3e68a450bce46c40518929145502560298159002a01bc08580d9219e11842398077142e) (ReplayFast.packedGroup 6 0xc4d389d9212e1fd4028409580520254532809514ba025407387470df2286a07cc70d058d039e04a8a5d0052039c04a8a65061e277c0e980eb8e1a0cdc0a285011f4d039e04a802914ca0254075830f01ce277a076cebd109e3e947bc8a0881d723d407540e79f3219c40f68261066e22944548a0920461f9412b409581ce025429a80e881d73f2c03640e7812a139c82b93ea812b00a452f80950052039c1c588f510ae2942073c029143a0c3c27393eb10a23e347b489e0812b025408a809500520c843a283270a6a139c9f591930ac221447d28f8d2ae61e12071c1651b09025629a809501c6039c074cf771351039e187853501ce3ddc4cd40e79ef222947c68f692aa5038e01489af23ce282a04ac02905962bdc8f38a8c80ef057c6c6402b8a0213fc490402980ee038c04a8029069e000c01580da81cb0ba450140e3812a00a40018a530dce269a06dc2fb138101de04a80770006295204cc6d1211d025e17d89b0812b00a41a7831b012a0264014834f0006057c04b89091216036c01580ad20f6271c15b87331ac1036e01480950132025c4d6814902660c944858909069e1c647ac93cf149e1d3c2fd8b6b1eda28ac212843b0d82195c51c4097812e1f8c05686d101ab139c7dc402b8c0600aa04bc2e9012d030e17480a9a9fa266a04cc029013226b43738a5c81334654a8189a8812f540c4cd4095805201dc53084e727d6213c77b8fd5135500a604c80950052025c3f180a9015a0d0c15680e88153025418780990152030c06c40cb85d62822061c003202200c4175899a8153277c04f80c2812f02540148f5900da0c3c04c855701520d0c065942f269e1a5c2e385230a4e1d446d680e90d160aac15682a9208204ac2608097262216c420e80db094e000c0ae810502ed02a605480990006295c0019011000602e61758a02815302540148f5900da0c3c04c855701520d0c065942f269e171c29185270ea203a434582ab055a410409584c1012e4c442d8841d084a036c29884db0aba213c77b80b901aa221c4d440db83360792054c09500523d64036830f0151036650482eb138d03567bf8f6881a314d43cf40ad91ea1ec204cc00301321c9404a8029068653cc3c7874f0ea2032c5af80ad11f5032e1a187250e6e1cf41569356815b02643928095068600a43c787510e9e53cc47a94c5061e17c4301869716be1a2c28b806d0006032c36880ad1215032e010800f024e0d7c036812b03b20d6423e815d033655fc83192d6812b032c04a405182920142015d14f29ea45ec37286f30fc62afc01540cf8dea13cc39d40cb89ce286c9f5809b909e3bdc7de899c805700ac8bb40998006026404d802914ae033c3688f5900da14e418780031f6a225450180cb13b1033e7ac806d061e453c0018a030a72000c06180cb112a512452940cb8fe6269c19d814929b5030e00189d88137000c50a8099813600a47ac806d01321b4406189ad23c22822061cf591f0601b2056c7411125026604d80291eb201b404c914f015302a42989285109e3bdc05680b99f7a26b2056c531250a21447c68f691352479c50240a993be027e4e691e7132d026e18d8099861e286c4fc91e7133901de17e8729005201dc04ac003142901de17e80770e5200a450d407785fa1ca40149403133901be237956480c736146d281d11b31013e6b6885d16722cec1034029861e00a44ef830f132e0c3c001940313b100a602789ad009e26ac037804f012a018c9f888511f1a14d43a2924f005202a4318806d061e268403b846f0a8602b40f686bd03e21a0c718842f1345018e9f888530f8a20644288f8d0a6a1d149278fb50152255c03689a100ee150c0308062812b000c02789a680df013c4d58745009e01bc029407782fe2682037c535005218d44d4406388922ad2029c003134d014619a94da809f00c40e9814903da3ef419a87cd20460c343a0934f00670bbc5044031829234147de4029a89a4fc200fc85d021900560fd831a8007000c01480310bfa005400f81592a1200cc2a08313004a2eb47b98d75277a1dcc93d868b0af648f2019c015003e54240ac8003005217f4018803309ee1c645b9917721c611849f18be30e7a1c1c7b8879880675424036891b0bfa4d3c01982f905ca281a019c9f313d2278c4fa89e714f61b5438789931b2e27c477289ea803f005400180290bfa00c4019854121a6013c8bb8bd50cda118400f8a0f13ca08f45068a112a1a284c39a8946803f0054019854121a6013c0018bd508c2007c09c82f11332279c7a189ea809f000c02780eb1431013e00193f8803f0054019854121a6000c01485fd00623b9423b904b18e62f5426190c50cda0c5c32a87730da2013c17889f313d2279c4f5939513d9005600180290bfa00c400a801f00a64d3c028806312ca25c44b7895d12ae257c29d84f70e3254d48bb814906620a043a283530616438c5f1873d0fe61b44359889501a225b2031c029002a007c0298051000617f49a7803100c601bc27b87192a6a45dc30f83531f5a438c9f18be30e7a01b48128707293a3dc43ce858d0d160f5404a809900ee027c05c809b0c6603041368cf28137263c04d40b9944e0a041b380c119f1027e4d48af901370a041368e3c80ef27c44cc89f500ee279a04cc9e9146a268414080c104da33aa04aca0913fa))))) (q (q (q (ReplayFast.packedGroup 6 0x4762c391190211045638d909a80fb130c38f8f3e80eb017c13c91c480df195423780b100fa0e32029c0110cae02c448f846f00a632649f3822b25ea0472029c4f3090e01d403785290a86014c76d931c822706040734111802215f40c6810d8ca249a2085c6791add00fe2f8803e812b02547d0410980224b72083c0111e8104169b893408207000c74240578a7a015a080c0110b0903f6008835681f3000c1ad404d8e2e013207ac011202903b600882c081cf004416240e580220afa06dc01105790366008831c819f004418b40ad80220c62055c0110a49026e0088e9a80a301441ad40978a66054a04acb7d0c25014e2669516809f0d0c86a403180224e7a003c00712a100ae29e93c28053000c726401f8022062c16280410449004600f80030022001c1888a1511f600ac01482fd14a9007e003800300220c544ec8311142a097400f80310006001c0088311142a4fd406d401f8006001c0088311142a296418a89d9003e294a018ca59064e523452a402b800600445298003000e00441888a15062a276413a80f5134d007e13a953a8023004401880ab000e00ac00f8011062a4fd426a8f592956139c2af885b100a025a018c01f000e00ac00883150622000c6d6815f0fc635f401482fd03da2772015c02b05fa0042015c02b009e0044003831504ba2772015c04f0022001c18a809b012a1ff43f9803113ba139c0159192809f001c00880ad003e4fd418a804f00a609bc17489cc80a70ba44da404f8eaa013c3fe80531f4a123cac48321213e3de446d40ad800e007c82984d911ea0e7ca55855f10b620149fa8011062a025ea2b809681370c8c008409586a20c9c1c540538ffa200c7d28fd91d7a29447bc8a00809f0d441938130803f000c003831102be001c18a8011003e3612018c32306a21ff43f984e51c3e464c01589e0803f097413589da8023001c1888011003e00c44ce84e712c2237c28890ff141d00c60038311143a0c544e78053003e001c18880030022059418a93f512c2273c4db827107fe013a00fc007062200444b08a17089a007c50e899d0062286404d90c8806304cc003831102921d2418a89cf0022258413b844d0dde1c647ae9179063e19b45998b6b0fa2284c43e854509e641ba00fc0070622285c00882d512c10046003831109ce0044507801f006217fc508809b267100c60038311143a0c544e78053003e001c1888011141e4fd44db803105d627e2018c00706224fd44db86ef09ce482c47a8a0d0e6e284c21d80650bb253bc1b383a0803f001c1888011141e14cc2738003142e11042ae884f1dee00c450e899d16660c7c7ae801e806314cc273844120ae1572008c0070622000c4ce8011003f543c50c4011800e0c44008874911c21bbc7ae849f0cb2191c00f83448023001c1888a1d0062285c46f88e1062a273c02986ef0021014e0758a188063001c1888fcb14262a3c50690571ff500a600383110dde1c6405693d0803f001c3a486ef2a2223d416193c90e6d00462a39558800f007c0018a57000e007c0148a64800f001c00f805109ce0ba450489ad05fa0cb4099889114c20d4417d89c70c06033c52788731d79001e00f80071436007c18789df002203ac530401180a2007c076806d0dea453c06c4007803e001c0088a1b003e0c3c07589de8023007c5304007803e001c4ef830f003e286a003c01f14360254003805111ea000c2a4805303f61c7401882e105ba0a1415682a9050e453c39c8737097a12fc2fa84cb048a00440c881f1029a3c6c0bb4007800e0256028871d003e00a404a831f00620b74156914f04b629c204ac1ed135a1d1c0a4817b0fee408c3e988a523be05441218954800f0144003805386a607b40fd8d6d012a0adc8a78b3a800f014447a806d0e3a00c40a380068063131409d8f6128da546c15681a705b1001e47a920b03f61c7417082dd055a0aa4143914f0e6e17a42fa84cb048a2a9400380110c86530c0f88c6f0f46124c0a08c3a803f007c001802914b2000c00f803114aa014ca0640758cae02c4237807480a70c3c018801f0006039c00f80310006295407c89a68063014c018801f0006039450a40538062007c00189a700a646dc36886f5112a4fbc52440538006269c0148a150e3a01445c882fb04fe014c4e040c385d62702018c01f0006269c001830f0062276200fc5350052007c06189af28424a12061c0290206007e00f87450a6a014434982951eee03f41938bd3118e232c0618ec500ee15e47cb89ab05f60ba427394671d7a1b6c369871d05b6213c7d4810081fb14d407e8f771339040e07e8a1c820312d43898fa50f0a185c4298819109e1fcc1938fc9046e052c183816b05061fc43d087fb10c218f42f0835d11ca10ec1cc40fd803e0c3c01489e10a6a3ddc4cb40fb885e41a4a0e90a8803f007c0148031135d02560fd8d6d10ba082200fc1fb003e0c6a03bc8951c822272029c333042d007e29a801f09ce3ddc19e899a803f014429a801f1eee0d4c3a284e7066e03ac0688e5713561b4412d914f1329007e00f85351eee03ac4d5401f8a6a482c7bb899f105a07b44d0801f0aee255a00fc1fb08de007c6be40518006025452b8051000600a404a8a5880a30254028802900a6000c585834900ed014604a80510006294a073ca77111a2b7a028c30f012a) (ReplayFast.packedGroup 6 0x28940bc806c80970034013803d229e1b44025807928da13cc0ae806d06b20c7c7cb8973135e27dc099805480f30034013804b007a0864963831f229e1b4430194f51f2e03c44d7403d809600f44d38a59111a295201ec04b007901d683b89f6807b07ac10687010079012e025805182ba2e92025c5fd004e189400680510c061c6401f815d2626462c1ad8211043a034c10c8a95009606ec0608cd919ae08c466a405180a2062401e8701140e3e544f9406381ce046c072405f8312019c02dd1e713c501460d1895e804f009c1048051134e294c0858a5880a314d402880e914bd01462269167109e3e949f6820e804f009c1a1851f03fe05740288081007a17f43ca81bd02ae296c83b89f080af0bbc52a4027804e26a44ab826d0321009e0ae8d85004e477477b884f250e2e0a013c96b034a257a006c027138e015c02d8625004e27244ac818f132a04cc0bf8fbb2b0e2b2c8a3800d0f9a26ec4dc86d1163601b202dc05f00ae009c467895911a2270c4ca813300b6512c11d89c880b7018c02f802700ae05fc4ca895906864d3c28b805b285e030419a84c523da33fa02fc027138627044ca88ef12b1015e013805f138d003656595870006003402b81c680bf017c013807912b226d44ca813500ea26544688003001a3e544d982ef138a13dc83d4079804e55ea02fc18f004e26d402f89c280eb47cc4e4405f932a256406091e50fa220ac3de894f13723b4c4dd8445247647c44de805d08b2480c76a93b9219e489486e40598e6e06fc04181ca80af13dca8d957d009a4c8a013c0270006063a01ec9a7135a266483b89aa804f018c01e8075031e009c02b8059228e561c56588f50da201e40368bab12ae25cc4b281d712c5016602c805f05fe26ac13280c1187e02e467a405780ea063c013855304061c7427b91472b0e2b2c39e8add290a01e4124805710d64af4998870710d20024912858d09a607e404486af0d6a10840d780c7039e304202cc973038a25ba013c18f0aa601d401e8151004e01ec068871d09ee451c47a873d15ba04045e28059126e06c461f8dc72976062c158803682171d0c2e740d183e60bfc5318a5b13560d0409980c102aa1f4c53088ab212d01ee0c7807b00e902e6912924480f7009c2a98bc504061c7427b91470e7a2b7402c8937036205cc61f4075807a01d41758a0b11b62374504895f133606843a181331db205b402f912113fe497422f8c3f140e04fc03c4075807a02e403a800d05d6282c46e895f0342042c02f89ff0326051403d4075819614d401382eb1416257c50286711ade3ae403a812b13fe215405f89fb10fa3b5c06840f1921e2994505916d06623bdc9a9884f148e4bc49f88a2d028a07aa068cb6713f900f6312803c80b74d3c3a885270a4650bc392855715ae4c441a585d10baa016c34585670839020652a8a5b135623bc530403d831e00f40068ee50fc6020427b87190e7a41ec3f394d1036e528c044867b254d020617f81b2807b155c01380d109ee1c645f1873d1ede2f140db8937187e00f4a96808081a3034417f80f0831f057403140f1831e281a068c95f05da25ba031c1f70022000c03180f1138e26cc4e087452aee139c83b80d100da491c4e241f780c603c41aa834301f207da078c0f901e107ce17f896e81e303c41038063041a017c0f982ff03d507ce905938081e3081c106820b01e207ca105ca53134e2b1452c40f180be139c29a93eb109e3e94013820b01e2083e7cc89ae841b255c4b8896b04aa25ca105ca5f252226a2104c95712e225ac4b9896d0682518484b42078c4a018a101c2ff05ea27ca0ffc95712e2500c4b5416d941628143a1895f24be266c8078fba80c705b4031957a83ef27044e389c904aa2652078cf7714be0524060844d01e107ce4d68a65095a29720f5ca5514c206664d5825514c504362be81850219063e0cc818e80cf062403382e720ee28220f2c3130001078e9948994817302e44e040af802200240c580af1501076ea3e89ee838706ec29a8f77038507568f3899883a727dc7bb8998822b121c27985450dda4be42518413180e045208bc3130eaa01b4ac4848709e6151437692f90946104c08ac7770eea4a5c5a680491d7e147432f91af022e04520e3c05715250716994895682e32e1c531416d8006362a00dc18b0012000c277853d14fa054a006c01b001a05b40b89367016a195c11341c3935e27dc7ca8a0a837706d44cc41b98d6a2a4a0dac2e51335031e063826512ad06ce069896f1356030499941af81a633d472d80c715f1069e2739058831f09940c78df6834b25c48f38956834725bc173895c834309944af41939412282c83a8a06832305746c2418f90be2acc5588e111cca093c67a4189940627bc1738a54804f099c013418785f226ca0bfc9c912b226544e391f7138905f6769846b0cae14fc2de417b87de0b5a0b9c0831b8d05be53289ad243628220b5c2e714c505a65308a6529c226b20b3c9c9132a486c4da416194b6110451b415784da03042268cd9204a35fa0a9d28d04710546066884c829f43f449a414b8c3a08aa0a3c8f502ea121c27985290dea3f8439b804d1ec248cc7c48108825709e4095414588b604fa078d1b301e104fe7d48601080504e6094815d1a3504de1518d08826305cc0b680e48257156c22385dd0d55)) (q (ReplayFast.packedGroup 6 0x4008800300b654d418f805f03b5018e36886dd1649017e05481d505ca02a202dc0010022000c033805f133100fe01f806c80a30dbc2348a6e809b04846a54043806214d4021403189ce157c4278ef71f4a00c4a00820e807f00fc0204043935a2994a318a5c807f14c401f404180da14c44d68f7714c900fe0e994f7250900dea7e89ae806711744a440319f7a26a2015c99913de22044fb401f80b6266200dc01f0cb653fa002c1e50009004e2288afa801b180c79b914e8013039c076818d2139001e8218356800b001c002800d12e2006c0188ddb135a0c7c59987d10f7a002408f80132a96546452e8a9f14550026006801b006200144d680071bb60c7c59987cf0f8a1f342f3813312e206048008a2b15963b4c3038a3900121cdc03686d10765006e002800714c200ac4d68ddb0686006a018c051000d00ae002802780662982003c00700060014006897113ea009c1ab89ad063e05241728a092a96546452e94171455006e9948a64800f001452b801b000e00144b88a6513ea1d1c01389ad09ce0ce40a4915b026612b43e687cf14ba408c3e2920b017a47ba013c0051cd227d200dd56f000f094c002c00d004e000c002800709de14f40158181219e006c80380a115261ad40e0401ba19e23d40c084ef090e154c00d80091da60dcc8b080dd00624e3409d911e8063121c0738f5326c64584039813b271900ae0068027000a001c29e84ef090e000c2a983570056451caa5803f2afa013438e951915ba1cf40188b4d16f20acc24e8599295a3c6c02080090306076401b40418e3a154c87783c9039a10040208036806300ac013800709de001438e873d15ba0034a8c804d2afa00fcaa590cf00060d5c5b185bf26ce1664044800326ce2d8c38e853d09de121c2a990ef06ea192c1f381cd045607bc3158591006d00ae0138007219e00340018357000a55bc29e84ef090e154c0159007203a043422f807b2a022de49aa9191295a494a015c4ef0f0e14f461490cf090e000c2a98031030a060c0158b79290e3c0c03585531da62fbc031402b8306433c277848700563cec2c3858d0e421b1c567819d08ca010c2a98ed317de0734777403180060024018817b16c501ae757893504562ca40fc4063a27e4e340314043808611649b94063839a079a018c53d09de0024041913f033e07a2003c005004e000c006806b030200c431283572a9601f49a6811102fa001c96d81f9221d00c60068027000a01ac0c0800306ae0d0c03e810102a200c427b80811f821b9403180db25b652b403a86230c96443a03ac00d0302000c2a99361044e382475787530c5a347a031c00d004e000c002806b03020d5c03e80310dca04041a1815109ee02047e095190aa60b3c1429175014e05349c5806326c2089c93687530c5a14fc2968b7117462f12031c62300e900c60068181269a07f4018932f25b23b4c048401f8302039c03192db1b7e503c00f935926c1024688f936280fb039c0728dbf05a60b44167803b217d01ae0368005004e003403586252a9601f2035c005004e000c006956f06ae0c7c0948091228e13dca8c8add0e0e1b2403580a4812301b403ec7030252565c03e86dd0242356203ec999111a27ca002c027001a00140c0807d219e026c09180a10012051c04840a1a19e14f427781810006401c80e8a930d6a4c82048c123001a433c27784870302000c2a980091da60dcc0bd80911771026e29e84ef0302000c0838b631fc6002c0bd90d1020a2da2048c18126424e345f5936280fb00340028181004e000c1ab807d00264b641a687192402245c88f401380060d5c0c08107069a002c00987190142480203ec027000a00340c0811d2626026c96c9201223e00ec3028ed3001a0604055933b265e0422002c02700060d5c002807d069a0034abe853d007e13dc2a985fd0e322f8c8bb9541122e1cf497f809116c62d345394091a19e000c2df814b012101f6002802709ee02e4001812900fa01ac4cc89e30bbe27da05cc28d293a1b2c39c407d801a0014013800306ae0c7c38c8be32a82245ca4e807d014b02e44ae407d8252106410c826d03b901ee001802b16c615fc78b81b9260d0016013800306ae0d34013800d0bfa0014277853d219e01ec03e802b16c61e342bf85870b1a024456990070d664c1a048d0cf09de1a2c5f7845901133c5c004407b8a7a13bc24385fd000600342a98b791e5e48fca56852d00f604347728ad3200e54049aa83d080f7433c243855300f646649aa81ab08ca077cab081e701220e9a03dc53d09de121c00185531e762ee494d81190a5a18b41f483e700f500160138003001a031c77280d302521c0c036808912ba0014052938721d90296001860508e21b04940803904420292002c0030a7e195c894846b0d82152ca2c83c907d649a423e94a50009031e001870300da02244ae89f30daa2b8473340b9933227c40d489e681131c0c5a5806c808714f427784870006154c0158f3b0b1a1b1c99d804300f72a4411540098a7a13bc001807b0012054a041c4870006154c7a98fe116f24d548c894ad03f23d1493440818be22a9a03dc53d0006154c549814f047101e61b0835f076d01d6112864b24d9009e013801100ab05741ad404ba62a40a201ec07514c5009e013800d007a012c4d3896b13de076ca36920b09e6) (q (ReplayFast.packedGroup 6 0x28ec036884f0be63fec516401f801a03ac00681ed001a00142ac801f02ba35f41ad81f110ba0044246850c803f001c012802700bd0036002800c8013001c0048025004e007c02f82ff03c5007e0038009004e428400f8a62804f0094850807c803f001c85082ff1391006e9f689ae801b265c00390a113c23ddc298955113ad002600485590dbd0026003800d032a004417a8008801b065400890a128d601b4298800d004a00c2006c559024204e2003c007000a03640068a6104264c94532400d801a001406c801b264a001c4d684e714ca01047bb91b709e614cc427946d1472158c52e8051088e28aa00dc00501b2156402a400d800e00340368531280226b2006c007138e003417f8a60801b001c47a804e8013061c4e240078eaa001406c8000800b0134002801b004a001c52b8007003e0044026801b000a23ec47c80270c4a29644d3854f0e8600ac00688f5144a3264036824101923ef42758a3308c605243e683671f3a179c24a849707861b4408f92f71eca002426083cc8057001c02680270c4a1a32013c027009a001c50180c30036007c008800506b60604301802b16d1009e003804d14aa01341e08007800e006c00f8005004e03f418f8175004a242448589ad001a28ac5998ef7109e00e447a8036807300e400d8005000e00940b74039803e006c002802701fa0c7c0038025135a2ccc77b884f121624240068a2b02ea3d6401bc053007e01b2015c0390495003600d800508ea04fa003c5350036007c0088005004e03f418f80070c4a23d4905806d022202bc64c80371d7a0df43a18077109e21444298fa50bce20643e287850cda003402194fd15f226844cf8e5b0c4210ec03281d12005001e00f801101fa0c7c054802b000e00da015c01b003e0044002802706b6013401282eb2af60604326860303d219fc125400789ce001a013c02b000a006c01289ad02922984013862514ca1c3419c805a807f438421d8a38804f00ac002801b004a009a015c02b0c4a066483a86252b2200da015c01f00220d5c18f80a905de012a00fc01f009a27bc00f804d000a006c0128a57003e00ac026801b00ae00fca3e946d09e601b45f088331dee01348ad89a6807f00fc00f804d14b1015e00f804d294d00fe00f804d0c4a076a00fc0050036009401f89f50a6a00fc0e9803f0c4a007a01fc02b000a006c012803f00ae299402c8005003600944d6813302920ce48568a61229e51b436884f317be01b202cc0050036009401f825280af001400d8025007e1894a3c403f80ae006c015806328da13cc02c8005004a00fa031c1c300b318940da801b0056015c312914f2a6a0c7c3688535126202a202bc05720ee066202bc00500360094026862500cd00ae015804d13de013401582f5138100ae002801b004a00ac027c9c705ea27d2015c04f0a6a00ac0e94043932a3ddc4e4402b8056010c38e806301a9010e027816700860bd4035404f800a006c0268025009e55ec06580050056013400d8025009e55ec2648ab300b2176438c8fa90d0614d402b89e713d6019407d4057803600140268025009e0bd4abd402b80560136002803d82b203e2015c02b138227bc17b8a548057001400d8025009a05a401e819900ae00aa025d4fd135500ae025802a809b001400d8025009e0134abd4057866e5642026c04d13c60bdc503404d85c60bb44f9404393ee0b8c505401b8086013400d831300ea015c377910d1a0e2b6c0408357026228cc32d86490bb2269c0368a5311f60c7c5998ff90f9a1f3c7fe85e710321f1427c8a25014610f45459003023e01943c189c080af010c026801b14aa015c50190a10c9d015e021804d0036015a03ac043009a006c189835714a627bc18f89a716660b943ea8a03115a42847cc8a58809b2c64002401b80ea013400d89aa809b0134021807b214251ac88694ab0061006e00d807528c6296a026c04d1332010c00d807b2142020c03ed46b00fa01b2041c04d00ea518c57a40818df604c42a283131a0e4be4279865b06be533a03dc01b00f6010c0408083221a26844cd8533034d020e00d807b00ea010c0028a0714b6139c7bc88ab1fb20bac95a89c51b2a28da040c01b00f61dfc03a804302e244347bb8eed0a6627f203dc01b009a01aa00dc04d00f626644d7807500860c4c3a480f513561bbc6838adb22f2006c820407b80ea010c03d808129ba0c7c5998ef7109e4afc531910d1475020602182c90e920c7c07a806d1d7a47a4427407b809a010c03d831f16663bdc42792bf13ee146c4f4407b859227da03ac08100ea01ec002804309ca020c4d4911111563f6417f92b503c636544d040838102220403a4081866e01d203ec531006101d603a807d000a010c85089af14be2ccc77b884f257e3fec75e8a3b145a2b9c036407d808601d4850959080f7010c03a804d00f64ca44cc407ba14227da03ac07500f65384581407b85de282a03ac07500861d2407a806d05920c7c75e884f1dee0bbc599899a80eb0134a04406b93c6486c4cc405b82662d6c764404d852a010c189805b022e045409483130099016e02d82f900bf296ca3189aa80b7010c02d90a124e5016e021805b0a360be44d58a3702c250da02dc16b1415010e021805b0002000c5bd40438086016e00080112ade016c000801104a5016e00080112ade) (ReplayFast.packedGroup 6 0xcb43a1801a804f00a401388e111f600ae00388dd24362332014c02711f600a44664027801a2ddc487400d804e23ec458800d005604b4ac3845f11ce23ac21f8940804f01040218027117200a44594027808223840218875004d010e48780270ab2003c00b800d005601cc02085930b2e160455f94c5063e058c02294fd1165009e006812d06be009c907890a804f009c2479588804f15640078017001a00ac039835f008622ec46188bd12d2009c1b38121189a22dc48e93f51169010e475800f002e008400e8023001e005c006802b00e60d7c021806106ce3132021c00d11ce00ae096835f110500a6273832d28be2d6c45587850cda035c2038425017e35242b1400d8082003c00b88b1001a13dc27c81650095003602088b1001a047c47f804316da2364470802900560bec08988d0805722c4006811f11fe010c5b688d90b1e1604377890b00562bb447586610c66040a015c8b1001a23fc08f804316da2364377890b0042005c007801d00461b4444b802a809701cc022d38311cd010e458835f091e13ccabe88c5094a562401588eb0da221443198f8d0eb50036020800d11c20bec468402b91f624e490b400d825a1554007848906c2005c006805d00e613e43038079084a116447d893909ce157442987c5028604bc09a84d70e3a2372006c04102b604b41af800f0042007400b800d2afa13dc2b593b9024e008c47590e911cd003602088e111fe04b41af836111f624e490b88530f8a0ba446e802b11ce13e400683b88057003c01080612002304c0978a3d024d00a6020800f004200240148043024e00ac0b2804b008a343a026c0730116239a025c8b1001200a4007801700e24e2446840458042005c007801d0086008c09088d9002222c4020802b127223fc47d921710b61efc2268165001200a40a080f3013a23ac7f8807318310036228800c8057003c00e80b30012163c2c0802b0cca0112021c58f0b020d7c97c866300820024014957d118a05944958d82808301040218150808b22c447f936f11d5010e002800f003a02cc09683630b1e0d840fa900d019a108c358803c80831f8c09687190aaa1224010801d00821d24850814d201a404ca5793b48083007400281f1001e02cc2c785810cc600f201ac0050012005c010801d001e2d0c01a858f0b021f8c3318d9a807f07d401ec0050012003c2c0802f02ee00440cb4039800a036201bd46907f6115433140318b1e00740fa8024805f08041158008805704b41af83632a0900a6017827704ea22e2013c8bd12d222fc87a88ba804b08b43668008803f0a746b3401b969e516a006c607077900264cb83350012276400689df29fa265a006c00d003e006c00489d9000e27344cb81491146275c7ac89468037007c00489d9000e27344f0921b132d00260068029004a276c00f80092a122ef47b9915d21c6275c48d89d30cce2cb423083671d3a27548cb879d004e448c4f0400d805200944ed800913ba006c4ec8ac9177a00344c9925713a5006e4ee801b003d00a600f800902b2276400389cd23b2002400f815913b2001c4e68997243627841a7819b1eb2251c0184025803e002401289df00522764003809e805300f400440279592043c3378ba713ad007e00f89d9132e273c015802713b60ba417d89cd2a9626c2013cac9004e2d444e9402789ee1dec004401f939e002400f954f13ba033c0148997004e276c220844713a6274484a8ed7168e02fc3e593e913be3bdca3d884f1d7a275a013c9970052009c018d4fd13bd009e46980271d9e278404a94ab1eed00a64ea808709ce10bc21a89d113b6180401880291f7202644f040318012461c4ef40298e862d5c9f54027801217fc7718086803f273c2738563109e3bdc7ea89968013265c00f89d112b600244ec954525e1007e00f89dd12b613e4013884f1dee5522013c01f13ba00244ec802712b63adc75e803113a6275c226836f110a276a00fc0290012007a014c99712b600244ec8b7f006e273401489e109ca009c267916d008a276c77b8381109e314c98089d2806f00244ec80072a9d00a6386800913b21394013895b11a600a44e68007139e033c1938bd31f0e0b6c299844d13be274c04a89da805300244ec84e512b63de44558fd900520b544ed4029801227644ad930127d63af497889d313be275c89789d08013256c014800913b900a601b89e100522b243aa802712b643bc01c819b132e433c212845f13b62cb40e44039804e43bc27b8ac90eaa54e4070403795921d54013895b1dca276c01b89dd21de199c596826d1cc500de004895a8053256c1348028806343848b392f121923adc4eb89df13a22774a3d89d2804f27544ad802713b200c419489968063256c4ec843709ce158c4278ef7139e001c4e691e5132d009e01389e113aa256c06288d511a62b244cb80d30062273c66d819b00122774a258f59139a3e544e54031869e056c66d402793aa256c013899680570bf44ee40278cf24dac09989d91db21d0c564401f93b2059400dc00723ad00364eb800905fa273ca84895a8013265c7ef89cf0006475c9928ac923ee2782003c00d000e428400f89af029200244b9801b03da0cd412f80c1109e09649a980ef25e219b45238a3b287228b2004c0072142007c004802514be243c48689af00623ef429985311dee)))) (q (q (ReplayFast.packedGroup 5 0x5c458802111f614d4056801317a6243c436816500990086010800c803b242c009800d011a02fc533866d06c204b41b19377004e243c4669125065a22ac3e9945a802700bc470400d8b02007400680130b1e198447f890b11d618cc012400d80360034019812c804b009c00685890b0218249718ea8803b1604009858f0cc2006c006835f003a00ac00184ef16c62ee43c38eaf05760092015c5810026163c3308013005e0d7c007801d016a059447580df18f5004e00d812d002613bc5f74013801a006c0178543004e04b41af83630b12004c01a802b07f6195c22b845102ca4e8c0184035802600bc47d802709da04b42c783610b020fb433688e112164fac4278fa5224a243c629866311fe02c413580e2802700bc00d8543001a009c096835f0b121604768801320c618240b28031a5c63662017c035005e00142c785810cd24b5c47d801b06be000c48c8030806b00bc002801b001e007401580b32a1223ea017c0071702009a015c01b025a0d7c1b1858f0b02150c01b4027801a241a011cc0b0035008600d93c50259006e01080230006164c00685810036009a011c02b0043006c006800f0042007400b890b120e1b54011402b801a00ac00d85930b021bfc0568e88805723ec0028009005e00ac01a863511fd00d6002858f0b02006c01586630b2600342c0801b0dfe3ab449780111d0900ae01780050b02006c096800f0b1e00841b0801d002e00ac01a8c53016e19a45a1803c806b001c036890f262e2372015cb770056243a017c01b1215009e37f8e888037006c013800d001e008400e8017121e241c01188cd11f600bc00392a311b900be69088b1001a241c47085051f3e19b406b80ff080d006e013801b173a054200dc541001a24f400d402583f20092014c8e1001a24f2013c02711f600a40108017001e00740118ebd109e3bdc4668fd511c1009e2c08589025a3b9400680270c1200a447f890711c24b8c5754029928a0b2418f90a1001e008400e801700462374466958111f5009e2a090ca803704b422f900d214a2382006c027000a007400d858f0b02003433292d7007d0036013800500360034096835f0b1e16242c084570176035c34489110cc60ff407b8034804f006c006812d004e115c0148bd5027900a6470801b11fe09ac835402780360034096835f004e23ec014875511c223fc4759589088209ac72d8e5d06ce117447340298052006c47085810b1e198447f88eb121609ac83c402982be009e00d800d025a163c2c0800308c22f5405d80d70cc2438c07b90ab005d006e006812d16ee299c04684630cda02fc0138b7317aa2384466890f1216) (ReplayFast.packedGroup 4 0x181c0088005003e04a418492f90159007e00d8007003e00bc0ec8a691a1e342c1188d0c803b00e4a498d1a8037000c002815e8027006c0098008803700840198007002200143b68371005a4dd47eb85870e42006c003876d005a0dc408d8011004a04a427893a3003900e61788006804f001c0088026800f004400189ef000e004400b89e4800f0bf400889f3069e00ec01480ad0292001c4f8803d13ee17f47c985310a6627b44f486ed007100f68288f770882111c29889e913ce51ec4f64007807600440a4834f015a00a417e89f3000e00f47e689f6807b0034a4b914913d6025c4f4400780260034134826312ba26cc00394ed13d2118c04b89ea807700444cc4009815a00160028008800f001c00440398f02002201bd221001100d60fd92388067087c0044031843a0022017c211001100ae1148008805307ec067402780463c0400f4007800e01ba012c12502520124ab5402380460a841fb4023826e3462010c0390159007609282f5007607a454d80691541006e7aa8128802f0014004820501b1004e32a8008801b003446f82f111ad003e6b38d89053e367a006c00f001a00141028008801f00e4006c00511ee0022003c8cd0052003401188fb000e237400d8545125a243c9518026801b242c00e800d005e009c096800f06c6)) (q (ReplayFast.packedGroup 3 0x3a00cc49d09364a640074017802a0022006c00705e25282005c0170051002601c80050012285c00f801b002636646cd869f1b0900260058031005e0014349801f003606b43948013000e0044004946d09e601fc09480392926345468b8d0f1a1a318c68983df046a02140568ccf18261dbc3b3808f255a2aaa004c00500360044006800700121b843768ab912fe0d2414681291a220a646c3400b803e006c00881e900162a14013400b803e004c35c86c103c2006400580250cba53ec233845b016a25dc0154025803e0064005916103d2004ca7686b90d1e00da00fc01b000a007c40380ad000e0044361801c803f) (q (ReplayFast.packedGroup 2 0x4a400e40098036002400f84a300410026001815f000e0024251801700450026001815f1ace06b4279848f000e004400c8d9325f2005400980090126366c00783df1e6a31ea00fc00302be004470180470236362400f80350011007e003829b1b3d006e001815f004213cc00380110dda151497c929910d6) (ReplayFast.packedGroup 0 0x2002c002800d000e0044001815f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32270 : (runProg 6 (evenMask 217) (s32270,get4 s32270 0) p32270).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h28 h29 h30 h64 h76 h78 h79 h87 h88 h93 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32270 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3617,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1099,(R (R Z5132 u14 14) u78 78),Z1099,Z1099⟩,⟨Z1994,(R (R Z6730 u64 64) u128 128),Z1994,Z1994⟩,⟨Z2671,(R (R Z7560 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1255 29),(R Z5241 u79 79),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2100,Z6935,Z2100,Z2100⟩,⟨Z2819,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z390,(R (R Z4177 u14 14) u78 78),Z390,Z390⟩,⟨(R u29 Z1477 29),Z5759,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2301 45),Z7154,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z2994⟩,⟨⟨Z920,Z4806,Z920,Z920⟩,⟨Z1784,Z6296,Z1784,Z1784⟩,⟨(R u113 Z2509 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3672,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1140,(R (R Z5158 u14 14) u78 78),Z1140,Z1140⟩,⟨Z2047,(R Z6781 u88 88),Z2047,Z2047⟩,⟨(R u113 Z2713 113),(R Z7601 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z269 u14 14),Z3880,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u28 Z1321 28),Z5379,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2203,(R Z6974 u88 88),Z2203,Z2203⟩,⟨Z2856,(R (R Z7836 u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R u12 Z475 12),Z4280,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1573 29),Z5854,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2322 109),(R Z7193 u30 30),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3041 107)⟩,⟨⟨Z972,(R (R (R Z5065 u14 14) u78 78) u79 79),Z972,Z972⟩,⟨Z1863,Z6388,Z1863,Z1863⟩,⟨(R u49 Z2527 49),(R Z7399 u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3721,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1157 23),(R (R Z5174 u14 14) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2063,(R Z6849 u30 30),Z2063,Z2063⟩,⟨Z2762,(R Z7641 u88 88),Z2762,Z2762⟩⟩,⟨⟨(R u23 Z308 23),Z4036,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R Z1356 u92 92),Z5411,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2228 107),(R (R Z7021 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z4584,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u23 Z1592 23),Z6012,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u109 Z2358 109),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3105⟩,⟨⟨Z999,(R (R Z5083 u14 14) u78 78),Z999,Z999⟩,⟨Z1889,(R Z6484 u88 88),Z1889,Z1889⟩,⟨Z2575,(R Z7429 u88 88),Z2575,Z2575⟩,Z3432⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3774,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u23 Z1205 23),(R (R Z5190 u14 14) u78 78),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2084,(R (R Z6900 u64 64) u128 128),Z2084,Z2084⟩,⟨Z2781,(R Z7683 u88 88),Z2781,Z2781⟩⟩,⟨⟨Z359,(R (R Z4152 u14 14) u78 78),Z359,Z359⟩,⟨(R Z1411 u92 92),Z5594,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z7083 u88 88),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z2973⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R (R Z4758 u14 14) u78 78),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6120,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7302 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R Z3183 u30 30)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5101 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1964,Z6636,Z1964,Z1964⟩,⟨Z2650,Z7466,Z2650,Z2650⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1107,(R (R Z5136 u14 14) u78 78),Z1107,Z1107⟩,⟨Z2006,(R Z6736 u88 88),Z2006,Z2006⟩,⟨Z2675,(R (R Z7569 u30 30) u88 88),Z2675,Z2675⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,(R Z5252 u79 79),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6942,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R Z2835 u87 87),(R (R (R Z7796 u30 30) u64 64) u128 128),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4182 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u29 Z1488 29) u30 30),Z5773,(R (R u29 Z1488 29) u30 30),(R (R u29 Z1488 29) u30 30)⟩,⟨(R u45 Z2309 45),(R Z7173 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z2998⟩,⟨⟨Z924,Z4870,Z924,Z924⟩,⟨(R u107 Z1827 107),(R Z6316 u30 30),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2513 113),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3237⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3683,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1144 u88 88),(R (R Z5162 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2051,(R Z6794 u88 88),Z2051,Z2051⟩,⟨(R u113 Z2720 113),Z7608,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z273 u14 14),Z3884,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨Z1338,Z5385,Z1338,Z1338⟩,⟨(R u43 Z2212 43),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2864 u64 64),(R (R Z7845 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R (R Z508 u76 76) u78 78),Z4354,(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨(R u23 Z1580 23),Z5861,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u109 Z2326 109),(R Z7203 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3052⟩,⟨⟨Z986,(R (R (R Z5069 u14 14) u78 78) u79 79),Z986,Z986⟩,⟨Z1873,(R Z6416 u30 30),Z1873,Z1873⟩,⟨(R u49 Z2531 49),(R Z7411 u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1161 23),(R (R Z5178 u14 14) u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2067,(R (R Z6862 u64 64) u128 128),Z2067,Z2067⟩,⟨Z2769,(R (R Z7656 u30 30) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z322,(R (R (R Z4122 u14 14) u78 78) u79 79),Z322,Z322⟩,⟨(R u28 Z1361 28),Z5473,(R u28 Z1361 28),(R u28 Z1361 28)⟩,⟨(R u107 Z2234 107),Z7032,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4644,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1622 u79 79) u87 87) u93 93),(R Z6040 u16 16),(R (R (R Z1622 u79 79) u87 87) u93 93),(R (R (R Z1622 u79 79) u87 87) u93 93)⟩,⟨(R Z2381 u78 78),(R Z7263 u30 30),(R Z2381 u78 78),(R Z2381 u78 78)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u28 Z1003 28),(R (R Z5087 u14 14) u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u109 Z1924 109),(R Z6592 u30 30),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2603 113),(R Z7435 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3437⟩⟩,⟨⟨⟨Z173,Z3800,Z173,Z173⟩,⟨(R u23 Z1209 23),(R Z5200 u79 79),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2088,(R Z6908 u30 30),Z2088,Z2088⟩,⟨Z2785,(R Z7702 u30 30),Z2785,Z2785⟩⟩,⟨⟨Z369,(R (R Z4158 u14 14) u78 78),Z369,Z369⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5632,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u43 Z2250 43),Z7101,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2979⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4762 u14 14) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z6144,Z1754,Z1754⟩,⟨(R Z2482 u128 128),(R Z7307 u16 16),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3193⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5119 u14 14) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1975,(R (R Z6669 u64 64) u128 128),Z1975,Z1975⟩,⟨Z2659,(R (R Z7485 u64 64) u128 128),Z2659,Z2659⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1126,(R (R Z5150 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2021,(R (R Z6747 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2679,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1305 u93 93),(R Z5292 u79 79),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2173,Z6956,Z2173,Z2173⟩,⟨(R Z2839 u87 87),(R (R Z7814 u64 64) u128 128),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4196 u79 79),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1558,Z5785,Z1558,Z1558⟩,⟨(R u109 Z2313 109),(R Z7180 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u43 Z3011 43)⟩,⟨⟨Z931,Z4888,Z931,Z931⟩,⟨Z1849,Z6340,Z1849,Z1849⟩,⟨(R u113 Z2517 113),(R Z7379 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3694,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1149 23),(R (R Z5166 u14 14) u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2055,Z6807,Z2055,Z2055⟩,⟨Z2734,(R (R Z7622 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨Z289,(R (R Z3980 u14 14) u78 78),Z289,Z289⟩,⟨Z1342,Z5394,Z1342,Z1342⟩,⟨(R u43 Z2218 43),(R Z7007 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z2869⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4460,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u29 Z1584 29),Z5956,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2330 45),(R Z7215 u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3080⟩,⟨⟨(R u28 Z991 28),(R (R Z5073 u14 14) u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1879,(R (R Z6448 u64 64) u128 128),Z1879,Z1879⟩,⟨(R u113 Z2551 113),Z7419,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3759,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1166 23),(R (R Z5182 u14 14) u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2076,(R (R Z6877 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2773,(R Z7662 u88 88),Z2773,Z2773⟩⟩,⟨⟨(R Z349 u87 87),(R (R Z4128 u14 14) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1398,Z5481,Z1398,Z1398⟩,⟨(R u107 Z2238 107),(R Z7041 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2946⟩,⟨⟨(R Z747 u16 16),Z4716,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z6068 u30 30),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z7271 u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u28 Z1007 28),(R (R Z5093 u14 14) u78 78),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1939,(R (R (R Z6600 u30 30) u64 64) u128 128),Z1939,Z1939⟩,⟨(R u113 Z2614 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3464⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3816,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1213,(R Z5206 u79 79),Z1213,Z1213⟩,⟨Z2092,(R Z6917 u16 16),Z2092,Z2092⟩,⟨(R u23 Z2796 23),Z7708,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4165 u14 14) u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5642,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u107 Z2270 107),(R Z7111 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2986⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4766 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,(R (R Z6166 u64 64) u128 128),Z1771,Z1771⟩,⟨(R Z2486 u128 128),(R (R Z7323 u16 16) u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3204⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R (R Z5123 u14 14) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1982,(R (R Z6712 u64 64) u128 128),Z1982,Z1982⟩,⟨Z2663,(R (R Z7503 u30 30) u88 88),Z2663,Z2663⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3654,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1130,(R (R Z5154 u14 14) u78 78),Z1130,Z1130⟩,⟨Z2041,(R (R Z6770 u16 16) u30 30),Z2041,Z2041⟩,⟨(R u49 Z2686 49),(R (R Z7587 u64 64) u128 128),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z244,Z3875,Z244,Z244⟩,⟨(R u28 Z1310 28),(R Z5303 u79 79),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨Z2178,Z6967,Z2178,Z2178⟩,⟨Z2844,(R (R Z7822 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z437 65),(R Z4236 u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5806,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2317 109),(R Z7186 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u23 Z941 23),(R (R (R Z5060 u14 14) u78 78) u79 79),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨Z1858,Z6352,Z1858,Z1858⟩,⟨(R u113 Z2521 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1153 23),(R (R Z5170 u14 14) u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2059,(R Z6821 u88 88),Z2059,Z2059⟩,⟨Z2754,(R (R Z7634 u30 30) u88 88),Z2754,Z2754⟩⟩,⟨⟨(R Z297 u78 78),Z4012,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1352,Z5400,Z1352,Z1352⟩,⟨(R u43 Z2224 43),Z7014,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u107 Z554 107),Z4560,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u29 Z1588 29),Z5980,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2335 45),(R (R Z7229 u30 30) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z995,(R (R Z5079 u14 14) u78 78),Z995,Z995⟩,⟨Z1885,(R Z6466 u88 88),Z1885,Z1885⟩,⟨(R u113 Z2555 113),(R (R Z7425 u30 30) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1172 23),(R (R Z5186 u14 14) u78 78),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2080,(R Z6892 u30 30),Z2080,Z2080⟩,⟨Z2777,(R Z7667 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z353,(R (R Z4140 u14 14) u78 78),Z353,Z353⟩,⟨(R Z1407 u92 92),Z5490,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2242,(R (R Z7056 u16 16) u88 88),Z2242,Z2242⟩,Z2962⟩,⟨⟨Z823,(R (R Z4752 u14 14) u78 78),Z823,Z823⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),Z6094,(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨Z2435,(R (R Z7292 u64 64) u128 128),Z2435,Z2435⟩,(R Z3179 u64 64)⟩,⟨⟨Z1019,(R (R Z5097 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1955,Z6620,Z1955,Z1955⟩,⟨Z2628,(R Z7458 u30 30),Z2628,Z2628⟩,Z3489⟩⟩,⟨⟨⟨(R Z192 u76 76),Z3827,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1220,(R Z5221 u79 79),Z1220,Z1220⟩,⟨Z2096,(R Z6928 u16 16),Z2096,Z2096⟩,⟨(R u23 Z2807 23),(R (R Z7729 u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z383,(R (R Z4170 u14 14) u78 78),Z383,Z383⟩,⟨(R u28 (R u12 Z1429 12) 28),Z5687,(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u107 Z2276 107),Z7121,(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z2990⟩,⟨⟨Z904,Z4792,Z904,Z904⟩,⟨Z1779,(R (R Z6248 u16 16) u88 88),Z1779,Z1779⟩,⟨(R u49 Z2505 49),(R Z7328 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R Z5128 u14 14) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1990,(R Z6719 u88 88),Z1990,Z1990⟩,⟨Z2667,(R Z7532 u30 30),Z2667,Z2667⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3618,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1101,(R (R Z5133 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1995,(R Z6732 u16 16),Z1995,Z1995⟩,⟨Z2672,Z7561,Z2672,Z2672⟩⟩,⟨⟨(R u1 Z205 1),Z3842,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1278,(R Z5242 u79 79),Z1278,Z1278⟩,⟨Z2101,(R Z6937 u30 30),Z2101,Z2101⟩,⟨Z2821,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z392,(R (R Z4178 u14 14) u78 78),Z392,Z392⟩,⟨(R u29 Z1478 29),Z5760,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2306 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2995⟩,⟨⟨Z921,Z4865,Z921,Z921⟩,⟨(R u43 Z1789 43),Z6300,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2510 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3675,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1141,(R (R Z5159 u14 14) u78 78),Z1141,Z1141⟩,⟨Z2048,Z6785,Z2048,Z2048⟩,⟨(R u113 Z2714 113),(R Z7602 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z270,Z3881,Z270,Z270⟩,⟨(R u28 Z1322 28),Z5382,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2204,(R Z6976 u88 88),Z2204,Z2204⟩,⟨Z2859,(R (R Z7839 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z505,Z4296,Z505,Z505⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5856,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2323 109),Z7194,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5066 u14 14) u78 78) u79 79),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1866,(R (R Z6398 u64 64) u128 128),Z1866,Z1866⟩,⟨(R u49 Z2528 49),(R Z7402 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1158 23),(R (R Z5175 u14 14) u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2064,(R Z6850 u30 30),Z2064,Z2064⟩,⟨Z2763,(R (R (R Z7642 u64 64) u88 88) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z309,Z4044,Z309,Z309⟩,⟨(R Z1357 u92 92),Z5416,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2229 107),Z7023,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u49 Z2902 49)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4600,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1605,Z6020,Z1605,Z1605⟩,⟨(R u109 Z2360 109),Z7240,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u28 Z1000 28),(R (R Z5084 u14 14) u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1890,(R Z6486 u88 88),Z1890,Z1890⟩,⟨(R u49 Z2576 49),(R Z7430 u88 88),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3433⟩⟩,⟨⟨⟨Z160,Z3794,Z160,Z160⟩,⟨(R u23 Z1206 23),(R (R Z5191 u14 14) u78 78),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2085,(R Z6901 u16 16),Z2085,Z2085⟩,⟨Z2782,(R (R (R Z7684 u64 64) u88 88) u128 128),Z2782,Z2782⟩⟩,⟨⟨Z363,(R (R Z4154 u14 14) u78 78),Z363,Z363⟩,⟨(R u28 Z1415 28),Z5614,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u43 Z2247 43),Z7091,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2975⟩,⟨⟨(R (R Z828 u76 76) u79 79),(R (R Z4759 u14 14) u78 78),(R (R Z828 u76 76) u79 79),(R (R Z828 u76 76) u79 79)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6124 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7303 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z1038 u88 88),(R (R Z5115 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1965,Z6644,Z1965,Z1965⟩,⟨Z2651,(R (R Z7467 u64 64) u128 128),Z2651,Z2651⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1108,(R (R Z5137 u14 14) u78 78),Z1108,Z1108⟩,⟨Z2017,Z6737,Z2017,Z2017⟩,⟨Z2676,(R Z7570 u88 88),Z2676,Z2676⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1301 u93 93),(R Z5257 u79 79),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6944,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2836 u87 87),Z7804,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4184 u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R u29 Z1489 29) u30 30),Z5782,(R (R u29 Z1489 29) u30 30),(R (R u29 Z1489 29) u30 30)⟩,⟨(R u45 Z2310 45),(R Z7174 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z2999⟩,⟨⟨Z926,Z4872,Z926,Z926⟩,⟨(R u107 Z1828 107),Z6318,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2514 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3255⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3684,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1145 u88 88),(R (R Z5163 u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2052,(R Z6797 u30 30),Z2052,Z2052⟩,⟨(R u113 Z2725 113),Z7610,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z276,Z3885,Z276,Z276⟩,⟨Z1339,Z5390,Z1339,Z1339⟩,⟨(R u43 Z2213 43),Z6984,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2865 u64 64),(R (R Z7847 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z510 u78 78),Z4356,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u23 Z1581 23),Z5862,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u109 Z2327 109),Z7208,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u28 Z3061 28)⟩,⟨⟨(R Z988 u87 87),(R (R (R Z5070 u14 14) u78 78) u79 79),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1875,Z6420,Z1875,Z1875⟩,⟨(R u49 Z2532 49),Z7412,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1162 23),(R (R Z5179 u14 14) u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2068,Z6863,Z2068,Z2068⟩,⟨Z2770,(R (R Z7658 u30 30) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z330,(R (R (R Z4123 u14 14) u78 78) u79 79),Z330,Z330⟩,⟨(R u28 Z1362 28),Z5474,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2235 107),(R (R Z7033 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4680,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1623 u79 79) u87 87),Z6048,(R (R Z1623 u79 79) u87 87),(R (R Z1623 u79 79) u87 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u28 Z1004 28),(R (R Z5089 u14 14) u78 78),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u109 Z1925 109),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2604 113),Z7436,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3460⟩⟩,⟨⟨⟨Z179,Z3810,Z179,Z179⟩,⟨(R u23 Z1210 23),(R Z5201 u79 79),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2089,Z6909,Z2089,Z2089⟩,⟨Z2786,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2786,Z2786⟩⟩,⟨⟨Z372,(R (R Z4160 u14 14) u78 78),Z372,Z372⟩,⟨(R u28 (R u12 Z1421 12) 28),Z5637,(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z7107 u88 88),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z2983⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4763 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z6148,Z1755,Z1755⟩,⟨Z2483,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2483,Z2483⟩,Z3201⟩,⟨⟨Z1042,(R (R Z5120 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1976,Z6692,Z1976,Z1976⟩,⟨Z2660,(R (R Z7488 u64 64) u128 128),Z2660,Z2660⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1127,(R (R Z5151 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2022,(R Z6748 u16 16),Z2022,Z2022⟩,⟨Z2680,(R Z7579 u30 30),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1306 u93 93),(R Z5299 u79 79),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2175,(R Z6959 u88 88),Z2175,Z2175⟩,⟨Z2840,(R (R Z7817 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z414 1),(R Z4204 u79 79),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1560,Z5786,Z1560,Z1560⟩,⟨(R u109 Z2314 109),(R Z7181 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u43 Z3016 43)⟩,⟨⟨Z932,Z4892,Z932,Z932⟩,⟨Z1850,Z6342,Z1850,Z1850⟩,⟨(R u113 Z2518 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3707,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u23 Z1150 23),(R (R Z5167 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2056,(R Z6809 u30 30),Z2056,Z2056⟩,⟨Z2748,Z7628,Z2748,Z2748⟩⟩,⟨⟨(R Z294 u78 78),(R Z3984 u79 79),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1343,Z5396,Z1343,Z1343⟩,⟨(R u43 Z2221 43),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2872⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4464,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R u29 Z1585 29),Z5960,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2331 45),Z7219,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3092⟩,⟨⟨Z992,(R (R Z5075 u14 14) u78 78),Z992,Z992⟩,⟨Z1880,(R (R Z6460 u30 30) u88 88),Z1880,Z1880⟩,⟨(R u113 Z2552 113),Z7421,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3760,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1167 23),(R (R Z5183 u14 14) u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2077,(R (R Z6880 u64 64) u128 128),Z2077,Z2077⟩,⟨Z2774,(R Z7663 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R (R Z350 u79 79) u87 87),(R (R Z4130 u14 14) u78 78),(R (R Z350 u79 79) u87 87),(R (R Z350 u79 79) u87 87)⟩,⟨Z1399,Z5483,Z1399,Z1399⟩,⟨(R u107 Z2239 107),Z7050,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2952⟩,⟨⟨(R Z748 u16 16),Z4724,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1654,Z6070,Z1654,Z1654⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7272,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R Z3153 u93 93)⟩,⟨⟨Z1008,(R (R Z5094 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1943,Z6604,Z1943,Z1943⟩,⟨(R u113 Z2616 113),(R Z7455 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3465⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3817,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1215,(R Z5207 u79 79),Z1215,Z1215⟩,⟨Z2093,(R Z6919 u16 16),Z2093,Z2093⟩,⟨(R u23 Z2797 23),Z7710,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4166 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u28 Z1426 28),Z5644,(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u107 Z2271 107),(R Z7114 u88 88),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z2987⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4767 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,(R (R Z6168 u64 64) u128 128),Z1774,Z1774⟩,⟨(R u49 Z2490 49),(R Z7325 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R Z3205 u128 128)⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R (R Z5124 u14 14) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1985,Z6714,Z1985,Z1985⟩,⟨Z2664,(R Z7504 u88 88),Z2664,Z2664⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3656,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1131,(R (R Z5155 u14 14) u78 78),Z1131,Z1131⟩,⟨Z2043,(R Z6775 u16 16),Z2043,Z2043⟩,⟨(R u49 Z2688 49),(R Z7598 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z247,Z3876,Z247,Z247⟩,⟨(R u28 Z1311 28),Z5342,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨Z2199,Z6969,Z2199,Z2199⟩,⟨Z2847,(R (R Z7826 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z440 65),(R Z4240 u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5828,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2319 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3033 107)⟩,⟨⟨Z960,(R (R (R Z5061 u14 14) u78 78) u79 79),Z960,Z960⟩,⟨Z1859,(R Z6356 u88 88),Z1859,Z1859⟩,⟨(R u49 Z2523 49),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1154 23),(R (R Z5171 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2060,(R Z6822 u88 88),Z2060,Z2060⟩,⟨Z2756,(R Z7635 u88 88),Z2756,Z2756⟩⟩,⟨⟨(R Z298 u78 78),Z4016,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1353,Z5402,Z1353,Z1353⟩,⟨(R u43 Z2225 43),(R (R Z7015 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R Z2889 u88 88)⟩,⟨⟨(R u107 Z558 107),Z4568,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u23 Z1589 23),(R Z5984 u88 88),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u45 Z2337 45),(R Z7230 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3102 u92 92)⟩,⟨⟨Z996,(R (R Z5080 u14 14) u78 78),Z996,Z996⟩,⟨Z1886,(R Z6468 u88 88),Z1886,Z1886⟩,⟨(R u113 Z2556 113),(R Z7426 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1202 23),(R (R Z5187 u14 14) u78 78),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2081,Z6893,Z2081,Z2081⟩,⟨Z2778,(R (R (R Z7672 u64 64) u88 88) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z354,(R (R Z4142 u14 14) u78 78),Z354,Z354⟩,⟨(R Z1408 u92 92),Z5494,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2243 43),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2963⟩,⟨⟨(R (R (R Z824 u76 76) u78 78) u79 79),(R (R Z4753 u14 14) u78 78),(R (R (R Z824 u76 76) u78 78) u79 79),(R (R (R Z824 u76 76) u78 78) u79 79)⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R Z6100 u64 64) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R Z2456 u64 64),(R Z7294 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z1025,(R (R Z5098 u14 14) u78 78),Z1025,Z1025⟩,⟨Z1956,(R (R Z6626 u64 64) u128 128),Z1956,Z1956⟩,⟨Z2645,(R Z7459 u30 30),Z2645,Z2645⟩,Z3491⟩⟩,⟨⟨⟨(R Z193 u76 76),Z3828,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1221,(R Z5235 u79 79),Z1221,Z1221⟩,⟨Z2097,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2097,Z2097⟩,⟨Z2815,(R (R Z7732 u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨Z384,(R (R Z4172 u14 14) u78 78),Z384,Z384⟩,⟨(R u28 (R u12 Z1430 12) 28),Z5695,(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R Z2294 u76 76),(R Z7139 u30 30),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z2991⟩,⟨⟨Z905,Z4793,Z905,Z905⟩,⟨Z1780,(R Z6264 u16 16),Z1780,Z1780⟩,⟨(R u113 Z2506 113),(R Z7330 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3209⟩,⟨⟨Z1095,(R (R Z5129 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1991,(R Z6722 u30 30),Z1991,Z1991⟩,⟨Z2668,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2668,Z2668⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1102,(R (R Z5134 u14 14) u78 78),Z1102,Z1102⟩,⟨Z1996,Z6734,Z1996,Z1996⟩,⟨Z2673,(R (R Z7563 u64 64) u128 128),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z207 1),Z3847,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1283,(R Z5244 u79 79),Z1283,Z1283⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6938,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2827,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z394,(R (R Z4179 u14 14) u78 78),Z394,Z394⟩,⟨(R u29 Z1479 29),Z5771,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u45 Z2307 45),Z7167,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z2996⟩,⟨⟨Z922,Z4866,Z922,Z922⟩,⟨(R u107 Z1815 107),(R Z6304 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2511 113),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨Z35,Z3677,Z35,Z35⟩,⟨(R Z1142 u88 88),(R (R Z5160 u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2049,Z6788,Z2049,Z2049⟩,⟨(R u113 Z2718 113),(R Z7603 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z271 u14 14),Z3882,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u28 Z1323 28),Z5383,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2205,(R Z6978 u88 88),Z2205,Z2205⟩,⟨(R Z2861 u64 64),(R (R Z7841 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4318,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1575 29),Z5857,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2324 109),Z7200,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5067 u14 14) u78 78) u79 79),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1867,(R (R Z6400 u64 64) u128 128),Z1867,Z1867⟩,⟨(R u49 Z2529 49),Z7406,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1159 23),(R (R Z5176 u14 14) u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2065,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2065,Z2065⟩,⟨Z2764,(R (R Z7654 u30 30) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u23 Z310 23),Z4048,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R Z1359 u92 92),Z5417,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2230 107),(R (R Z7026 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u113 Z2921 113)⟩,⟨⟨Z618,Z4604,Z618,Z618⟩,⟨(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R Z6026 u64 64) u128 128),(R (R (R Z1619 u79 79) u87 87) u93 93),(R (R (R Z1619 u79 79) u87 87) u93 93)⟩,⟨(R u109 Z2361 109),Z7246,(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z1001,(R (R Z5085 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u45 Z1892 45),(R (R (R Z6490 u64 64) u88 88) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),(R Z7432 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3795,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u23 Z1207 23),(R (R Z5192 u14 14) u78 78),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2086,Z6902,Z2086,Z2086⟩,⟨Z2783,(R (R (R Z7686 u64 64) u88 88) u128 128),Z2783,Z2783⟩⟩,⟨⟨Z365,(R (R Z4155 u14 14) u78 78),Z365,Z365⟩,⟨(R u28 (R u12 Z1416 12) 28),Z5620,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u43 Z2248 43),(R Z7098 u30 30),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2976⟩,⟨⟨(R (R Z829 u76 76) u78 78),(R (R Z4760 u14 14) u78 78),(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1731,(R Z6136 u30 30),Z1731,Z1731⟩,⟨Z2476,(R Z7305 u16 16),Z2476,Z2476⟩,Z3189⟩,⟨⟨(R Z1039 u92 92),(R (R Z5117 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1967,Z6656,Z1967,Z1967⟩,⟨Z2653,(R (R Z7482 u64 64) u128 128),Z2653,Z2653⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1111,(R (R Z5148 u14 14) u78 78),Z1111,Z1111⟩,⟨Z2018,(R Z6739 u30 30),Z2018,Z2018⟩,⟨Z2677,(R Z7574 u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z227 65),Z3861,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1302 u93 93),(R Z5276 u79 79),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6945 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2837 u87 87),(R (R Z7807 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4186 u14 14) u78 78),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R u29 Z1490 29) u30 30),Z5783,(R (R u29 Z1490 29) u30 30),(R (R u29 Z1490 29) u30 30)⟩,⟨(R u45 Z2311 45),(R Z7175 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u43 Z3005 43)⟩,⟨⟨Z927,Z4874,Z927,Z927⟩,⟨Z1833,Z6320,Z1833,Z1833⟩,⟨(R u113 Z2515 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3686,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1146,(R (R Z5164 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2053,Z6800,Z2053,Z2053⟩,⟨(R u113 Z2726 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z277,Z3886,Z277,Z277⟩,⟨Z1340,Z5392,Z1340,Z1340⟩,⟨(R u43 Z2214 43),(R Z7003 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2866 u64 64),(R (R Z7851 u64 64) u128 128),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z4364,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨Z1582,Z5864,Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z7211,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u28 Z3067 28)⟩,⟨⟨Z989,(R (R (R Z5071 u14 14) u78 78) u79 79),Z989,Z989⟩,⟨Z1876,Z6440,Z1876,Z1876⟩,⟨(R u113 Z2549 113),(R Z7414 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3756,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1163 23),(R (R Z5180 u14 14) u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2069,(R (R Z6868 u64 64) u128 128),Z2069,Z2069⟩,⟨Z2771,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R Z347 u79 79) u87 87),(R (R (R Z4124 u14 14) u78 78) u79 79),(R (R Z347 u79 79) u87 87),(R (R Z347 u79 79) u87 87)⟩,⟨(R u28 Z1365 28),Z5475,(R u28 Z1365 28),(R u28 Z1365 28)⟩,⟨(R u107 Z2236 107),(R (R Z7036 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R (R Z665 u78 78) u79 79) u93 93),Z4684,(R (R (R Z665 u78 78) u79 79) u93 93),(R (R (R Z665 u78 78) u79 79) u93 93)⟩,⟨(R (R (R Z1624 u79 79) u87 87) u93 93),Z6052,(R (R (R Z1624 u79 79) u87 87) u93 93),(R (R (R Z1624 u79 79) u87 87) u93 93)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7268,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z1005,(R (R Z5090 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u109 Z1930 109),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2605 113),Z7440,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3462⟩⟩,⟨⟨⟨Z180,Z3811,Z180,Z180⟩,⟨(R u23 Z1211 23),(R Z5203 u79 79),(R u23 Z1211 23),(R u23 Z1211 23)⟩,⟨Z2090,Z6910,Z2090,Z2090⟩,⟨Z2787,Z7705,Z2787,Z2787⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4162 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1422 28),Z5639,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z7109 u30 30) u88 88),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,Z2984⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4764 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z6156,Z1756,Z1756⟩,⟨(R Z2484 u128 128),(R (R Z7320 u16 16) u88 88),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3202⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R (R Z5121 u14 14) u78 78),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1979,(R (R Z6700 u64 64) u128 128),Z1979,Z1979⟩,⟨Z2661,(R Z7492 u30 30),Z2661,Z2661⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3652,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1128,(R (R Z5152 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2032,(R Z6766 u16 16),Z2032,Z2032⟩,⟨Z2681,Z7580,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1307,(R Z5300 u79 79),Z1307,Z1307⟩,⟨Z2176,(R Z6962 u30 30),Z2176,Z2176⟩,⟨Z2841,Z7818,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z423 1),(R Z4216 u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1563,Z5787,Z1563,Z1563⟩,⟨(R u109 Z2315 109),(R Z7183 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u43 Z3018 43)⟩,⟨⟨Z933,(R (R (R Z5057 u14 14) u78 78) u79 79),Z933,Z933⟩,⟨Z1853,(R (R Z6346 u64 64) u128 128),Z1853,Z1853⟩,⟨(R u113 Z2519 113),(R Z7383 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3263⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u23 Z1151 23),(R (R Z5168 u14 14) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2057,Z6812,Z2057,Z2057⟩,⟨Z2749,(R (R Z7629 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨(R Z295 u78 78),Z3988,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1350,Z5398,Z1350,Z1350⟩,⟨(R u43 Z2222 43),Z7009,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2878⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4496,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5972,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 Z2332 45),Z7223,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3099 u128 128)⟩,⟨⟨Z993,(R (R Z5076 u14 14) u78 78),Z993,Z993⟩,⟨Z1882,(R Z6462 u88 88),Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R (R Z7422 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3761,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1168 23),(R (R Z5184 u14 14) u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2078,(R Z6885 u16 16),Z2078,Z2078⟩,⟨Z2775,(R Z7665 u88 88),Z2775,Z2775⟩⟩,⟨⟨(R (R Z351 u79 79) u87 87),(R (R Z4132 u14 14) u78 78),(R (R Z351 u79 79) u87 87),(R (R Z351 u79 79) u87 87)⟩,⟨Z1403,Z5488,Z1403,Z1403⟩,⟨(R u107 Z2240 107),(R Z7054 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2958⟩,⟨⟨(R Z749 u16 16),Z4732,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1672 u88 88) u92 92),Z6072,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7277 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3158⟩,⟨⟨(R u28 Z1009 28),(R (R Z5095 u14 14) u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1946,Z6608,Z1946,Z1946⟩,⟨(R u113 Z2617 113),(R Z7456 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3467⟩⟩,⟨⟨⟨Z190,Z3823,Z190,Z190⟩,⟨Z1216,(R Z5216 u79 79),Z1216,Z1216⟩,⟨Z2094,(R (R Z6920 u16 16) u88 88),Z2094,Z2094⟩,⟨(R u23 Z2802 23),(R (R Z7711 u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨Z380,(R (R Z4167 u14 14) u78 78),Z380,Z380⟩,⟨(R u28 (R u12 Z1427 12) 28),Z5647,(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u107 Z2273 107),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2988⟩,⟨⟨Z883,(R Z4768 u79 79),Z883,Z883⟩,⟨Z1775,(R Z6240 u16 16),Z1775,Z1775⟩,⟨(R u49 Z2495 49),(R Z7326 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z1091 u87 87),(R (R Z5125 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1988,(R Z6715 u16 16),Z1988,Z1988⟩,⟨Z2665,(R Z7507 u88 88),Z2665,Z2665⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3658,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1138,(R (R Z5156 u14 14) u78 78),Z1138,Z1138⟩,⟨Z2044,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2044,Z2044⟩,⟨(R u113 Z2708 113),(R Z7599 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z263,Z3878,Z263,Z263⟩,⟨Z1315,Z5347,Z1315,Z1315⟩,⟨Z2201,(R (R Z6970 u64 64) u128 128),Z2201,Z2201⟩,⟨Z2850,(R (R Z7829 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z449 65),(R Z4248 u79 79),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5839,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2320 109),Z7189,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3035 107)⟩,⟨⟨Z970,(R (R (R Z5063 u14 14) u78 78) u79 79),Z970,Z970⟩,⟨Z1861,(R Z6368 u30 30),Z1861,Z1861⟩,⟨(R u49 Z2525 49),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 Z1155 23),(R (R Z5172 u14 14) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2061,(R Z6824 u88 88),Z2061,Z2061⟩,⟨Z2757,(R Z7636 u88 88),Z2757,Z2757⟩⟩,⟨⟨(R Z299 u78 78),Z4020,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1354 u92 92),Z5408,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2226 107),Z7016,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4572,(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨(R u23 Z1590 23),(R Z5996 u30 30),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2356 109),(R Z7234 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨(R u28 Z997 28),(R (R Z5081 u14 14) u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1887,(R Z6472 u88 88),Z1887,Z1887⟩,⟨(R u113 Z2557 113),(R Z7427 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3395⟩⟩,⟨⟨⟨Z141,Z3765,Z141,Z141⟩,⟨(R u23 Z1203 23),(R (R Z5188 u14 14) u78 78),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2082,Z6894,Z2082,Z2082⟩,⟨Z2779,(R (R (R Z7677 u64 64) u88 88) u128 128),Z2779,Z2779⟩⟩,⟨⟨Z356,(R (R Z4144 u14 14) u78 78),Z356,Z356⟩,⟨(R Z1409 u92 92),Z5496,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2244 43),Z7069,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2965⟩,⟨⟨(R (R (R Z825 u76 76) u78 78) u79 79),(R (R Z4755 u14 14) u78 78),(R (R (R Z825 u76 76) u78 78) u79 79),(R (R (R Z825 u76 76) u78 78) u79 79)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6108 u16 16),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),(R (R Z7295 u16 16) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z1031,(R (R Z5099 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1959,(R (R Z6628 u64 64) u128 128),Z1959,Z1959⟩,⟨Z2647,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2647,Z2647⟩,Z3495⟩⟩,⟨⟨⟨Z194,Z3829,Z194,Z194⟩,⟨Z1227,(R Z5239 u79 79),Z1227,Z1227⟩,⟨Z2098,Z6933,Z2098,Z2098⟩,⟨Z2816,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z386,(R (R Z4174 u14 14) u78 78),Z386,Z386⟩,⟨(R u28 (R u12 Z1432 12) 28),Z5697,(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u45 Z2299 45),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z2992⟩,⟨⟨Z906,Z4794,Z906,Z906⟩,⟨Z1781,(R Z6284 u16 16),Z1781,Z1781⟩,⟨(R u113 Z2507 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3210 u128 128)⟩,⟨⟨Z1096,(R (R Z5130 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1992,Z6723,Z1992,Z1992⟩,⟨Z2669,(R (R Z7545 u64 64) u128 128),Z2669,Z2669⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1105,(R (R Z5135 u14 14) u78 78),Z1105,Z1105⟩,⟨Z1997,Z6735,Z1997,Z1997⟩,⟨Z2674,(R Z7567 u88 88),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1284,(R Z5248 u79 79),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6940,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2830,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨Z397,(R (R Z4180 u14 14) u78 78),Z397,Z397⟩,⟨(R (R u29 Z1487 29) u30 30),Z5772,(R (R u29 Z1487 29) u30 30),(R (R u29 Z1487 29) u30 30)⟩,⟨(R u45 Z2308 45),(R (R Z7169 u64 64) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z2997⟩,⟨⟨Z923,Z4867,Z923,Z923⟩,⟨(R u107 Z1818 107),Z6306,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2512 113),(R Z7345 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3680,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1143 u88 88),(R (R Z5161 u14 14) u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2050,(R (R Z6792 u64 64) u128 128),Z2050,Z2050⟩,⟨(R u113 Z2719 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z272 u14 14),Z3883,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1327,Z5384,Z1327,Z1327⟩,⟨Z2206,(R Z6980 u88 88),Z2206,Z2206⟩,⟨Z2863,(R (R Z7842 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4340,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u29 Z1576 29),Z5860,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2325 109),(R (R Z7201 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z985 u87 87),(R (R (R Z5068 u14 14) u78 78) u79 79),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1869,(R Z6404 u88 88),Z1869,Z1869⟩,⟨(R u49 Z2530 49),(R (R Z7410 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3735,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1160 23),(R (R Z5177 u14 14) u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2066,Z6859,Z2066,Z2066⟩,⟨Z2768,(R (R Z7655 u30 30) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u23 Z320 23),(R (R (R Z4121 u14 14) u78 78) u79 79),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1360,Z5440,Z1360,Z1360⟩,⟨(R u107 Z2233 107),(R (R Z7030 u64 64) u128 128),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u45 Z631 45),Z4636,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1621 u79 79) u93 93),Z6032,(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R u109 Z2363 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z1002,(R (R Z5086 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u109 Z1918 109),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2602 113),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3436⟩⟩,⟨⟨⟨Z164,Z3799,Z164,Z164⟩,⟨(R u23 Z1208 23),(R Z5195 u79 79),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2087,(R Z6905 u88 88),Z2087,Z2087⟩,⟨Z2784,(R (R (R Z7687 u64 64) u88 88) u128 128),Z2784,Z2784⟩⟩,⟨⟨Z366,(R (R Z4156 u14 14) u78 78),Z366,Z366⟩,⟨(R u28 Z1417 28),Z5631,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7100,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,Z2978⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4761 u14 14) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,Z6140,Z1742,Z1742⟩,⟨Z2479,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2479,Z2479⟩,Z3191⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R Z5118 u14 14) u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1970,Z6664,Z1970,Z1970⟩,⟨Z2654,Z7484,Z2654,Z2654⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1114,(R (R Z5149 u14 14) u78 78),Z1114,Z1114⟩,⟨Z2020,Z6742,Z2020,Z2020⟩,⟨Z2678,(R Z7576 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z231 65),Z3863,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1304,(R Z5279 u79 79),Z1304,Z1304⟩,⟨Z2155,(R Z6947 u88 88),Z2155,Z2155⟩,⟨(R Z2838 u87 87),Z7813,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z4188 u14 14) u78 78),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1556,Z5784,Z1556,Z1556⟩,⟨(R u45 Z2312 45),(R (R Z7176 u16 16) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u43 Z3009 43)⟩,⟨⟨Z930,Z4881,Z930,Z930⟩,⟨Z1837,Z6332,Z1837,Z1837⟩,⟨(R u113 Z2516 113),(R Z7377 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1147 u88 88),(R (R Z5165 u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2054,Z6801,Z2054,Z2054⟩,⟨Z2731,(R (R Z7617 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨Z285,(R (R Z3978 u14 14) u78 78),Z285,Z285⟩,⟨Z1341,Z5393,Z1341,Z1341⟩,⟨(R u43 Z2216 43),(R Z7005 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z2867⟩,⟨⟨Z512,Z4448,Z512,Z512⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5865,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨Z2329,Z7212,Z2329,Z2329⟩,(R Z3073 u64 64)⟩,⟨⟨Z990,(R (R (R Z5072 u14 14) u78 78) u79 79),Z990,Z990⟩,⟨Z1877,(R (R Z6446 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u113 Z2550 113),Z7415,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1164 23),(R (R Z5181 u14 14) u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2072,(R (R Z6873 u64 64) u128 128),Z2072,Z2072⟩,⟨Z2772,(R Z7660 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R Z348 u79 79),(R (R Z4126 u14 14) u78 78),(R Z348 u79 79),(R Z348 u79 79)⟩,⟨Z1397,Z5476,Z1397,Z1397⟩,⟨(R u107 Z2237 107),(R Z7037 u16 16),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2942⟩,⟨⟨(R Z746 u16 16),Z4688,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1625,(R Z6056 u88 88),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7270,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u28 Z1006 28),(R (R Z5092 u14 14) u78 78),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R u109 Z1931 109),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2613 113),Z7442,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3463⟩⟩,⟨⟨⟨Z186,Z3813,Z186,Z186⟩,⟨Z1212,(R Z5205 u79 79),Z1212,Z1212⟩,⟨Z2091,Z6913,Z2091,Z2091⟩,⟨Z2795,Z7707,Z2795,Z2795⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4164 u14 14) u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u28 (R u12 Z1423 12) 28),Z5640,(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u107 Z2269 107),(R Z7110 u88 88),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2985⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4765 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,Z6160,Z1768,Z1768⟩,⟨(R Z2485 u128 128),(R Z7321 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3203⟩,⟨⟨Z1078,(R (R Z5122 u14 14) u78 78),Z1078,Z1078⟩,⟨Z1981,(R (R Z6708 u64 64) u128 128),Z1981,Z1981⟩,⟨Z2662,(R (R Z7500 u64 64) u128 128),Z2662,Z2662⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3653,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1129,(R (R Z5153 u14 14) u78 78),Z1129,Z1129⟩,⟨Z2038,(R (R Z6767 u16 16) u88 88),Z2038,Z2038⟩,⟨(R u49 Z2682 49),Z7584,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1309 28),(R Z5302 u79 79),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2177,Z6963,Z2177,Z2177⟩,⟨Z2843,Z7819,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),(R Z4224 u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5803,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2316 109),(R Z7184 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3028 107)⟩,⟨⟨Z934,(R (R (R Z5058 u14 14) u78 78) u79 79),Z934,Z934⟩,⟨Z1856,(R (R Z6348 u64 64) u128 128),Z1856,Z1856⟩,⟨(R u113 Z2520 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1152 23),(R (R Z5169 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2058,(R (R Z6820 u30 30) u88 88),Z2058,Z2058⟩,⟨Z2750,(R (R Z7632 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z296,Z4000,Z296,Z296⟩,⟨Z1351,Z5399,Z1351,Z1351⟩,⟨(R u43 Z2223 43),Z7012,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u43 Z531 43),Z4556,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5976,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 Z2334 45),(R (R Z7226 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u28 Z994 28),(R (R Z5078 u14 14) u78 78),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1884,(R Z6464 u88 88),Z1884,Z1884⟩,⟨(R u113 Z2554 113),(R Z7423 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1170 23),(R (R Z5185 u14 14) u78 78),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2079,Z6887,Z2079,Z2079⟩,⟨Z2776,(R (R (R Z7666 u64 64) u88 88) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R (R Z352 u79 79) u87 87),(R (R Z4138 u14 14) u78 78),(R (R Z352 u79 79) u87 87),(R (R Z352 u79 79) u87 87)⟩,⟨Z1404,Z5489,Z1404,Z1404⟩,⟨(R u107 Z2241 107),(R Z7055 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2959⟩,⟨⟨Z750,(R (R (R Z4751 u14 14) u78 78) u79 79),Z750,Z750⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),Z6092,(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7286 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3163⟩,⟨⟨Z1018,(R (R Z5096 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1949,Z6616,Z1949,Z1949⟩,⟨Z2626,(R Z7457 u30 30),Z2626,Z2626⟩,Z3488⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3826,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1217,(R Z5217 u79 79),Z1217,Z1217⟩,⟨Z2095,(R Z6925 u16 16),Z2095,Z2095⟩,⟨(R u23 Z2805 23),Z7728,(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z381,(R (R Z4168 u14 14) u78 78),Z381,Z381⟩,⟨(R u28 Z1428 28),Z5671,(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u107 Z2274 107),(R Z7119 u30 30),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z2989⟩,⟨⟨Z894,Z4791,Z894,Z894⟩,⟨Z1778,(R Z6244 u16 16),Z1778,Z1778⟩,⟨(R u49 Z2496 49),(R Z7327 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3207 u128 128)⟩,⟨⟨(R Z1093 u93 93),(R (R Z5126 u14 14) u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1989,Z6717,Z1989,Z1989⟩,⟨Z2666,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2666,Z2666⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3671,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1139,(R (R Z5157 u14 14) u78 78),Z1139,Z1139⟩,⟨Z2046,Z6779,Z2046,Z2046⟩,⟨(R u113 Z2712 113),(R Z7600 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z268 u14 14),Z3879,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1316,Z5349,Z1316,Z1316⟩,⟨Z2202,(R (R Z6973 u30 30) u88 88),Z2202,Z2202⟩,⟨Z2853,Z7833,Z2853,Z2853⟩⟩,⟨⟨Z459,Z4268,Z459,Z459⟩,⟨Z1572,Z5842,Z1572,Z1572⟩,⟨(R u109 Z2321 109),Z7191,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u107 Z3037 107)⟩,⟨⟨Z971,(R (R (R Z5064 u14 14) u78 78) u79 79),Z971,Z971⟩,⟨Z1862,Z6372,Z1862,Z1862⟩,⟨(R u49 Z2526 49),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1156 23),(R (R Z5173 u14 14) u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2062,(R (R (R Z6828 u64 64) u88 88) u128 128),Z2062,Z2062⟩,⟨Z2759,(R Z7639 u88 88),Z2759,Z2759⟩⟩,⟨⟨Z300,Z4032,Z300,Z300⟩,⟨(R Z1355 u92 92),Z5409,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2227 107),Z7018,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4576,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1591,Z6000,Z1591,Z1591⟩,⟨(R u109 Z2357 109),(R Z7235 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R u28 Z998 28),(R (R Z5082 u14 14) u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1888,(R Z6476 u88 88),Z1888,Z1888⟩,⟨(R u113 Z2558 113),(R Z7428 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3767,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u23 Z1204 23),(R (R Z5189 u14 14) u78 78),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2083,Z6898,Z2083,Z2083⟩,⟨Z2780,(R (R (R Z7681 u64 64) u88 88) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z357,(R (R Z4150 u14 14) u78 78),Z357,Z357⟩,⟨(R Z1410 u92 92),Z5500,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2245 43),(R Z7070 u88 88),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2970⟩,⟨⟨(R (R (R Z826 u76 76) u78 78) u79 79),(R (R Z4756 u14 14) u78 78),(R (R (R Z826 u76 76) u78 78) u79 79),(R (R (R Z826 u76 76) u78 78) u79 79)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6116,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7298 u16 16) u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5100 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1962,Z6632,Z1962,Z1962⟩,⟨Z2648,Z7464,Z2648,Z2648⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3830,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1254,(R Z5240 u79 79),Z1254,Z1254⟩,⟨Z2099,(R Z6934 u88 88),Z2099,Z2099⟩,⟨Z2818,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨Z388,(R (R Z4176 u14 14) u78 78),Z388,Z388⟩,⟨(R u28 (R u12 Z1433 12) 28),Z5758,(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨(R u45 Z2300 45),(R (R Z7151 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2993⟩,⟨⟨Z907,Z4798,Z907,Z907⟩,⟨Z1782,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1782,Z1782⟩,⟨(R u113 Z2508 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3211⟩,⟨⟨Z1098,(R (R Z5131 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1993,Z6725,Z1993,Z1993⟩,⟨Z2670,(R (R Z7556 u64 64) u128 128),Z2670,Z2670⟩,Z3615⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32270 ok32270)

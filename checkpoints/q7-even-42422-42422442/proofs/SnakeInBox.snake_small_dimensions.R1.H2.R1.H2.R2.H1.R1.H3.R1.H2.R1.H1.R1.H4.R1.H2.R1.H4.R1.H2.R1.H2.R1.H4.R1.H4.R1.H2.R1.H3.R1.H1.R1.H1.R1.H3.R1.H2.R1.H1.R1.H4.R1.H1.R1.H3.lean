import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s40184 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309875) (lf 1071964474192019524) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 138546787287107) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344827939109294114947084) (lf 8855446060660679245876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 7010501413119470108680) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7453250302387237781643) (lf 3375457) (lf 8560081975002093977638) (lf 7453250302387237781643)) (node (lf 31339638579221) (lf 8265006123018195828766) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101206729) (lf 8265069192104676802624) (lf 15101206729) (lf 15101206729)) (node (lf 62129856946225) (lf 6494019602851450667020) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1237015) (lf 878307491057238046) (lf 882808892869345328) (lf 1237015)) (node (lf 4228276267) (lf 864783493069537320) (lf 4228276267) (lf 4228276267)) (node (lf 12765696389844770111562) (lf 9150593980134220103758) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 8523817079) (lf 765699907515662356) (lf 8523817079) (lf 8523817079))) (node (node (lf 99517145063557) (lf 1116999922186387510) (lf 8781713133058793504830) (lf 99517145063557)) (node (lf 1613893) (lf 927853678659469356) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 950357388916310052) (lf 1990819) (lf 1990819)) (node (lf 9335178535360133824700) (lf 129752305074196) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 6494019616045590200356) (lf 1409359877)) (node (lf 4228259879) (lf 1144050657881211000) (lf 4228259879) (lf 4228259879)) (node (lf 8707800064226900869260) (lf 7527172402059630149686) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 1044909887320424456) (lf 1941613) (lf 1941613))) (node (node (lf 13892837519) (lf 3391851) (lf 8707655929791062081578) (lf 13892837519)) (node (lf 103915996881045) (lf 9298077834343338311710) (lf 103915996881045) (lf 103915996881045)) (node (lf 778329) (lf 9372026958916594040896) (lf 778329) (lf 778329)) (node (lf 132507192074449) (lf 7010564465713276665868) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1261056275651919880) (lf 1135014319085289502) (lf 130853695766576) (lf 1261056275651919880)) (node (lf 35738356211743) (lf 9150512894450206359592) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510321749) (lf 9150666047623862812768) (lf 6510321749) (lf 6510321749)) (node (lf 16577781943) (lf 9002749779680795328532) (lf 16577781943) (lf 16577781943))) (node (node (lf 1035920284480454790) (lf 1080969474624847936) (lf 134155988795496) (lf 1035920284480454790)) (node (lf 13893181639) (lf 138546787287084) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 14966669354) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 855775199403425830) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3424585) (lf 96768029491236) (lf 13221666949)) (node (lf 1450033) (lf 918821190502809630) (lf 1450033) (lf 1450033)) (node (lf 8191291231262545068174) (lf 9371873831031705026614) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167116) (lf 846754804666581004) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14027071629) (lf 3408249) (lf 882808892466692138) (lf 14027071629)) (node (lf 93696104730989123407757334) (lf 9150666011339979096094) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728711) (lf 1135017065582329928) (lf 1728711) (lf 1728711)) (node (lf 16443662515) (lf 7231979437793722482700) (lf 16443662515) (lf 16443662515))) (node (node (lf 1288081174635470870) (lf 10939433004) (lf 129754989428792) (lf 1288081174635470870)) (node (lf 140200686117047) (lf 1008905279020367916) (lf 140200686117047) (lf 140200686117047)) (node (lf 1040479) (lf 122604942196748) (lf 1040479) (lf 1040479)) (node (lf 136905574121688) (lf 7010555462912068419604) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 57727649128485) (lf 1144024269602144328) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527523827993837576) (lf 8264961099116549947444) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16577781927) (lf 129756532932664) (lf 16577781927) (lf 16577781927)) (node (lf 3424537) (lf 11409817642) (lf 3424537) (lf 3424537)))) (node (node (node (lf 9740205152082650513412) (lf 3473749) (lf 1062952877159186468) (lf 9740205152082650513412)) (node (lf 131954281685160) (lf 9297969747952281223198) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573325) (lf 7527172407557188288576) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203907735787) (lf 103364831576076) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 3408255) (lf 129753781469226) (lf 10403094675)) (node (lf 35737953558569) (lf 1144006672784916520) (lf 35737953558569) (lf 35737953558569)) (node (lf 8120967257) (lf 1135019264605585484) (lf 8120967257) (lf 8120967257)) (node (lf 112434528969722038816768052) (lf 765690005736996878) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 123708011454623) (lf 1008913530995081268) (lf 1062957276816310340) (lf 123708011454623)) (node (lf 106115691421873) (lf 918839882200645676) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976446263456) (lf 950367283447365652) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 1711436586065756268) (lf 1098959680723943444) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 128104447385737) (lf 1135020368882270286) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772278987) (lf 8855337974269622157364) (lf 15772278987) (lf 15772278987)) (node (lf 132506789404873) (lf 1099008065611399276) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195173) (lf 129753110380600) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 13959954512) (lf 1335429)) (node (lf 59926403964965) (lf 139651063988308) (lf 59926403964965) (lf 59926403964965)) (node (lf 112713566560397) (lf 9298239976024551850036) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315742763) (lf 6494001586253917896712) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 11140530214) (lf 9887797121270128132100)) (node (lf 64324987412501) (lf 9371810767442782191646) (lf 64324987412501) (lf 64324987412501)) (node (lf 696403) (lf 9371873836529263165504) (lf 696403) (lf 696403)) (node (lf 62129722695761) (lf 7010528436916257636364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 450583) (lf 918841536971112478) (lf 1071960077219250224) (lf 450583)) (node (lf 1414197357364789290) (lf 9298023796645367906344) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 2056413) (lf 9372062995410194464846) (lf 2056413) (lf 2056413)) (node (lf 8523800679) (lf 855771900063236116) (lf 8523800679) (lf 8523800679))) (node (node (lf 1026913085091496068) (lf 900827140743299136) (lf 134153170223166) (lf 1026913085091496068)) (node (lf 97926681115941660810297348) (lf 1117004865827602476) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 950363985986175012) (lf 7852597349) (lf 7852597349)) (node (lf 14093884496544902398014) (lf 792723705108496420) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3473729) (lf 7010528450110397169700) (lf 4630618117)) (node (lf 7449485327) (lf 6715371534432717832222) (lf 7449485327) (lf 7449485327)) (node (lf 1695823) (lf 9298059833138968330294) (lf 1695823) (lf 1695823)) (node (lf 68727060930605) (lf 1044938476770623496) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 11879440525) (lf 3285391) (lf 846774597889441834) (lf 11879440525)) (node (lf 846776247694688404) (lf 9150512888952648220702) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 680007) (lf 918844280784126024) (lf 680007) (lf 680007)) (node (lf 132507057856689) (lf 855760899175546892) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261056277933621256) (lf 927848736896958504) (lf 1062947375842525234) (lf 1261056277933621256)) (node (lf 69823350956063) (lf 1144006672785244200) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241820749) (lf 9372063005305799114848) (lf 6241820749) (lf 6241820749)) (node (lf 66528306077753) (lf 91269397528596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 26940786663461) (lf 1135012670153392192) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 1135030259721961516) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443547845) (lf 103365904850992) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 11141382182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 8707664933691781955620) (lf 2617319431)) (node (lf 4362477609) (lf 1080950779504066590) (lf 4362477609) (lf 4362477609)) (node (lf 1712209) (lf 1135007169977679926) (lf 1712209) (lf 1712209)) (node (lf 1135037413930598604) (lf 6493920523659648335884) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 14027202697) (lf 3539321) (lf 1071960076816597034) (lf 14027202697)) (node (lf 105015642742935) (lf 9372062969021915398174) (lf 105015642742935) (lf 105015642742935)) (node (lf 2023647) (lf 9298239987019668127816) (lf 2023647) (lf 2023647)) (node (lf 9224480056519836713138) (lf 114358605185036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 105014166282395) (lf 131952334995500) (lf 1062953972912341048) (lf 105014166282395)) (node (lf 1144019871287656606) (lf 1144013269854748716) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2089183) (lf 1004407179904008204) (lf 2089183) (lf 2089183)) (node (lf 1024123) (lf 801722101290909716) (lf 1024123) (lf 1024123))) (node (node (lf 31339370061833) (lf 112155823800387) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 9371765743541136310324) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 66528037642343) (lf 116011631607876) (lf 66528037642343) (lf 66528037642343)) (node (lf 3375389) (lf 855780696961564720) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13490266249) (lf 3408215) (lf 104464611000356) (lf 13490266249)) (node (lf 7717969971) (lf 7527091324072197799966) (lf 7717969971) (lf 7717969971)) (node (lf 132505178595529) (lf 8855337980866691924032) (lf 132505178595529) (lf 132505178595529)) (node (lf 140203907735759) (lf 6272631652368769122316) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 3539327) (lf 7010564485504485965872) (lf 1220629)) (node (lf 66524279136297) (lf 8264952085320225423400) (lf 66524279136297) (lf 66524279136297)) (node (lf 991321) (lf 9371954907919625748556) (lf 991321) (lf 991321)) (node (lf 139104664576181) (lf 103363622928398) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 319523) (lf 1135014320561684532) (lf 1071971073140834384) (lf 319523)) (node (lf 869299194305052832) (lf 1080969471201902636) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925349) (lf 122606553661476) (lf 1925349) (lf 1925349)) (node (lf 1711436585663037532) (lf 1098981673104474132) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 8560081976655523119240) (lf 123151745450051) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 44535388921925) (lf 8265060178308352278580) (lf 44535388921925) (lf 44535388921925)) (node (lf 136905372803301) (lf 16376291444) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162407) (lf 104466222415934) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1597575) (lf 3522871) (lf 15839002732) (lf 1597575)) (node (lf 59926672416781) (lf 1135030262339436640) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724033677) (lf 7527136373262611120182) (lf 114912724033677) (lf 114912724033677)) (node (lf 16846266603) (lf 91268592222216) (lf 16846266603) (lf 16846266603))) (node (node (lf 1171471) (lf 3195235) (lf 104464745218086) (lf 1171471)) (node (lf 64324987297813) (lf 8855337962174994251806) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990867) (lf 1135012667535818816) (lf 1990867) (lf 1990867)) (node (lf 13577312605488510992464) (lf 6567833600744187363340) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10671546503) (lf 89620801552414) (lf 8707718983484380266544) (lf 10671546503)) (node (lf 16913006781) (lf 9371846801737359360040) (lf 16913006781) (lf 16913006781)) (node (lf 1728715) (lf 1135030259721961556) (lf 1728715) (lf 1728715)) (node (lf 16712130803) (lf 10738630676) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691323431) (lf 105558753935395) (lf 127556503011396) (lf 3691323431)) (node (lf 125907571875973) (lf 1008919572671741996) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 14161313828) (lf 7315693637) (lf 7315693637)) (node (lf 140204578889967) (lf 855774099891798052) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 6567833613938326896676) (lf 9463472261)) (node (lf 4228210703) (lf 8264898036627138740254) (lf 4228210703) (lf 4228210703)) (node (lf 100948774286038799349235726) (lf 8855355989767643299894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016382146554406048989228) (lf 8560145008904202862600) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14026924169) (lf 3506545) (lf 97867943788586) (lf 14026924169)) (node (lf 1098981675319459988) (lf 1080950779504394270) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 581655) (lf 9371864833728054919240) (lf 581655) (lf 581655)) (node (lf 1085498367919587504) (lf 9395699724) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 19059081228) (lf 100066497314860) (lf 12617924658) (lf 19059081228)) (node (lf 516127) (lf 9371954888128416448552) (lf 516127) (lf 516127)) (node (lf 761933) (lf 950340894362599432) (lf 761933) (lf 761933)) (node (lf 113643491687329514818043960) (lf 846770198366470164) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 31339370061863) (lf 927851487487967304) (lf 31339370061863) (lf 31339370061863)) (node (lf 40136939708425) (lf 1144046255204073516) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 1071979318672736304) (lf 7047274535) (lf 7047274535)) (node (lf 3211529) (lf 103365502828586) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 855774093315080228) (lf 11208302727)) (node (lf 62125695672361) (lf 6715425577628246376478) (lf 62125695672361) (lf 62125695672361)) (node (lf 53331750412361) (lf 9298167919530025418806) (lf 53331750412361) (lf 53331750412361)) (node (lf 7584211051) (lf 7010429357724455305228) (lf 7584211051) (lf 7584211051))) (node (node (lf 936845489046913160) (lf 3391869) (lf 9002866885365735079978) (lf 936845489046913160)) (node (lf 1107989974220161174) (lf 864783491727196200) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 2023575) (lf 9372081006510169096264) (lf 2023575) (lf 2023575)) (node (lf 68727329415253) (lf 666610813934665742) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 105014031999119) (lf 138551552344108) (lf 1099008059235991608) (lf 105014031999119)) (node (lf 1581121) (lf 927841584031383596) (lf 1581121) (lf 1581121)) (node (lf 12986944728738600517712) (lf 1004399483456716814) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114833147) (lf 9002812830075578630164) (lf 17114833147) (lf 17114833147))) (node (node (lf 97318121824421) (lf 1117004870861127756) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663051) (lf 864790090139303988) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 1827004) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490077) (lf 97867272749106) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597722763) (lf 3539287) (lf 134151425392676) (lf 9597722763)) (node (lf 133602945163411) (lf 8855256897381701435422) (lf 133602945163411) (lf 133602945163411)) (node (lf 16174948559) (lf 7600977398250670227520) (lf 16174948559) (lf 16174948559)) (node (lf 1144046262788374758) (lf 846766899294666764) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 696341) (lf 756691603313459230) (lf 103365904629808) (lf 696341)) (node (lf 66524816023605) (lf 819747496795750440) (lf 66524816023605) (lf 66524816023605)) (node (lf 136354476007624) (lf 9372062994310682837068) (lf 136354476007624) (lf 136354476007624)) (node (lf 139104664461493) (lf 1044938477173276686) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1368227) (lf 918841538581725238) (lf 15570796648) (lf 1368227)) (node (lf 106115624206496) (lf 918844280247222316) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925351) (lf 14966816928) (lf 1925351) (lf 1925351)) (node (lf 139104664527069) (lf 7674728321559367811092) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 368683) (lf 131948912214083) (lf 368683) (lf 368683)) (node (lf 59928551710733) (lf 8855364995867386429492) (lf 59928551710733) (lf 59928551710733)) (node (lf 136904835899561) (lf 765699906710355976) (lf 136904835899561) (lf 136904835899561)) (node (lf 3506477) (lf 134153036365940) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335443) (lf 3440955) (lf 846768000416923684) (lf 1335443)) (node (lf 3288686631) (lf 1117024662070427760) (lf 3288686631) (lf 3288686631)) (node (lf 130305886822541) (lf 8855301946572114755638) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 7010555456314998652936) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 3178857) (lf 6567833617236861780010) (lf 10671480971)) (node (lf 134702859460787) (lf 918821191039942686) (lf 134702859460787) (lf 134702859460787)) (node (lf 102762089264516544363790356) (lf 9298167925027583557696) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 8707655913298387664908) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1543675913) (lf 1008913529518686238) (lf 127555160834096) (lf 1543675913)) (node (lf 532543) (lf 9150503887250951602216) (lf 532543) (lf 532543)) (node (lf 1663131) (lf 1144046255204073556) (lf 1663131) (lf 1663131)) (node (lf 17114783987) (lf 738671706507608084) (lf 17114783987) (lf 17114783987))) (node (node (lf 100616656707719) (lf 1008911876090232867) (lf 129756331606096) (lf 100616656707719)) (node (lf 1026930679425286276) (lf 1144027563506122796) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 1004399485335765034) (lf 6778560549) (lf 6778560549)) (node (lf 1148555360443547838) (lf 11007164452) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000375941) (lf 3293509) (lf 7674638258362913259556) (lf 10000375941)) (node (lf 7449600015) (lf 810734797835304990) (lf 7449600015) (lf 7449600015)) (node (lf 131405666967695) (lf 927841584434233398) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104396091621) (lf 114358336749576) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805682313) (lf 3342709) (lf 1062942977796014122) (lf 10805682313)) (node (lf 65425170178103) (lf 8855446048566051340318) (lf 65425170178103) (lf 65425170178103)) (node (lf 1827033) (lf 9371873840927309676616) (lf 1827033) (lf 1827033)) (node (lf 1085497268139327664) (lf 1062952875548573708) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 156136825323532) (lf 107215269134380) (lf 129754318340146) (lf 156136825323532)) (node (lf 8523341879) (lf 864790088797028396) (lf 8523341879) (lf 8523341879)) (node (lf 16980353229) (lf 950349690724188172) (lf 16980353229) (lf 16980353229)) (node (lf 136905708437736) (lf 93468420816916) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 57728185999399) (lf 1008916280780783688) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729259970569) (lf 7084369478396991160372) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 116011094655026) (lf 15638257831) (lf 15638257831)) (node (lf 3293453) (lf 1044928582776586282) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13356032135) (lf 3539279) (lf 11006312484) (lf 13356032135)) (node (lf 12953460905) (lf 810734799982854174) (lf 12953460905) (lf 12953460905)) (node (lf 62127843418185) (lf 9372026953419035902006) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584211023) (lf 738678309214519308) (lf 7584211023) (lf 7584211023))) (node (node (lf 1543675923) (lf 3506557) (lf 8781587021274110623786) (lf 1543675923)) (node (lf 35737953558581) (lf 1008898681950535720) (lf 35737953558581) (lf 35737953558581)) (node (lf 5973385289) (lf 9371873843126332932172) (lf 5973385289) (lf 5973385289)) (node (lf 66528306045013) (lf 1071944681774759950) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 8191210140627843072142) (lf 927848737702264884) (lf 1062953978281427006) (lf 8191210140627843072142)) (node (lf 175926223028280) (lf 1116992771199516716) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714764496) (lf 1004392886789505044) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 17114816747) (lf 882786895388934164) (lf 17114816747) (lf 17114816747))) (node (node (lf 128104984289447) (lf 113262784577614) (lf 128104984289447) (lf 128104984289447)) (node (lf 99740291179273090748661770) (lf 9298023803242437673012) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751456828358694338600) (lf 13154017348) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3440927) (lf 11946688562) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11476787339) (lf 3473755) (lf 93469628776486) (lf 11476787339)) (node (lf 1089970077883973778) (lf 7379562407478526738462) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132506252353741) (lf 9150503900445091135552) (lf 132506252353741) (lf 132506252353741)) (node (lf 1144045712696983758) (lf 9002749775282748817420) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10000416900) (lf 878300893987373086) (lf 1062946276330897456) (lf 10000416900)) (node (lf 66524816023593) (lf 9297978760649094119464) (lf 66524816023593) (lf 66524816023593)) (node (lf 1007711) (lf 1117005965339295822) (lf 1007711) (lf 1007711)) (node (lf 1117027414004498612) (lf 8781505941087655018510) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 29140078370853) (lf 1008906378532012067) (lf 15973449838) (lf 29140078370853)) (node (lf 614467) (lf 1080973869248479276) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 1310803) (lf 1990891) (lf 1990891)) (node (lf 1139548161054703836) (lf 8781587009179482718228) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 15704875170) (lf 136347495596099) (lf 15704875170) (lf 15704875170)) (node (lf 59928551661581) (lf 1080962874132299828) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835670185) (lf 1062937482117349384) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244337) (lf 1071961175657136190) (lf 3244337) (lf 3244337)))))) (node (node (node (node (node (lf 1106053) (lf 3326259) (lf 13154648132) (lf 1106053)) (node (lf 26941055131661) (lf 138551552344148) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114897932) (lf 9150593965840568942644) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9150666052579047833768) (lf 7231862342004387381256) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 1155085) (lf 3408225) (lf 96768163708966) (lf 1155085)) (node (lf 64325255864371) (lf 8855301933377975222302) (lf 64325255864371) (lf 64325255864371)) (node (lf 16174948553) (lf 8855365002464456196160) (lf 16174948553) (lf 16174948553)) (node (lf 62129856913489) (lf 6567806579146423091212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 188435) (lf 900809546275553310) (lf 936852088397889584) (lf 188435)) (node (lf 172631513350194) (lf 8265006128515753967656) (lf 172631513350194) (lf 172631513350194)) (node (lf 1827037) (lf 9298167932724164952142) (lf 1827037) (lf 1827037)) (node (lf 8121147447) (lf 792721505279934484) (lf 8121147447) (lf 8121147447))) (node (node (lf 125906229469349) (lf 1135014320695902262) (lf 9003074061943710777406) (lf 125906229469349)) (node (lf 46734412161093) (lf 112155823800364) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 116009483042852) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1139544861982818492) (lf 130851816718356) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 6567806592340562624548) (lf 2483101701)) (node (lf 3288653839) (lf 1144052856904466556) (lf 3288653839) (lf 3288653839)) (node (lf 8707854109071898132620) (lf 900819986669961270) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727060930667) (lf 9127264264) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 927828394254614662) (lf 3178861) (lf 9002803834970951778346) (lf 927828394254614662)) (node (lf 134702859460773) (lf 9371864810638310735902) (lf 134702859460773) (lf 134702859460773)) (node (lf 729159) (lf 9298276011418640646208) (lf 729159) (lf 729159)) (node (lf 132507192074417) (lf 8707664920497642422284) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1261056277933637652) (lf 1144021518340046878) (lf 134152230699056) (lf 1261056277933637652)) (node (lf 69823350956087) (lf 1008898681950863400) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321741) (lf 9298240000213807661152) (lf 6510321741) (lf 6510321741)) (node (lf 2039929) (lf 90169885884436) (lf 2039929) (lf 2039929))) (node (node (lf 8486322021408760414342) (lf 1080971125838446656) (lf 130857722298476) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 139646433132588) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 1004400585250062384) (lf 16443613413) (lf 16443613413)) (node (lf 3187075) (lf 1044926383753330726) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 801730897383931940) (lf 13221798021)) (node (lf 3288703017) (lf 927828389891768350) (lf 3288703017) (lf 3288703017)) (node (lf 8781650092566125297806) (lf 1008906378532257846) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399416036) (lf 720657313635139596) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 14027202701) (lf 3424633) (lf 936852087995236394) (lf 14027202701)) (node (lf 105015642841255) (lf 9298239963929923944478) (lf 105015642841255) (lf 105015642841255)) (node (lf 2023635) (lf 1144024264971288648) (lf 2023635) (lf 2023635)) (node (lf 16846348531) (lf 8707718963693170966540) (lf 16846348531) (lf 16846348531))) (node (node (lf 1288081174635470862) (lf 13086916652) (lf 130854501072952) (lf 1288081174635470862)) (node (lf 140200686117023) (lf 1080962874132037676) (lf 140200686117023) (lf 140200686117023)) (node (lf 778271) (lf 116011094343692) (lf 778271) (lf 778271)) (node (lf 2056315) (lf 8707655917696434176020) (lf 2056315) (lf 2056315))) (node (node (lf 31338833158153) (lf 927853686511222860) (lf 31338833158153) (lf 31338833158153)) (node (lf 99135754527527676485877768) (lf 8855256909476329340980) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 129757338239032) (lf 15503777959) (lf 15503777959)) (node (lf 3473689) (lf 801737501433020464) (lf 3473689) (lf 3473689)))) (node (node (node (lf 11342520455) (lf 3490133) (lf 1098981674178215972) (lf 11342520455)) (node (lf 1466419) (lf 9371756724247253647390) (lf 1466419) (lf 1466419)) (node (lf 132505178595533) (lf 7600959383852160712768) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 855771899526365196) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 3441023) (lf 130853293113386) (lf 12013707411)) (node (lf 4362543159) (lf 6715425583125804515368) (lf 4362543159) (lf 4362543159)) (node (lf 794713) (lf 1144026463994544204) (lf 794713) (lf 794713)) (node (lf 112434676543674628493180980) (lf 846770197963816974) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 15101075617) (lf 1116991674574110772) (lf 13154877508) (lf 15101075617)) (node (lf 106115691421857) (lf 927847081589604396) (lf 106115691421857) (lf 106115691421857)) (node (lf 843877) (lf 1044951121959649300) (lf 843877) (lf 843877)) (node (lf 1711436586065756252) (lf 9932570644) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 128104984289417) (lf 1144027568137027662) (lf 128104984289417) (lf 128104984289417)) (node (lf 13893197963) (lf 9298059832039456702516) (lf 13893197963) (lf 13893197963)) (node (lf 132506789404841) (lf 15839420524) (lf 132506789404841) (lf 132506789404841)) (node (lf 3227941) (lf 130852622024760) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 1062977066146562152) (lf 1597573)) (node (lf 59926403964941) (lf 1080987068958376032) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871693) (lf 9298276004821570879540) (lf 130305886871693) (lf 130305886871693)) (node (lf 7181262891) (lf 747672308692598792) (lf 7181262891) (lf 7181262891))) (node (node (lf 13758472331) (lf 3514795) (lf 1071960076548161574) (lf 13758472331)) (node (lf 31339638464533) (lf 7600959365160463040542) (lf 31339638464533) (lf 31339638464533)) (node (lf 680003) (lf 1008911876090396736) (lf 680003) (lf 680003)) (node (lf 62129722695729) (lf 8707628891700623392780) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 3691241495) (lf 927831144039825438) (lf 1098981674983522352) (lf 3691241495)) (node (lf 139101174472885) (lf 9371810772940340330536) (lf 139101174472885) (lf 139101174472885)) (node (lf 1810587) (lf 9372081009808703979598) (lf 1810587) (lf 1810587)) (node (lf 8523800631) (lf 1062937482922655764) (lf 8523800631) (lf 8523800631))) (node (node (lf 8412526037914533249156) (lf 918839888039215168) (lf 8560226106682844512324) (lf 8412526037914533249156)) (node (lf 97926681115943859833552900) (lf 1135019264605519916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1004407181514620964) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544365527102) (lf 801730904363253796) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483200005) (lf 3506497) (lf 8707628904894762926116) (lf 2483200005)) (node (lf 4228210727) (lf 7084306415907579953182) (lf 4228210727) (lf 4228210727)) (node (lf 61028331806735) (lf 9371846809433940754486) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129722466349) (lf 1062952875280138248) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14026924173) (lf 3441009) (lf 7010564482205951082538) (lf 14026924173)) (node (lf 1098981675319574692) (lf 9298086841542593069086) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974931) (lf 8265060189303468556360) (lf 974931) (lf 974931)) (node (lf 132507057660081) (lf 1062926485121597452) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10671579283) (lf 92369916166184) (lf 1098976173398360114) (lf 10671579283)) (node (lf 516151) (lf 8855446054063609479208) (lf 516151) (lf 516151)) (node (lf 8389369941) (lf 9372081019704308629600) (lf 8389369941) (lf 8389369941)) (node (lf 13872496543863466164312) (lf 6494019607249497178132) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 31338833174565) (lf 1135014321366990912) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 1144037459110920236) (lf 1646665) (lf 1646665)) (node (lf 16443547813) (lf 122608164405296) (lf 16443547813) (lf 16443547813)) (node (lf 3514795) (lf 792727003643379754) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 3457357) (lf 9002812838871671652388) (lf 4764803079)) (node (lf 7583703081) (lf 1116979577059901470) (lf 7583703081) (lf 7583703081)) (node (lf 44535523156041) (lf 1144014369366638646) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135039063399366860) (lf 6567707499954620760076) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 14027202721) (lf 3187075) (lf 1098981674580869162) (lf 14027202721)) (node (lf 135802505322663) (lf 9372080983420424912926) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826967) (lf 9372026963314640552008) (lf 1826967) (lf 1826967)) (node (lf 2007157) (lf 8707908114877520871436) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282391) (lf 131954482479148) (lf 12751192120) (lf 105014166282391)) (node (lf 139650863194270) (lf 864791188308672556) (lf 139650863194270) (lf 139650863194270)) (node (lf 1826975) (lf 1098994316951322636) (lf 1826975) (lf 1826975)) (node (lf 1040507) (lf 846774596413046804) (lf 1040507) (lf 1040507))) (node (node (lf 57728186064937) (lf 112163272949836) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 7379562419573154644020) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642341) (lf 127557510332520) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 1062946279820984368) (lf 3391773) (lf 3391773)))) (node (node (node (lf 900812293645844612) (lf 3424599) (lf 114360215797796) (lf 900812293645844612)) (node (lf 92487031301390908245950482) (lf 7600878300367170224158) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14027448521) (lf 9150485886046581620800) (lf 14027448521) (lf 14027448521)) (node (lf 140203773485263) (lf 6493992581253686394892) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 172051) (lf 107212987195422) (lf 8707664940288851722288) (lf 172051)) (node (lf 8120639543) (lf 9150395800859894513704) (lf 8120639543) (lf 8120639543)) (node (lf 15101272265) (lf 9150666036628746534988) (lf 15101272265) (lf 15101272265)) (node (lf 139104933028069) (lf 936826793187803150) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 352291) (lf 1144021519816441908) (lf 13960183888) (lf 352291)) (node (lf 106115624304816) (lf 1116998268757737516) (lf 106115624304816) (lf 106115624304816)) (node (lf 1990885) (lf 122606956314666) (lf 1990885) (lf 1990885)) (node (lf 139105067245805) (lf 12617678868) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1044931881915957384) (lf 123158389325908) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 44535388921869) (lf 8855355988668131672116) (lf 44535388921869) (lf 44535388921869)) (node (lf 132506789388489) (lf 720652915320127496) (lf 132506789388489) (lf 132506789388489)) (node (lf 3375405) (lf 114361827065936) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1204363) (lf 3178809) (lf 15973220462) (lf 1204363)) (node (lf 59926403915789) (lf 1135030259721961539) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323533) (lf 7600923349557583544374) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 765686707202113544) (lf 15906726059) (lf 15906726059))) (node (node (lf 5301723147) (lf 3260771) (lf 8781587019075087368230) (lf 5301723147)) (node (lf 11363716797751741530132) (lf 9150485867354883948574) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1728659) (lf 1144019866924777536) (lf 1728659) (lf 1728659)) (node (lf 13577312605488510992432) (lf 792710503989641228) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 12282224791) (lf 86867056287774) (lf 9002866888664269963312) (lf 12282224791)) (node (lf 16912982196) (lf 918826688598081576) (lf 16912982196) (lf 16912982196)) (node (lf 2056403) (lf 1144037459110920276) (lf 2056403) (lf 2056403)) (node (lf 17114800375) (lf 6272631656766815633428) (lf 17114800375) (lf 17114800375))) (node (node (lf 3691307015) (lf 105564055699520) (lf 129755526299716) (lf 3691307015)) (node (lf 1026932878649893058) (lf 1080977167783411756) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315693605) (lf 14966620196) (lf 7315693605) (lf 7315693605)) (node (lf 140204578824383) (lf 1044925284241702948) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 10000343173) (lf 3195205) (lf 792723698129174564) (lf 10000343173)) (node (lf 7449600043) (lf 9150341752166807830558) (lf 7449600043) (lf 7449600043)) (node (lf 100949364644900102929465358) (lf 9150503894947532996662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104396091627) (lf 8707718961494147710984) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 11879587983) (lf 3178869) (lf 103365501976618) (lf 11879587983)) (node (lf 1499191) (lf 1116979577060229150) (lf 1499191) (lf 1499191)) (node (lf 974871) (lf 927851480038883400) (lf 974871) (lf 974871)) (node (lf 8892402629997261095088) (lf 882808890453426188) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 156136825323532) (lf 105557411594275) (lf 8707718984583891894322) (lf 156136825323532)) (node (lf 1040447) (lf 9372026945722454507560) (lf 1040447) (lf 1040447)) (node (lf 1024093) (lf 116011094310920) (lf 1024093) (lf 1024093)) (node (lf 13872496543862660726840) (lf 7010528441314304147476) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 26940786663433) (lf 109962102210632) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 1135043453861691436) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1098994319367241776) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 855777398426681386) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208351879) (lf 3440975) (lf 936838887815708708) (lf 11208351879)) (node (lf 62126769446957) (lf 7084360459103108497438) (lf 62126769446957) (lf 62126769446957)) (node (lf 62127843434569) (lf 9371954895824997842998) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856897103) (lf 8707529812508821061644) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 936845490254889100) (lf 3416479) (lf 104465013653546) (lf 936845490254889100)) (node (lf 1107986125593821334) (lf 900812289283031080) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002143725928598) (lf 927853679062138956) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 68727597867109) (lf 747685508603494414) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 8191075032088930599054) (lf 819754099167117364) (lf 15838576696) (lf 8191075032088930599054)) (node (lf 35738356228145) (lf 100061195714604) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348696) (lf 103363623149582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 16980599027) (lf 97866467393556) (lf 16980599027) (lf 16980599027))) (node (node (lf 92919941079177) (lf 1135019269370642508) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 8265006135112823734324) (lf 5302231115) (lf 5302231115)) (node (lf 62129453998121) (lf 1062972120357503038) (lf 62129453998121) (lf 62129453998121)) (node (lf 3522845) (lf 103366039699506) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10403029131) (lf 3359067) (lf 6494019617145101828134) (lf 10403029131)) (node (lf 819754100241744018) (lf 9150404802561591132190) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 123709085556937) (lf 918839882737614912) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080995317913796814) (lf 7010501415318493364236) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5704687637) (lf 89620801224734) (lf 855780690384846896) (lf 5704687637)) (node (lf 3825639465) (lf 8264961092519480180776) (lf 3825639465) (lf 3825639465)) (node (lf 778333) (lf 9372081008709192351820) (lf 778333) (lf 778333)) (node (lf 1135043461982863588) (lf 1062952875682791438) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 1400995) (lf 927848737836482614) (lf 1071986466303623276) (lf 1400995)) (node (lf 106115489988768) (lf 927851479636181036) (lf 106115489988768) (lf 106115489988768)) (node (lf 1990887) (lf 104464342736958) (lf 1990887) (lf 1990887)) (node (lf 139104664527037) (lf 107762072190996) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 352267) (lf 131954482479188) (lf 352267) (lf 352267)) (node (lf 59928820162629) (lf 9298086853637220974644) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 87970057486344) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359023) (lf 1540256) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597587) (lf 3473723) (lf 7674593222366639472676) (lf 1597587)) (node (lf 4228259883) (lf 1135039060579942512) (lf 4228259883) (lf 4228259883)) (node (lf 130306960629901) (lf 9150449851752004452406) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 8560081958509419560968) (lf 16846250155) (lf 16846250155))) (node (node (lf 13892706443) (lf 3211625) (lf 792726996664057898) (lf 13892706443)) (node (lf 99517816152213) (lf 8265060166213724373022) (lf 99517816152213) (lf 99517816152213)) (node (lf 102762974726248130400632852) (lf 9371954901322555981888) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 9002803818478277361676) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3825393673) (lf 1080971123556745246) (lf 8781713125362212110384) (lf 3825393673)) (node (lf 4362592287) (lf 9371864816135868874792) (lf 4362592287) (lf 4362592287)) (node (lf 2056347) (lf 1135043453861691476) (lf 2056347) (lf 2056347)) (node (lf 16577880247) (lf 846766899831537684) (lf 16577880247) (lf 16577880247))) (node (node (lf 127005875314855) (lf 1008911880586788928) (lf 130855843250256) (lf 127005875314855)) (node (lf 1026932878448541828) (lf 123151745450028) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906709733) (lf 122608164356138) (lf 15906709733) (lf 15906709733)) (node (lf 1148555359906676926) (lf 765703206855852070) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074117765) (lf 3342661) (lf 8560081973902582349860) (lf 11074117765)) (node (lf 11142328850567661961254) (lf 819741997224263710) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 131405532717199) (lf 8265069186607118663734) (lf 131405532717199) (lf 131405532717199)) (node (lf 132507057823949) (lf 127552476479496) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 11879424137) (lf 3252619) (lf 1098971775351849002) (lf 11879424137)) (node (lf 34638307680295) (lf 9150593953745941037086) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777863) (lf 1008916274136907848) (lf 1777863) (lf 1777863)) (node (lf 7852679219) (lf 1071960074803331084) (lf 7852679219) (lf 7852679219))) (node (node (lf 156136825323532) (lf 109962102112300) (lf 134152364916786) (lf 156136825323532)) (node (lf 69823216672799) (lf 900818886352863276) (lf 69823216672799) (lf 69823216672799)) (node (lf 138553499295948) (lf 1004392886252634124) (lf 138553499295948) (lf 138553499295948)) (node (lf 136905708437720) (lf 6567833605142233874452) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 57727112241161) (lf 1080973874818842696) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 7527091336166825705524) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577847527) (lf 1062972119552196658) (lf 16577847527) (lf 16577847527)) (node (lf 3424531) (lf 1062942981286101034) (lf 3424531) (lf 3424531)))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 882808892064038948) (lf 7305658333200028598407)) (node (lf 132504104607913) (lf 8264952079822667284510) (lf 132504104607913) (lf 132504104607913)) (node (lf 62128917192781) (lf 9298276005921082507318) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735147) (lf 765699906978791436) (lf 8523735147) (lf 8523735147))) (node (node (lf 3422724115) (lf 3539325) (lf 8781695107665167712298) (lf 3422724115)) (node (lf 31339772813353) (lf 1080956277062205480) (lf 31339772813353) (lf 31339772813353)) (node (lf 8120901717) (lf 1008918473160163404) (lf 8120901717) (lf 8120901717)) (node (lf 66528305913909) (lf 10738581518) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8191210140077751713934) (lf 98966985932852) (lf 12752224318) (lf 8191210140077751713934)) (node (lf 175926223028272) (lf 1135007169977434156) (lf 175926223028272) (lf 175926223028272)) (node (lf 8302034753247350751392) (lf 950356288330924052) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1144052860663513322) (lf 936830091722686484) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 128104447402121) (lf 1008919579315667022) (lf 128104447402121) (lf 128104447402121)) (node (lf 13893214411) (lf 9371810779537410097204) (lf 13893214411) (lf 13893214411)) (node (lf 108807751488355205487591464) (lf 14161576004) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3473695) (lf 12617777208) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13624270987) (lf 3490139) (lf 792724797640802342) (lf 13624270987)) (node (lf 1089971177395601554) (lf 7527136360068471586846) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101206733) (lf 9298077853035035983936) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 90169349013516) (lf 1974385) (lf 1974385))) (node (node (lf 12080816274) (lf 819744752982736926) (lf 1098975073886732336) (lf 12080816274)) (node (lf 8120705081) (lf 7379562412976084877352) (lf 8120705081) (lf 8120705081)) (node (lf 680011) (lf 1135020364117213262) (lf 680011) (lf 680011)) (node (lf 1135041812513980596) (lf 127552879132686) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 88253503491431971867082756) (lf 1008906378532118582) (lf 16376103028) (lf 88253503491431971867082756)) (node (lf 1614019) (lf 1117002666804314156) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1004396186398179364) (lf 1925315) (lf 1925315)) (node (lf 1139548161054703804) (lf 114359142055956) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 128654337392778) (lf 136352529055828) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827939109294114947140) (lf 1116991671688134708) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9150666052579048063176) (lf 10738532360) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162419) (lf 12751994942) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 1138821) (lf 3424565) (lf 1044949473497514064) (lf 1138821)) (node (lf 59926672416811) (lf 139646433132579) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 9298167918430513791028) (lf 130306155323595) (lf 130306155323595)) (node (lf 9150666052578913616040) (lf 8560027915313891016712) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3020005387) (lf 3440993) (lf 936839987327336486) (lf 3020005387)) (node (lf 29140480991253) (lf 9150449838557864919070) (lf 29140480991253) (lf 29140480991253)) (node (lf 16175079633) (lf 9150512907644345892928) (lf 16175079633) (lf 16175079633)) (node (lf 62129856913457) (lf 765688906225369100) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 253975) (lf 900827138461597726) (lf 1044938479454978096) (lf 253975)) (node (lf 172631513350186) (lf 8855301938875533361192) (lf 172631513350186) (lf 172631513350186)) (node (lf 1810643) (lf 9371954909019137376334) (lf 1810643) (lf 1810643)) (node (lf 8523800691) (lf 801728704534691860) (lf 8523800691) (lf 8523800691))) (node (node (lf 810740302977712260) (lf 1144021519950659638) (lf 129755123646526) (lf 810740302977712260)) (node (lf 46734143692805) (lf 1008918473160097836) (lf 46734143692805) (lf 46734143692805)) (node (lf 1876069) (lf 116011094540324) (lf 1876069) (lf 1876069)) (node (lf 2089087) (lf 134150351650836) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 765702100364902436) (lf 4630585349)) (node (lf 7449485351) (lf 756691601769955358) (lf 7449485351) (lf 7449485351)) (node (lf 8707854107422429315212) (lf 8265042165009354391606) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727060930661) (lf 882808890184990728) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9597722761) (lf 3195245) (lf 96768432144426) (lf 9597722761)) (node (lf 134702859460757) (lf 927828390294700062) (lf 134702859460757) (lf 134702859460757)) (node (lf 974937) (lf 9372062987713613070400) (lf 974937) (lf 974937)) (node (lf 132507191877809) (lf 97865930522636) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10330573028832359645192) (lf 864783498371137576) (lf 103366038847538) (lf 10330573028832359645192)) (node (lf 4362592287) (lf 1080956277062533160) (lf 4362592287) (lf 4362592287)) (node (lf 8389402717) (lf 9372026976508780085344) (lf 8389402717) (lf 8389402717)) (node (lf 66528440393833) (lf 747678905762365460) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1035927981061849222) (lf 1116998271643877440) (lf 134156257230956) (lf 1035927981061849222)) (node (lf 15503843527) (lf 1080987063388209196) (lf 15503843527) (lf 15503843527)) (node (lf 15906676933) (lf 116010288349232) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 1062940782262845478) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3260747) (lf 846774597486788644) (lf 1105927)) (node (lf 4362477613) (lf 86867056099358) (lf 4362477613) (lf 4362477613)) (node (lf 8781650092566125265038) (lf 1080963973643927606) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080994218402152652) (lf 6051198665889813790732) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 11879587977) (lf 3449251) (lf 1044938479052324906) (lf 11879587977)) (node (lf 105015642841239) (lf 9372026940224896368670) (lf 105015642841239) (lf 105015642841239)) (node (lf 1728663) (lf 9150593976835685220424) (lf 1728663) (lf 1728663)) (node (lf 16577880243) (lf 9002866868873060663308) (lf 16577880243) (lf 16577880243))) (node (node (lf 10551960982613777367054) (lf 123156241842220) (lf 134153036005432) (lf 10551960982613777367054)) (node (lf 140200551833759) (lf 1116991671687872556) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 122608164110348) (lf 1843423) (lf 1843423)) (node (lf 8523849851) (lf 9002803822876323872788) (lf 8523849851) (lf 8523849851))) (node (node (lf 57728185999397) (lf 112155823800355) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 9150404814656219037748) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 1728568) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490073) (lf 96767761121328) (lf 3490073) (lf 3490073)))) (node (node (node (lf 11342520453) (lf 3539285) (lf 12617809956) (lf 11342520453)) (node (lf 3691421747) (lf 7084369466302363254814) (lf 3691421747) (lf 3691421747)) (node (lf 14027448525) (lf 900825484228100160) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735783) (lf 1062937482385784844) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013756563) (lf 3473791) (lf 134151828045866) (lf 12013756563)) (node (lf 66524816023607) (lf 7084360464600666636328) (lf 66524816023607) (lf 66524816023607)) (node (lf 8120901705) (lf 8855446073854818779212) (lf 8120901705) (lf 8120901705)) (node (lf 139104933028083) (lf 846773496498749454) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 123158188531870) (lf 1116999922052169780) (lf 1044949475376562256) (lf 123158188531870)) (node (lf 106115691323553) (lf 105558753935404) (lf 106115691323553) (lf 106115691323553)) (node (lf 106994141370981130044981282) (lf 1062965520469164052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1711436586065690716) (lf 1062952876085444628) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 792726454291169416) (lf 123151745450019) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 8634004080183119200394) (lf 9371846808334429126708) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 136904835915977) (lf 15839518828) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309861) (lf 134151156957240) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1138823) (lf 3424567) (lf 15570567272) (lf 1138823)) (node (lf 26941055082509) (lf 1117015865977405536) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510062301381) (lf 9372062981116543303732) (lf 121510062301381) (lf 121510062301381)) (node (lf 109412288176133265261412394) (lf 7010510420318724866056) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13758472325) (lf 3539297) (lf 12617826342) (lf 13758472325)) (node (lf 64325255864357) (lf 900806792530427934) (lf 64325255864357) (lf 64325255864357)) (node (lf 679955) (lf 1080969471202066496) (lf 679955) (lf 679955)) (node (lf 62129722499121) (lf 9002776796880513089548) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671546515) (lf 927848736225869854) (lf 12617908272) (lf 10671546515)) (node (lf 12886450356) (lf 7527172394363048755240) (lf 12886450356) (lf 12886450356)) (node (lf 2056415) (lf 1080987063388209236) (lf 2056415) (lf 2056415)) (node (lf 7986798647) (lf 1071944682177413140) (lf 7986798647) (lf 7986798647))) (node (node (lf 1026919682161262724) (lf 918841539252813888) (lf 8707800059272789360708) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 1144026463994478636) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 1062965521542905892) (lf 7047258149) (lf 7047258149)) (node (lf 14093884494345342271550) (lf 90170691354660) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630683653) (lf 3522881) (lf 9002776810074652622884) (lf 4630683653)) (node (lf 2886000655) (lf 7379454321087469649950) (lf 2886000655) (lf 2886000655)) (node (lf 61028197556295) (lf 918834385179476022) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 12617580552) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10805698697) (lf 3457393) (lf 8707664936990316838954) (lf 10805698697)) (node (lf 1098981675319574676) (lf 9371873817837565493278) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 778311) (lf 8855355999663247949896) (lf 778311) (lf 778311)) (node (lf 132506789224625) (lf 1071933684510556172) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10671579275) (lf 98966985670700) (lf 11945836594) (lf 10671579275)) (node (lf 4228309023) (lf 9150593959243499175976) (lf 4228309023) (lf 4228309023)) (node (lf 761941) (lf 9298276037806919712880) (lf 761941) (lf 761941)) (node (lf 13872496543863466164280) (lf 6567806583544469602324) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 22542605918217) (lf 1144021520621748288) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535120453701) (lf 1117024657037197356) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369543845) (lf 950363986791481392) (lf 15369543845) (lf 15369543845)) (node (lf 3547567) (lf 801734202898137130) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 97867541135396) (lf 9597689991)) (node (lf 7583834161) (lf 1134993975837818910) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412365) (lf 8855446061760190873654) (lf 53331750412365) (lf 53331750412365)) (node (lf 1957999) (lf 666609714423037964) (lf 1957999) (lf 1957999))) (node (node (lf 792721504878035080) (lf 3219847) (lf 12617859114) (lf 792721504878035080)) (node (lf 855784546461073558) (lf 810740295393443880) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2023623) (lf 9298276015816687157320) (lf 2023623) (lf 2023623)) (node (lf 68727597867123) (lf 129751768203276) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 105014166282383) (lf 136352529055788) (lf 1044949469739221048) (lf 105014166282383)) (node (lf 1144019871287656606) (lf 900819985864507436) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1843297) (lf 14161117196) (lf 1843297) (lf 1843297)) (node (lf 1007731) (lf 7010564470111323176980) (lf 1007731) (lf 1007731))) (node (node (lf 57727649128457) (lf 1008918479804039244) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 7527136372163099492404) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129454227529) (lf 134154580099188) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440925) (lf 1071953479075741744) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1006739467) (lf 3473751) (lf 9003074047650059616292) (lf 1006739467)) (node (lf 133602945179827) (lf 819741999237611550) (lf 133602945179827) (lf 133602945179827)) (node (lf 132506252353743) (lf 9298059838636526469184) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203773452495) (lf 6567779557548658819084) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 172037) (lf 13086916643) (lf 9002812845468741419056) (lf 172037)) (node (lf 35737953542185) (lf 9371756729744811786280) (lf 35737953542185) (lf 35737953542185)) (node (lf 16711950553) (lf 9372026965513663807564) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028021) (lf 855787292823371790) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 417827) (lf 878307492667850806) (lf 1062977068025610344) (lf 417827)) (node (lf 106115624304800) (lf 1135012667535654956) (lf 106115624304800) (lf 106115624304800)) (node (lf 1876163) (lf 122607358967856) (lf 1876163) (lf 1876163)) (node (lf 139105067245757) (lf 8707718968091217477652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1044931881915941000) (lf 131948912214051) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 59928551710789) (lf 9371864822732938641460) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388457) (lf 846753704886501384) (lf 132506789388457) (lf 132506789388457)) (node (lf 3391789) (lf 127555966599272) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335435) (lf 3359035) (lf 16375873652) (lf 1335435)) (node (lf 11068532859376786292772) (lf 1135030264486920288) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 130306960629957) (lf 864791189650931766) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 792708304966385672) (lf 16846282987) (lf 16846282987))) (node (node (lf 5301723143) (lf 3309923) (lf 114360350015526) (lf 5301723143)) (node (lf 103915996995749) (lf 9298059819944828796958) (lf 103915996995749) (lf 103915996995749)) (node (lf 64327135043605) (lf 8855446067257749012544) (lf 64327135043605) (lf 64327135043605)) (node (lf 111225344864161882050265136) (lf 846773496364531724) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12282159239) (lf 107212987596830) (lf 104465416306736) (lf 12282159239)) (node (lf 1564735) (lf 8265060171711282511912) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1117024657037197396) (lf 1728667) (lf 1728667)) (node (lf 16712130791) (lf 6493992585651732906004) (lf 16712130791) (lf 16712130791))) (node (node (lf 6912663591) (lf 105558753960000) (lf 130855037943876) (lf 6912663591)) (node (lf 918844288368394372) (lf 1117005965339246636) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7852564549) (lf 1004396186532397094) (lf 7852564549) (lf 7852564549)) (node (lf 140204310388927) (lf 1062939682751217700) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 846773497975144484) (lf 11074084997)) (node (lf 7449436175) (lf 9297915704756752678942) (lf 7449436175) (lf 7449436175)) (node (lf 100949364644900102929432590) (lf 9298077847537477845046) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132507057873101) (lf 104462731952136) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 14027071631) (lf 3277173) (lf 855777391849963562) (lf 14027071631)) (node (lf 34638441930803) (lf 1134993975838146590) (lf 34638441930803) (lf 34638441930803)) (node (lf 103367511432038938879508502) (lf 9150512912042392404040) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919390896) (lf 936852085981970444) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 19059671060) (lf 105564055535660) (lf 104465550524466) (lf 19059671060)) (node (lf 8523341855) (lf 9372062974519473537064) (lf 8523341855) (lf 8523341855)) (node (lf 15101305037) (lf 666609716234977292) (lf 15101305037) (lf 15101305037)) (node (lf 13872496542763149099064) (lf 8707628896098669903892) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727649128487) (lf 109956800512067) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 1144050653250650156) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 14161412144) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 882798996190953514) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3457359) (lf 1062939679261130788) (lf 13355835527)) (node (lf 62126769446953) (lf 7527082316872943042590) (lf 62126769446953) (lf 62126769446953)) (node (lf 62128917192783) (lf 9150666024534118629430) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826572574799) (lf 9002677717688710758412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936845490254889096) (lf 3441021) (lf 107763548586026) (lf 936845490254889096)) (node (lf 1107989974220062870) (lf 918826688060948520) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1777753) (lf 9150512914241415659596) (lf 1777753) (lf 1777753)) (node (lf 68727597867093) (lf 765699907113009166) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 8191210140627843104918) (lf 878301994975412276) (lf 15972810808) (lf 8191210140627843104918)) (node (lf 1441187619047669808) (lf 1008906378532012076) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 1071979316391034894) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 16980599019) (lf 103364025581588) (lf 16980599019) (lf 16980599019))) (node (node (lf 128104447402149) (lf 1144026468625399884) (lf 128104447402149) (lf 128104447402149)) (node (lf 7181295691) (lf 8855301945472603127860) (lf 7181295691) (lf 7181295691)) (node (lf 66527500509225) (lf 14966833214) (lf 66527500509225) (lf 66527500509225)) (node (lf 3359007) (lf 855781796473192498) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11476770955) (lf 3391835) (lf 765703199876530214) (lf 11476770955)) (node (lf 1089971177462849698) (lf 9297978755151535980574) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 132505178579145) (lf 8265060184905422045248) (lf 132505178579145) (lf 132505178579145)) (node (lf 1144046262788374734) (lf 7231862344203410636812) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 5704687637) (lf 107212987269150) (lf 936845484885475376) (lf 5704687637)) (node (lf 8120639541) (lf 8855256902879259574312) (lf 8120639541) (lf 8120639541)) (node (lf 761931) (lf 1008919572671791182) (lf 761931) (lf 761931)) (node (lf 9298276040563618513076) (lf 1071960074937548814) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1466531) (lf 100066497560630) (lf 1099008064067895404) (lf 1466531)) (node (lf 1597507) (lf 109956800512044) (lf 1597507) (lf 1597507)) (node (lf 1892547) (lf 114359947386960) (lf 1892547) (lf 1892547)) (node (lf 139104664395965) (lf 8560226080294565445652) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 876587) (lf 136347495596067) (lf 876587) (lf 876587)) (node (lf 44535388872717) (lf 9371873829932193398836) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905372803241) (lf 103364831543304) (lf 136905372803241) (lf 136905372803241)) (node (lf 3457327) (lf 936853186835775550) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 7158066364012550996100) (lf 3506491) (lf 8560036937906308562980) (lf 7158066364012550996100)) (node (lf 3288686607) (lf 1144046259834699888) (lf 3288686607) (lf 3288686607)) (node (lf 8707854109071898132676) (lf 9298023804341949300790) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 96766150443016) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671480967) (lf 3228009) (lf 846773498377797674) (lf 10671480967)) (node (lf 134702322573477) (lf 8855355976573503766558) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974708232082422267924) (lf 9150666030031676768320) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192107217) (lf 96766418878476) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3825377289) (lf 1116999920575774750) (lf 9003074054247129382960) (lf 3825377289)) (node (lf 8523358271) (lf 8265069178910537269288) (lf 8523358271) (lf 8523358271)) (node (lf 9224371956932425629850) (lf 1144050653250650196) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114783975) (lf 7010501419716539875348) (lf 17114783975) (lf 17114783975))) (node (node (lf 819747502366670982) (lf 1008911876090257472) (lf 129757942218856) (lf 819747502366670982)) (node (lf 1630279) (lf 131948912214060) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 1071979318270083114) (lf 16443580645) (lf 16443580645)) (node (lf 1148553160883421374) (lf 792724804620124198) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221601413) (lf 3375433) (lf 8707655926492527198244) (lf 13221601413)) (node (lf 11142328842870677880846) (lf 864777994169057310) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 131405532684431) (lf 8855364996966898057270) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104396091597) (lf 130851011411976) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14026907785) (lf 3277175) (lf 11408965674) (lf 14026907785)) (node (lf 93696104730989123407855638) (lf 9298167906335885885470) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2023641) (lf 1080973869248577608) (lf 2023641) (lf 2023641)) (node (lf 8255365235) (lf 1098981672567603212) (lf 8255365235) (lf 8255365235))) (node (node (lf 1302559) (lf 109964249595948) (lf 104466221613112) (lf 1302559)) (node (lf 8523341855) (lf 918833285130780716) (lf 8523341855) (lf 8523341855)) (node (lf 794719) (lf 950357387305697292) (lf 794719) (lf 794719)) (node (lf 1121531563521933528) (lf 792714902036152340) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31339370061861) (lf 1117002671837872200) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135754527527676485877828) (lf 7600878312461798129716) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040911047) (lf 14161510456) (lf 16040911047) (lf 16040911047)) (node (lf 3375385) (lf 1071950180540858410) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1122313) (lf 3391829) (lf 936852087592583204) (lf 1122313)) (node (lf 16174686377) (lf 8855247890182446678046) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192777) (lf 9372062982216054931510) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826438291535) (lf 792721504743063564) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10109185075051545919507) (lf 3359103) (lf 127554758180906) (lf 10109185075051545919507)) (node (lf 3825655861) (lf 1116985074618040360) (lf 3825655861) (lf 3825655861)) (node (lf 729173) (lf 1080976068271833164) (lf 729173) (lf 729173)) (node (lf 68727329169461) (lf 846766899428884494) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12953329823) (lf 107214463991860) (lf 936856487249707076) (lf 12953329823)) (node (lf 1441187619047669808) (lf 1144014369366392876) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764448) (lf 116008409301012) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 2072701) (lf 1044916484390191124) (lf 2072701) (lf 2072701))) (node (node (lf 97318121808009) (lf 1080977173353726030) (lf 97318121808009) (lf 97318121808009)) (node (lf 15772262603) (lf 900818887158333492) (lf 15772262603) (lf 15772262603)) (node (lf 108807751488355205353373736) (lf 13959323728) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3490079) (lf 104464342564920) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11476885643) (lf 3539291) (lf 846773498109362214) (lf 11476885643)) (node (lf 1482805) (lf 7600923336363444011038) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 9371864829330008408128) (lf 16174948557) (lf 16174948557)) (node (lf 62129856946281) (lf 846767998806310924) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 98966046916740) (lf 878301993499017246) (lf 11811618864) (lf 98966046916740)) (node (lf 8120639529) (lf 7527136365566029725736) (lf 8120639529) (lf 8120639529)) (node (lf 1007699) (lf 1144027563506171982) (lf 1007699) (lf 1007699)) (node (lf 1135043461982748852) (lf 129751902421006) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88255274378863047984037892) (lf 1008913531129298998) (lf 8560172060188781084734) (lf 88255274378863047984037892)) (node (lf 1630403) (lf 1135017065582231596) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 950356289404665892) (lf 1925283) (lf 1925283)) (node (lf 1139548161054572732) (lf 127553281785876) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 128654337392778) (lf 138546787287075) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344237589254090412032012) (lf 1135006070466052148) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9150666052579048063144) (lf 6125057697579801018376) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227955) (lf 936856485370658884) (lf 3227955) (lf 3227955)))))) (node (node (node (node (node (lf 1204357) (lf 3522869) (lf 1071971071261786192) (lf 1204357)) (node (lf 24741897609229) (lf 139646433132611) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 9371954894725486215220) (lf 130305886871749) (lf 130305886871749)) (node (lf 7315742795) (lf 90169080578056) (lf 7315742795) (lf 7315742795))) (node (node (lf 5167751181) (lf 3473761) (lf 1044926379994841126) (lf 5167751181)) (node (lf 64324987412517) (lf 9298023791147809767454) (lf 64324987412517) (lf 64324987412517)) (node (lf 8855446076609906966728) (lf 9298086860234290741312) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856716849) (lf 846770197829599244) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 188423) (lf 918823944785068062) (lf 1062952877964492848) (lf 188423)) (node (lf 172631513251882) (lf 9150449844055423057960) (lf 172631513251882) (lf 172631513251882)) (node (lf 1810635) (lf 9372026966613175435342) (lf 1810635) (lf 1810635)) (node (lf 7986896951) (lf 87970862792724) (lf 7986896951) (lf 7986896951))) (node (node (lf 1026919682362613922) (lf 900825489529700416) (lf 130854635290686) (lf 1026919682362613922)) (node (lf 97926681079912863791333380) (lf 1080976068271767596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 122608164306980) (lf 7315726437) (lf 7315726437)) (node (lf 14093884496544902529118) (lf 765702107344224292) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 846770199440212004) (lf 2483134469)) (node (lf 4228259855) (lf 6641584558137745408030) (lf 4228259855) (lf 4228259855)) (node (lf 8707854109071898083468) (lf 8855337975369133785142) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727060930637) (lf 936852085713534984) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10805698701) (lf 3342701) (lf 801734195918815274) (lf 10805698701)) (node (lf 134702322458773) (lf 8265069173412979130398) (lf 134702322458773) (lf 134702322458773)) (node (lf 729111) (lf 9372081002112122585152) (lf 729111) (lf 729111)) (node (lf 132507057856721) (lf 103363488710668) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261056277933637640) (lf 878307491728326696) (lf 936846584397103154) (lf 1261056277933637640)) (node (lf 8523358271) (lf 1134999473396285480) (lf 8523358271) (lf 8523358271)) (node (lf 794717) (lf 9298276029010826690656) (lf 794717) (lf 794717)) (node (lf 66528440393785) (lf 7010510426915794632724) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1384489) (lf 1116999922857476160) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 1117015860944044076) (lf 13893165191) (lf 13893165191)) (node (lf 15906676901) (lf 122607358115888) (lf 15906676901) (lf 15906676901)) (node (lf 3293443) (lf 1071947981517602854) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 7010564478907416199204) (lf 1006706695)) (node (lf 7583703085) (lf 1008893184392396830) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092016033906830) (lf 1116992771199762486) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1135039063399416012) (lf 6272559594774731063308) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 14027071625) (lf 3506553) (lf 1062952877561839658) (lf 14027071625)) (node (lf 135802505322675) (lf 9298275992726942973982) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827015) (lf 9371954905720602493000) (lf 1827015) (lf 1827015)) (node (lf 16846315699) (lf 104463000387596) (lf 16846315699) (lf 16846315699))) (node (node (lf 88521357615255) (lf 123158389325868) (lf 1540152) (lf 88521357615255)) (node (lf 105565935550622) (lf 1135006070465789996) (lf 105565935550622) (lf 105565935550622)) (node (lf 1827023) (lf 950363984375562252) (lf 1827023) (lf 1827023)) (node (lf 8389615723) (lf 96766955749396) (lf 8389615723) (lf 8389615723))) (node (node (lf 57727112224777) (lf 112161125466188) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 9297978767246163886132) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 1826872) (lf 1908841) (lf 1908841)) (node (lf 3522841) (lf 103365905481776) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13490004101) (lf 3359063) (lf 8707718976887310499876) (lf 13490004101)) (node (lf 3691405331) (lf 7379517371482252951582) (lf 3691405331) (lf 3691405331)) (node (lf 123709085573321) (lf 8265042170506912530496) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 10738565132) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 801737494453698608) (lf 7748434236364146507923)) (node (lf 3825655849) (lf 810740297540993064) (lf 3825655849) (lf 3825655849)) (node (lf 729161) (lf 9298167931624653324364) (lf 729161) (lf 729161)) (node (lf 136905641320629) (lf 96766553096206) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 303139) (lf 1135006073083625524) (lf 1062963873886077008) (lf 303139)) (node (lf 106115557105825) (lf 1008911876090232876) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892581) (lf 14161182740) (lf 1892581) (lf 1892581)) (node (lf 14020088513050675347548) (lf 1071960075340202004) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1044931881915957412) (lf 123156241842260) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1679437) (lf 918833285667848244) (lf 1679437) (lf 1679437)) (node (lf 136904835915945) (lf 15972810835) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326245) (lf 1310776) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1204359) (lf 3506487) (lf 1099008062188847212) (lf 1204359)) (node (lf 59926672416805) (lf 1135030259721961507) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 7379562420672666271798) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040960235) (lf 8560036922513145774088) (lf 16040960235) (lf 16040960235))) (node (node (lf 112159649513604) (lf 3162467) (lf 8707718977986822127654) (lf 112159649513604)) (node (lf 64325255864341) (lf 8265042151815214858270) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728707) (lf 1116998268757901376) (lf 1728707) (lf 1728707)) (node (lf 62129454063665) (lf 93467883945996) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282159251) (lf 86867056025630) (lf 7231979457584931782704) (lf 12282159251)) (node (lf 138551351550132) (lf 8265042157312772997160) (lf 138551351550132) (lf 138551351550132)) (node (lf 1826971) (lf 1117015860944044116) (lf 1826971) (lf 1826971)) (node (lf 113039213253971786519593014) (lf 1098966279941685268) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1368103) (lf 927848738507571264) (lf 114362363281476) (lf 1368103)) (node (lf 112713432342661) (lf 113255335444524) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 1062972118612672548) (lf 7852630117) (lf 7852630117)) (node (lf 115457101795695841518534718) (lf 103365100175396) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 93469494558756) (lf 4630814725)) (node (lf 7449436199) (lf 756691604454309918) (lf 7449436199) (lf 7449436199)) (node (lf 100949364644900102929465414) (lf 8265060179407863906358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016824881924623630630956) (lf 7231979435594699227144) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11879440521) (lf 3482023) (lf 9002812842170206535722) (lf 11879440521)) (node (lf 1098977826827436180) (lf 1008893184392724510) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974919) (lf 9298077857433082495048) (lf 974919) (lf 974919)) (node (lf 1085498367919587536) (lf 1098955282677432332) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 86871821664394) (lf 107214463729708) (lf 1062952878098710578) (lf 86871821664394)) (node (lf 8523341879) (lf 9298167911833444024360) (lf 8523341879) (lf 8523341879)) (node (lf 8389369933) (lf 9372081028500401651824) (lf 8389369933) (lf 8389369933)) (node (lf 13872496543863466033208) (lf 765693304271880212) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 57727112241189) (lf 918844288233209928) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259987013) (lf 1135039055815114796) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449944167) (lf 1004407182319927344) (lf 7449944167) (lf 7449944167)) (node (lf 3178761) (lf 93469226237994) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 103365099323428) (lf 10134560903)) (node (lf 35737416605737) (lf 1144001175226777630) (lf 35737416605737) (lf 35737416605737)) (node (lf 62127843434573) (lf 9150593966940080570422) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129856929871) (lf 846758103201513484) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 936836692953890952) (lf 3375485) (lf 8707718980185845383210) (lf 936836692953890952)) (node (lf 1107989974220161190) (lf 819747494782402600) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1630359) (lf 9372062992111659581512) (lf 1630359) (lf 1630359)) (node (lf 66528306159701) (lf 134149814779916) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 105014032031895) (lf 138549404860460) (lf 15570108472) (lf 105014032031895)) (node (lf 139650796011678) (lf 918834384642424876) (lf 139650796011678) (lf 139650796011678)) (node (lf 12986944728738600517712) (lf 1004396184921784334) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1007723) (lf 8707664924895688933396) (lf 1007723) (lf 1007723))) (node (node (lf 57728185999369) (lf 1080976073842098252) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 7600923348458071916596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642313) (lf 1728700) (lf 66528037642313) (lf 66528037642313)) (node (lf 3473693) (lf 11812470832) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2885787659) (lf 3490135) (lf 129753378816036) (lf 2885787659)) (node (lf 133602810945683) (lf 8264961087021922041886) (lf 133602810945683) (lf 133602810945683)) (node (lf 15101206735) (lf 9371846814931498893376) (lf 15101206735) (lf 15101206735)) (node (lf 9372026984762366017742) (lf 738667308461096972) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 434197) (lf 756691601501478942) (lf 97868346441776) (lf 434197)) (node (lf 4362543157) (lf 7084369471799921393704) (lf 4362543157) (lf 4362543157)) (node (lf 16711885001) (lf 9298276018015710412876) (lf 16711885001) (lf 16711885001)) (node (lf 136905641205941) (lf 882808890587643918) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1351843) (lf 900827140072210486) (lf 1071984267280367720) (lf 1351843)) (node (lf 869299194305052832) (lf 1144019866924613676) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1876131) (lf 10738196536) (lf 1876131) (lf 1876131)) (node (lf 139105067180221) (lf 104463537258516) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1400875) (lf 131952334995540) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 927840484922605620) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899593) (lf 7231754255613330292744) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457325) (lf 129754989854828) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597579) (lf 3391803) (lf 6494001601647080685604) (lf 1597579)) (node (lf 11068532859376786292748) (lf 1144037463741677664) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 121509793800333) (lf 8265006136212335362102) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 846773496096096264) (lf 16040943819) (lf 16040943819))) (node (node (lf 5301854223) (lf 3342691) (lf 8781695105466144456742) (lf 5301854223)) (node (lf 103915996995733) (lf 9371846796239801221150) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974726248130400632900) (lf 9150593972437638709312) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 7010555458514021908492) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 819742003734659206) (lf 1008895937332641822) (lf 107763951239216) (lf 819742003734659206)) (node (lf 4362592311) (lf 8855355982071061905448) (lf 4362592311) (lf 4362592311)) (node (lf 2056395) (lf 1135039055815114836) (lf 2056395) (lf 2056395)) (node (lf 16712130743) (lf 6567779561946705330196) (lf 16712130743) (lf 16712130743))) (node (node (lf 88859811120682653817520134) (lf 107215269298240) (lf 8781695128555888640080) (lf 88859811120682653817520134)) (node (lf 8412634141899923931268) (lf 1135020364117164076) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 116011094556710) (lf 7852564517) (lf 7852564517)) (node (lf 1148555360443678942) (lf 1098968479770247204) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221568645) (lf 3260741) (lf 7010555471708161441828) (lf 13221568645)) (node (lf 7449403407) (lf 9371702681051725103134) (lf 7449403407) (lf 7449403407)) (node (lf 100949364644899552838074382) (lf 9371864823832450269238) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127639757) (lf 8560172030501967134728) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14027202703) (lf 3309941) (lf 1044928579018096682) (lf 14027202703)) (node (lf 31339772796967) (lf 1144001175227105310) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777875) (lf 9298086864632337252424) (lf 1777875) (lf 1777875)) (node (lf 1085498367650955440) (lf 1044938477039058956) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 19059671052) (lf 105557613084716) (lf 9003074055346641010738) (lf 19059671052)) (node (lf 4228309023) (lf 819754091852234796) (lf 4228309023) (lf 4228309023)) (node (lf 16980386013) (lf 950340894631034892) (lf 16980386013) (lf 16980386013)) (node (lf 1121531563521933528) (lf 9002776801278559600660) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31338833174537) (lf 109964249694280) (lf 31338833174537) (lf 31338833174537)) (node (lf 44535120437257) (lf 1144052852273938476) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 14966718512) (lf 15638257863) (lf 15638257863)) (node (lf 3195149) (lf 936842191719497770) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208417415) (lf 3490127) (lf 1098968476816965668) (lf 11208417415)) (node (lf 11216124835161333661736) (lf 7600869293167915466782) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750395977) (lf 9298239977124063477814) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523751535) (lf 81373255860236) (lf 8523751535) (lf 8523751535))) (node (node (lf 936845490254872712) (lf 3473789) (lf 8560226092389193351210) (lf 936845490254872712)) (node (lf 9076653868811560468630) (lf 92364614238248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 9298086866831360507980) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867061) (lf 792721504877281294) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8191210140627843104910) (lf 864790095440904244) (lf 16375513144) (lf 8191210140627843104910)) (node (lf 1441187619047669808) (lf 1080963973643681836) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 123709622460577) (lf 950349691261059092) (lf 123709622460577) (lf 123709622460577)) (node (lf 17114816755) (lf 855765297222058004) (lf 17114816755) (lf 17114816755))) (node (node (lf 97318121824393) (lf 113260637093966) (lf 97318121824393) (lf 97318121824393)) (node (lf 7181262859) (lf 9150449850652492824628) (lf 7181262859) (lf 7181262859)) (node (lf 108807456308923179341512744) (lf 1062965523690389572) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3408159) (lf 1071954578587369522) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624254603) (lf 3440987) (lf 846770199574429734) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 9371765731446508404766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14027432137) (lf 8855355995265201438784) (lf 14027432137) (lf 14027432137)) (node (lf 1144046262788341966) (lf 8707601870102859120652) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 98966046916740) (lf 810737553727979550) (lf 1044931877552980016) (lf 98966046916740)) (node (lf 4362543145) (lf 9150404808059149271080) (lf 4362543145) (lf 4362543145)) (node (lf 1007709) (lf 1080977167783460942) (lf 1007709) (lf 1007709)) (node (lf 1135043461982863540) (lf 12617629710) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1351717) (lf 107214598209590) (lf 15839232108) (lf 1351717)) (node (lf 565315) (lf 1008916274136809516) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 130852622024787) (lf 1892515) (lf 1892515)) (node (lf 139104127525053) (lf 8707800032884510294036) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11476942986) (lf 136350381572180) (lf 11476942986) (lf 11476942986)) (node (lf 59928820162573) (lf 1008905279020630068) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789159081) (lf 1044923083607834632) (lf 132506789159081) (lf 132506789159081)) (node (lf 3211569) (lf 1062953976402378814) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 872488965) (lf 3522875) (lf 91270471270436) (lf 872488965)) (node (lf 7449485355) (lf 1135043458626453624) (lf 7449485355) (lf 7449485355)) (node (lf 8117504253868195217548) (lf 9371810780636921724982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 7010564463514253410312) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13892706439) (lf 3309929) (lf 7010555475006696325162) (lf 13892706439)) (node (lf 134702322573461) (lf 9150503881753393463326) (lf 134702322573461) (lf 134702322573461)) (node (lf 729171) (lf 9298239982621621616704) (lf 729171) (lf 729171)) (node (lf 132507192107185) (lf 846774595876175884) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1261038683465875464) (lf 1134996726899245086) (lf 129754184122416) (lf 1261038683465875464)) (node (lf 4362592311) (lf 8855364989270316662824) (lf 4362592311) (lf 4362592311)) (node (lf 1810525) (lf 1144052852273938516) (lf 1810525) (lf 1810525)) (node (lf 17114783927) (lf 8707601874500905631764) (lf 17114783927) (lf 17114783927))) (node (node (lf 1035927981128999074) (lf 1008913531800387648) (lf 130857453863016) (lf 1035927981128999074)) (node (lf 5302198343) (lf 136347495596076) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 14161362986) (lf 15638241477) (lf 15638241477)) (node (lf 9408965512754617893054) (lf 103365234393126) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3408201) (lf 9002803831672416895012) (lf 11074183301)) (node (lf 11142328850567661961230) (lf 900806791724892190) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 8781650092566125297862) (lf 9150512902146787754038) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104127590605) (lf 639588116658765836) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11879587981) (lf 3375481) (lf 855787294702420010) (lf 11879587981)) (node (lf 93696104703966975552176150) (lf 9371954882630858309662) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1777815) (lf 1117002666804412488) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 12617613324) (lf 16846332147) (lf 16846332147))) (node (node (lf 1288081172555022350) (lf 113262784528428) (lf 127555966140472) (lf 1288081172555022350)) (node (lf 106115691372703) (lf 98961684070444) (lf 106115691372703) (lf 106115691372703)) (node (lf 778319) (lf 116007872430092) (lf 778319) (lf 778319)) (node (lf 136905708339416) (lf 846773496901402644) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 26940786647049) (lf 1135017070347386952) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135164195684672269221896) (lf 819754093865517108) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16040911015) (lf 114354779979832) (lf 16040911015) (lf 16040911015)) (node (lf 3408153) (lf 1098971778305130538) (lf 3408153) (lf 3408153)))) (node (node (node (lf 4899282953) (lf 3424597) (lf 1044938478649671716) (lf 4899282953)) (node (lf 16174817457) (lf 9150395795362336374814) (lf 16174817457) (lf 16174817457)) (node (lf 114912858317001) (lf 9372080996614564446262) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523735119) (lf 87970325921804) (lf 8523735119) (lf 8523735119))) (node (node (lf 10134659219) (lf 3383707) (lf 9003074050948594499626) (lf 10134659219)) (node (lf 66524279136309) (lf 1134999473395957800) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510288969) (lf 1117004865827668044) (lf 6510288969) (lf 6510288969)) (node (lf 112434676557187077582389300) (lf 846767998940528654) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 15100813471) (lf 1008905283517022260) (lf 1044942878306795588) (lf 15100813471)) (node (lf 175926222979120) (lf 900825483422728236) (lf 175926222979120) (lf 175926222979120)) (node (lf 1013431976714698912) (lf 116011094409236) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14020088513050675347548) (lf 1062930883168108564) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104984289445) (lf 1117005970372755534) (lf 128104984289445) (lf 128104984289445)) (node (lf 13758980235) (lf 8265042163909842763828) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803303) (lf 1071984262045827155) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522847) (lf 114359947362360) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13624500363) (lf 3318163) (lf 7674638259462424887334) (lf 13624500363)) (node (lf 31339638579237) (lf 864777995511398430) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353737) (lf 927847081992372288) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 91268860657676) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12080816260) (lf 864780749256523806) (lf 855787295105073200) (lf 12080816260)) (node (lf 94300641436780481776877608) (lf 7600923341861002149928) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1007691) (lf 8855446074954330406990) (lf 1007691) (lf 1007691)) (node (lf 2023543) (lf 738678309751390228) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414891845003001860) (lf 1116992774085738550) (lf 8781587032269226901566) (lf 88255274414891845003001860)) (node (lf 1663171) (lf 1144024264971190316) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 1004399484933111844) (lf 1990851) (lf 1990851)) (node (lf 1139548160517701820) (lf 9003074038853966594068) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 128654337392778) (lf 138549404860500) (lf 128654337392778) (lf 128654337392778)) (node (lf 100344827885064449117683724) (lf 1144013269855010868) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8855486620552901755048) (lf 6493992579054663139336) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3277107) (lf 1062957274937262148) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p40184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c6e27192cf0aa54c66078852d02694c5e276931595ae4c2456c531382464c4609a930fa4d21efa986c10524ae0502985d1bd02454c2629091ab260f220c46987cb26054c160829298a60703c409a530186223fca97fc5370ef949ce2f49272a5fb1f5446f882306b5476e2d9859b23b54bee2538552a5f320bc44652f78b8e1cfa97ac24d22194bce079849aa5e31b2c97052ef8dce1bbc2c152ed849a0d7296fc7130a921b94375875125bd4bae2a1833102814ba60789279891249e2973c73f0b3a1bea972c7dd0606222c40e52e39106234c46892e18e921d8a96fc79725bb19843328582a5ab150496a52db91be2202940c54125014b662a5833f25af044c0aa52d58aa6220446f92818faa237494052838a664a0a969c12d0132054a943c4dd09124a1a968d285093520464178810a59f0d64966c889111620aa965c1230f7a4b2646f92c78faa0502962c4ef0be61cfa961d28910b94b061f78500a57f220495ec8df11b94aee29c863d0efd4ae62a0870b06461e2295bc5410e160cec3c452b5867a0502941c32925054ace2f986b6a56349ec56b52af89c6154a956c7892557237446f92a990460d62953c6570f154a963a48543021609941968303102e234c3eb8140a547151493e52a1849a0d6a94fc3a107994a7642b8762a537234c46852998a860c6c0a0529791aa4a4424d529590ba234c41f52938ec6215c8d55291918a217a947c48909ae126c2ee91aaa51b15043a292590f124a2e468928991a62382943c49b02464a1642e88d30f7d4a0e2a0874524b2234446987d711c24a060a084b30f1149fe42e88d30fad49f62769266a4f714b424486cb09ba03c493cc49b10be23143e68134a4ef16cc3cb52758ec6154c42bc85711a149ce38985490bbe160c3ac86610f2d49c637286eb0b0549be44587dca4db1c5c39d526ba39e04d2934c8d30f95499e29b855ca4cb134439d52639112222c4635261864219fc1ac925f8faa497646f8822a4b715243898798a4b31d143b15257826a49563ea925391be1f220bec12d02a900be017817ca4a30bec27481268b8701d433b45c18b861704269524f8c3219c2926c71f0f3122e60b885c31171492e01c808ea493222c3e252478b3617f2922c59b0c8907f60b981fca487184c0fec07503f9484e90987e0a44316e491052418b7e19c291fc07d0a3948f627784d2a40b16fc30c9205034948ee30981f8a46b05d491a52398b72076490a51eb897612f48f552378b6619c291ac0e3053e47f2919c717246313bc2fc873ca45f01e40fd438b86ee0fe41c5483990fe20e2916c08f2457102c20d851ca453038c01c80f687130ddc24a8388a44f0c6c18b8a50a44b16742ff51db8d3617fa317c6090b2618ba45cc05903451ea602091da8e831ea445c47398e7212f43a0489d91762272911c60f0c85488602981a48f6f23343db521f8a721df290ec3410ce11e863d08000a437186c28e52198eee1dbc701439b86f610641cd47c782de00fc150818c880f1054203851c8f5b1eb43e348b58a2e108a3bdc77b0a121e0a41bc37b073520c602c84d28ff716cc2ff47a5906e22a445a47a381b61aec0b68831106e1e8c3d287fb116a09ac17586e0a42f05bc01d8184a42b014c0d05213919a1fda907c19d033e003490751fb82de47ea325c16f0c95229e3d488a68fd3232c3f448a3914618c244bc5650f52225a02ac37d00aa10f42de83a8a423045416a520783a205bc90881890ace15a49035211800600140d0920f8ae207ea3ffc7a50ffd48360b782950c95482e1bd80430b5a0e5a904c37b008616b41cc52078342481600681fa884f12fc16a4421884e141c210520387be108a3dcc87f0f7120d645d8834a40305bc02185ad03111f8e45d87e2a3ff187403f81fca3fb1b0413c51fb8b561b0413c80070319192e1398275000e15ac0c646478c8e15a432551f991be1f528fbc6c1053a1be28aad19f0e5245528facadd0ba62dea8f9c5830cce19128f8c07903ff184c0ff51ef8b7e183c33c51ed86ba230c4628826a3d715142ab87970a2e10fa421c8af108518162a284eb0902156a301c6050ace180a702c1b5035238128f4c54509da15728f3c54508c20f6c22051cd8a8e47328f2c6190ce5478e6a38d4909a5478630d81faa3bf476433751dda366056c1e7c12d00390f261e784bb0791476e1bd85a90735476630b86150a39177644185db91a621722b1c5dd0ac6176a8ebc52d0932475609991d390be23143e651d18a4e04cc2a891cf8f96215e469888287fb0f4c1fe47ab8f56215a8e5c4eb0a8a119c8e585070ab1117e2a383a107b6117c22051cd874211128e5c3a10a8a119c22051c98a8a11cc29a8558a38f0f6c20e51c58d8e09e28e1ce091c2a06e470d46778c3207fa33ac6770ae219d28e0c54309d2041417d8145237f049c8dec7d511be1ef28ddc71f069546e63c491b78fba222c47351b580fa07f28d9c10d0256056a8d8c59d0bf50bc61788358a35f18dc31f85828cff150c33f496584ca0af24b1c96512c6160a8d6c4e905d61cba33fc321234d13ce341867f22d9128624484a109e6126a8d5c53d09ae14842a951a9a352306c16e8bd6a3530bbc1718bc4a34f042c0a04e7589c6153a701c07300ee147213bc0e304ed37be0b3817c804f380c01380231bdd380e73a801f1c05) (ReplayFast.packedGroup 6 0x1ef456fc12315bb03c45b24ad784920d7a3fac2f90fe92b460c882c0944b11a48e647f584920d723eec8af0fe91f163ee8add15ae4c549d28161144a04143e28adf0a662b349b98ae0959b1d2438093c68f8b4c5456b93a502c228942a181050fba2b742748ad106c61f1418593b1159a2b8417a80ef066a4b2a9e2c31b05f64f52568d31515ae1f149e28ae115a205841a093b1144a2b7c082853326e74bac3ea88df119e4dca568cad10fba2b7417d93d1144a4f5e18d93d5820a4f4e1ac925f25314f465688319278a2b843e293b3868a456a178c2f127664f3e94d8824a79b14cc077936d261e048a9e2d31515ae1f7456e8701278a058451293cb820a4f263a593c7866a46e62a091b8a78b2b443ee8add278715043a582fb27554f062748533091203c436a849b27274e4c39752ad8a824ab29d6c48901e24eb29dfc4e10a7a149c2a9888111be2374380874b277b0ccc3c453bb8d961dea9dcc3191112222c41592a0a70314f4292874527012b5e3ee8add27722b7c9cd8ad6a7733fcc98a8545274a1f7456e9267061613545668ad7059f03d429686db24f10b3616684d1059d4ede3e8888b11b14ed629680f1020a4a1a9d9c7490dae1d8a8dcd1b902814ec638f9374a6e71f7456e87c50e3e0d049b993758a924dd29b9cadf0e924dca9d7c489275b1b5424d539b8a664e6a9d5c701063a4ab29d4c141274f497c1ae53a595a21f7456e82fb15ae14b407881350f96234c412939ca74749741ad53a18a7a2b54444888b10564e7e17d939d86320d629cdc4db0daa4ba296bc50b0a064b5a9ccc6d525c14e5e46987cb02694e562a2937ea727176c460539184be0dca946c701251949d629e84e10a4a49d29c7c2bd0606202c9c6c8d3102d4e2e46f8808a71323043975387a57a22fa433c8df10ce12d29c2c7190e3a160a9bed2cd06b94de62a2847f09d615626b7c82f10592b664728855915e2152569c63d159f11f421147c5959e1f145698ad91ade2892998c0f10daa4a1a6b7c7dd15ba0bac274810b0a864cc46b74ad98fba2b740b08ad90a7a0424175933126a14dd63a8879895a72b3c3ee8add15a20b94569926114492b4e3e2937d02be2b623e2cacf0fba2b743e28a250a86042c56984d515ae0bac0788d6f824635bc3de519d81e2048a569d19d15b215149338ad2a693150c19d9348a33b150c3ee8add09c2149c2a988811adf237c3ea8adb866e469a4b2c70305be259256ac4e10a4e154a569cadf0a8a1f7456e855d0ac214d4242848115aa191c56d860315a6189c2e7919c8f8b1f7456e8acf26ea13549bc8ad909d62b4c56b810905d6122429680f102461efc469885d09322b3c08487dd15ba0bac09187c51116231c3de88df10ce1c0c6b784b5075e1cca9bccacf09aa12fc25e87dd15ba149c9bc9383267a2b829c1c53d0e061d2c19793818f124afc2a953798a4e14f456787dd15ba2b441729378a6ff12142af5375a6fe4dd45708343159e0cac7fd537f8a964df456c926726014df656787dd15ba2b449bdc2e50a7a138429393798aa62224445882b26ef0c5c1ac53758a962b3c9bb8ad924ce2b7c3a2937511be23749aa53758a96499c56f85330fba4dd456e53778a821f7456e84e10a4e154c44088df11ba0ce42a087dd15ba1c0c3a58788a6eb233c9b9c7630daa2b5a9b8c26506054d5e27285cf0e654d062a0833d254d153e26f845d0a9d4c5e050845ea56f16e42ff52b188e2111293ec53508f215623eed31715c2150493e92b126ae4d0456c84ed0e761c5c5678161144a0cec8d387dd1116239c3a592b6a6df17a49b58582a6db03bc09a52c187864ad62588120a4fb4c5c570854125624db451292b515b21514276855d24fa1cec56b851f0a6a2b7c38b848901e2137456a8745159e0cec8d387d50fae237c46987c910b621d409992c109314ad69b68a25020a4c5c57085410a4e4abc44088df0faa4ad29b6d2b10a964d0456c84ed0aba1cec56b851f01e204d43e588d311c24db29aac5410e164d529b6d31715c2150437f8717159e1d2c9aa536b8c661d543bc52818b42061a929c745066a04d49299280a6931d149a491a6a6d3237446f87c902694d9e29392aea6cb1d2c9ae536384c60b4297dc8231056237c44587d511124bec0a053618652150432b824d06b6208c46f87d511ba0504259878ca6bb0c742a0935ca6bf4abc082888d02821f7e41787dea6bb220444488df1116205446e882b060a1e2c9adc21f06b54d6629a847b0ab54d5e568931715c24ac49a08ad909da1cec38b9356a6834c5c57085410a4e4d049575357959e4d161719344a6ab0ce43c45353918a20329a8c52709c64abc091934f910a4d3646287c0a6971c543888582a69346dc95b534791a623443b253458e964aaa9a1c32726354b269648822a573237c9a152ab86464aac95c525da4ba23729a1c82306ad4c6e2a0852726354d0644188d30f964cc409a533f8cd210fa99ec5490686055428d8798a58f14f42a8888111be041419892c6a5b74b6c3ea533b8eb21d5c2c1533980724cde07b93358026023a999c4910eae1b22998c0f115ad4cbe11a9108a65b0284220532b88ca0f6c20f5329905649bc0a153278b36190a992c3d108494c8e126835ea643222c4445317a5621c4c98b873aa63f14e4922c60f0d36491298ec0e304e5)) (q (ReplayFast.packedGroup 6 0x292c18d92b8a6bb1d449268b5926ba04244139465918a1f048ce8b9ea6e74ca417b937328c72eac9d58ba6a6e70bdc9b98bb528c3138c45d53738a4e14f456a93ab1106234c3e5813501e22e8a17cc7c510120bdc9b982f90fea4b045bb8a471113139c02f8105024e46f494c47f58ea24f8c3fa8b7a85f3222496082f8a6e71f1440482f728c21d44926937328be2e9c9f8cb5506321c0c9f853738fea4dcc5bd54618f8a202444482f928bf14dc9bf42f985f22dda444c2f711124d0c5da48898a7a138456a88bb111222145bf888b118a017c2ea88c70f8250b4093544ba652291c18d87510a922e44a25540d8c66160a95cd40d0faa092495c53738a7a2b54444888b10560c649b953298a6e4de25c8c5430cd22e4412480972651513e37486f125b94eae2a0874b27550be65d38bab0baa139417c87010e960c7439988bf27b3237c2a088dd0f11469e2a292668feb14f426f87f50dfe469c17c8ad50baa2b7a8d3c7f50e3e14f45ac8317289e292c8d387d511be2204a2693d8a89f4dcc415888b111250fc9ec47f58a9214f43cc8797062a19a49ec88811112237c44587d510564dcc92687f5281b292ca278b94a7b3137c293853d15aa15442288b94a6e71fd49aecb5925a30b849ec48bb8a4e14f43a5935d0aa51ff645d87fc95bf498c3994809a6e620245b385450a6e13b42ac8481281a20245b3854526e613b429b87c516be017c56f87510e261e5ca2f86ed25a20bcc59c545f8ef21cdc2cd87fa95bf1f145af937310122d9c5b78adf0a5a2d9256fc05f09da2b7c5a5945916724db417980ef0f9a4d3408f4adf89ce0b9c0848adf0f7a517646f88dd26a950369b9880916ce4c5e27692c18a6e50ca404d3730f8a14f429384e310122da498b84ef16ca2d7c078805f08ba174c73a8885118a21043e092c0a62f1f149b9880916d251745b787510e261534a2f8b5f262e2d2c926945902ca0984186824b1f8d4c5e27185270a7a0b9c0848adf0f7a1f0446f88c50faa2214a068e75147a116c22a8b61262e2d8aa2fc5270a7a117473a888311a61f2c9b694571671517629e93671102514e46f88dd10bf1d2ca29480990122dbc2a487510e261e5c3348b6310be13bc5b28b5f08a2516a42fc713127224d496f873a9013138c4048b4b10be13bc5b28b5f091203c4a2d844908a2115c5b18b6107b614e431e841d08460e0404191d6a8b703c4979c5270a7a49ac73a485f8e2e138c293945916724db417980ef0f961f3446988c50f7e217c08f92f300be1cdc2f98b5ea8b31c5ca2bc6ed0e7520261738808a8ab237c46e94538666150495353558e964d529dfc70b277e4a269de8817a512205aa28c52727fb1d2c9fcc33525ab4b5425384a523714efe3a5832f26e14dce3e28b6b26e62d9c29b93f9277e4ff451e8b690a8a1f145b582fd02be157c3028b5f0c06017c71080c9049643da9dfc7c516d64dcc5b3853727fa28f49bfc54502be4dfa9b9c2fd09d24efc5b7945316d251449b98a3ca8a714f417e84e90ba24d9c44488851116231446387c10e6612cc56f54518ea2149c29e924d1696042456f87c1118a22142a8945116c21134a1f8b62a8a314e431e87790d964ba45b253258d2210bc3109324a89f025c0a1544d8a9219a4a25c7970f361c7c1a3544989c21d2c19a92d4a65b152c1d0846b2659511e17494458e061ccaa21c0a116c5510646987cb026d49362a58345249950fe2a5866901421e5c26692b0a77b1d2c2a093bca87b11242a589351272115c2288b6116c618f405083db02a61104211812b025a0e9ca1dc08d003950e62448498a627139c989543781de14b4a1ac6db250d50ce2a284850ab150c6296942f81e24a1aa15d42b06a94ea62a193a8a85b12cc399542b826a2b469348824901b1f64462880d15a150a62e885d516f1509e1c19190a6534ca41aa53fd89d24ff43df88d30f964c645b25425873e0f0a455c8c51155508e8ce8b9aa63f4c7c3bd54218d962e6ca0fc52d24f15076170825506b9506e3768b3ea83305bc15554178e7e16dc26954158d962e8ca09c0f524f15046389873aa81f03d409a540d8a8650048d38b6f062a496a9ffc45b08ba11545b08b5f08be2d8a979d2f309122d923d3c2ab27fe0ab2000c00110fe1e9aa05c52726bf150c9af467782e619daa04c1050245501e90083c8a80b020c06854038d361deaa00c5430676469a9ffc03f03114ff608282fd15bd4dce2708543020a0bf49b94adb8a862b6a99fc3a1267d1f0e1e188430f85218e4458862a7f71ef4427c8df109d07fe376877c825305cc0ff411f8252129c08f52d18d961bb459c8b6501de122429684dd25a204a29fcc5370ba217545b4937916bd4fde19c8ad0a7eb1cdc9999272a7e71c2c9f8c10927df06449ec82c12716208a9f6c4f702694fae07a8b9aa7d3048c9f3d34d104d4f9625384a505814f8e17c8ad6a7c3122426d80f50db614b424d53df911a4f766b7835ea7b70c8c1ac53d984920c7c1aa4ad78a7a2b54444888b10562b5a456c8af1159499625f9264a7ab14e431e8778a7a314743bc936b0c7a0f929e3c10926a14e9629c8778a5e71b2c9798b64a6e72b7c3e088c5110a4d9a98ac6cb0dda2d245d180ef250d4b2e124832706b9470e26e919c95c342040e791c290131c2c19c81910212138c160880911be) (q (ReplayFast.packedGroup 6 0x15821d4c37d075107e60b981f883f705cc0fd44438a8e110a21fc547087d11162a38444888f151c223479f8a921e7a3cbc5490f2d1e6e2a4879a84f305d413c427b82ea09ea139c17504e509d60ba827484ef05d413b41598a9605620a9c54b02a505562a5815482af152c0ab47998a921e623cec5490f394abe27592aea4b71d4492d546d86824ec2999c7192665490e0b99242a47305c491c51ff82e647fa8e4c4eb239146ce2a591b2a8d7171c39c54698eb21d5c332927325de1ce20adc54b02b5519e31086aea8cb0e8423583cca8c7189c808544388aa510c9ff4e758212138c29e8127269e39d2a2bc4ef289717cc39b5435868a4b5aa11c109058149de38e9276a8431d44926541583224212a06c0f328694fc631993848f0718e43788782a78f151c1d084d2a75b0ce49c052d3851e0a4482752a790ba28f293cd38d0fad21762a592d289332d9417693ad093221742778b6d254e057c51e92790d961cec38b871316964d245b7527989ba03c42999278a52f1b7494b52af8a8a14d4239855aa54f4eb424c885d0a8a13bc240856090bb4eb424c84ef16ca12241768b6d0a661f145b3853d09ae03c4957888311a6217424d86cb27e2234629e82e7278d22ae46988d1107f14cc97045538a6614f43e5855289332d949d682ed16da14cc24c84ed16ce03c429e92af0f97220c46987cb0f8314cc09a449996ca2d7c26c8489275a0bb45b685330f8a1f04078805f107e22ac95388d310ba12641c18b6125ef14d42a2847b0ab14a9e3df8121020a057c51e48ab8f8a2d7c5b485d30a8a2d945b6893911564d645b0483fa4fa20fc1c18b60907f017c26c848909322174469883f0f7e047c09082e709622d2c1e0871725ed4a0636e928091570f9c31383830c8e402c9538ffe90831a5c4558840909b222c4265297891214cc94b540390c623629f9c6cb0e7149f62a2927c8f832d7c5b387c500be03c429e84d909124eb41768b6d0a664abc441888511a6231442e87c10936047c36582e727e349b45a552978ec603d494b53ef8e761cfc3739272a7bf4a541de53678a7a4d9a9d6cb6b05da4dce5b6939b16c94d763139176a687026404e801ca5f313a429993aca58322fc3eac8df0faa2b6a953c59f07254a062999412a4eb14f42a94acd8daa24f63a49274905b0414566480986664e021afc8c10e550bb641682ed10121f1417b835f25022e94275893c86bf2024176835f25031f1412a82f704c243f2444c543020a05021afc7c510120bb41af882d05ee15245d28537111120b61af82ed101220b43e2493d973a4dcc5bc482d8ea224f492d83150a7a0bdc124882d06a92b5e0788b9c927b0bdc49e8ad7175947062289424927b0bdc29e893c905b20b497c9366a33b117434b48dd82de4a023fac31906b50d7e17688090f8a0d7c46e84ed09de1fd49ae48dd8f8a202417b88090f8a0bb41af919d11ba2ec45d58255234e47041aa831b254d470629b85450ab2469c41188df0faa47045a4945916ba19fc953c15f149d470641288d30f964db4298847b171923762a0874b063a470446e85370a8a22262ac91a702be1204524888916f146fe273805f237d47065d2825506aa4ab441384b3094a23143e09422a33b0bdc29e9343176224f612a93df26cd0d7e17b893d176a2ec412a85d109d20d7c41388c511861f0439984b3233a2e8a49ec2f70e960c749d58bad04aa0d54956882709661294a3248dd84aa0d5c41188df11ba4a9a45dc4d7117524ee3aa87530b050be6232841c85db20243e282f70f8a202417684d505f213bc276935d0fea1d4425e84b90f2e19a492d83150a4e24ec92693f100be4ae45c78a4508a24b1a49dc2f905da135440484ed0f8a13bc9ae85270fea1d4425e84b90f2e1984332893d23824b0449d87c509aa13bc3a884bd09721e5c29386610cca24f48e0819f125e1ce4277893d097a12e43cb84b70d4649cc3648297052a4fbc5a98249032241ea9f7c0f125723c640df8f3ca7d723144205315891203c409a91d309314b06186892ea3831b2c93892e9128124bea018738925b017c17b92b88feb0bdc8e042ed90120be43fa87c525821d4438985490f2e0bb439d86ed0dca1bac496892f25b94b0617c87f50e26515c960493b92824dcc49d493d92864dcc49e52c1861a451a3fac2f910121f1496085f326520bdc3fa8bab262a2d5438b94590e6e2d049f58b9b09ba508298ac31d27e51fd617b85f30a4e4d0c27187f516ba0c5c98a47f58e2e51643fa8736a62b17cc08493150e6e1bfc9f753e38c725032960c8090f8a0bdc8e088090f8a4b049aec2f716ee017c95c8b9aa60f1f04462882706b147069a1944a8feb50545a442f990121f1417c84b9097a4c1c3a88799062a1fd427582f726ba0bdc29393e3173e03c4124942a97232b441aa47f58f8a202417c93070ea212f425c87970cd21e6418a87f505ee2e44a2f93f100be4ae48e08b9ea7e32dd45b98a3f0a5a03c429f930ca3834ae45228b8f012e47025c8c2f7174e4fc45c8924d148d4c1e26a946709d60bdca31853d0a4e22ec5da8ba3260e2b523e9c82f0fa5519e17b944b27562dec9b98b9ea8972dfc5d1937380be4ae629680f12622047a17cc8090f8a0bdc17c932926e61d4495c935d974e512c92693f0a5734dcc3a882f70a7a4f8c271935d289a) (ReplayFast.packedGroup 6 0x1b45b584e909321224078943909364f841c080250d9e012c33d825d0206046c393886707622d7c2fb83c882072ce40788499034e470c08481031eb643d412b87f90fc61ff40bd826b20a60a6c893404b96d62d9c35e88830bb64f8459c852701e213a424d9439004a0e042448885110214f40b2805d0932069c5b4938327b6046c17587271696219c089839d00960ec45af806107920f1c3d884bd0fc205ec7bd881320d54f6e9a6886f09d250b48e153838b8e173c1e48b5ea6df13a407892f9250a04829a8c31122d548460cc9210a67f01d404752e9a5d21caa992c09128094c3602185ad03194ba625783bc926f19a4499c7510f2d23161e9842e90270a6c0ea82d28d7b149ca3a46958bf21ce2329c4cd0e7d17361ed8440880b195c19c878c85731884211406d96ca137429680f10572101406380cb00da2d84329855116ce057c2408a3d16be041417fc3830242041e942943880db101415c8b6501e214b426e87230932069c49b893308f611dc232847d16ce2d7c5b18b6928ea0e7c4408883110a213c93485db269a50e4090811f070a042408181070cb24db421a88c505fe01b43d08812880b0ae45b280f10a5a137424c840516c21a540348b5f070650e4430886510861eb495a83be880b4ba415c8b6501e214b426e849928ea220c44285db27d64d3424d81210d9612c40848b4b24662d7ca3583c285732d94078852d09ba12243918937126601742028b610d2a032c329855116ce057c240848508de28f45af8b6916c6150c0828383073e0f4ca1c885b10c221948fc884f1076219c42187ad085e1af41de91c30b9a0ae2329cb6116ca03c429684dd0932220c2ed94390936194c1c186cb16be4bee27785f90796133439e469581e214b426e84990d2a50e442d85db23f2220c2a88b6702be28f4929c10525d51a561c0838325922d7a202cb6501e214b426e8695018211ec23b846508fa2d9c0b28b5f16c62da4a3a839f1102220c443884f24d2176c456943909360e041dc86cb24a604245a587170809494e078852d09ba51d444185db09361b2ca1c8381110e22b49348881109e14f424488670dfe10163e08b6d0a7210145b7865524a5101629c854b24b61d4439d81490ef212dc202851c8d2b1a54974cb6709da453629a85589dd71954217469596ca03c426e86950106231234ac0f109ba14b4a3a88830bb650e424c805d07024b245af83b90762221c4568881109e15340b284210c424bec08d810916961c5c8a692e90bea03447758b690482076434a823721094bee29684dd28ea221c4568881109e15340b2853d0912126443386ff25d20344120825d0d322da2974c091014205345b184350c9a197c3ce8b6ea59317e41e4470f8e8a4d02329cb6509320e04a1c80f3167215940f685f90c9f167c1c945658306060441b42b98ca6195432785650e1e0ae444452c7a3e61ada958c3a1078904ee934813a9ceb0b9c73a5293821e0072947c44f0c4e0fec217884f108d494e29f9324a477177c9b751f38c1e47ca907d43f289948162969412a3bb149494951d78a66494a8e8c53d26a1381629e92c895ab150c98648df8a5a4ba2469c53d25f51e8e14187a2919b152c8ee48cb8912475a462c53d23a1230e38593f6917b138c96348af8a424a3a454c2e527b522962709382914314cc9b6489588d24cfa449c547256100be2cc802e912314cc92c488f8a7a2b52445c173241d21fe0b9923a871716441c5482f82e648122aac1b31c09050e2a18142870f14f42aa426b82da09aa1bbc377070d1276244849c886314fc218449b8912126a24bc489092d1e262a08788827f150c09f41458a8605123c5c5410f151e1e2a087868f1f15043c744378a7e10da21ac53f086910be29f842e886714fc219417f82ce05fa0bdc16702f5207e417881e900f20bc4034871911621c2422c88b10891f4644587d090ef233443b4833919a20ca3f0c8cd0fc121f646688a4909722bc42547ef915e1fba434c8c510d1037646280dc90df23144614805918a2012306c8d30c1921b6469886c9093234c42447ed91a61fb241dc8df10dd205646f88148fe7237c3f94821904220ea3d9c87f0f651c3e454870e90f7232c43d47a191961e82387c8bd0e1d1836450860c8acb224c2b2487b911e159243cc8950ac921de44885648a0321f4280487590f21402439c8770a0121c643d850090df21cc280486d90ea140225ac86d096921ae43884b490d321ac25a484590de12d23ddc86909690f6642283d881bb1eec06e53c98e024f220cbc169032d153e29e854ea8ef042c0a0c543028151d627185518a7a1542a39c1f90af207dca38c01304f11e362a0878ca35b1c0c8d652778a9249da9acc54526b105f62a5817ca8df058c9ca531d82ea4c72933c54924cd48860b89220a45f05cc917521582e248522e1c1730b8547c60b991f0a3ef16ac8fb51fd82ea47f28fdc29d23f547860b991e0a38b05d48e2418d82de06320c5c16f03150e4e1bd839287330dec1cc46c989221b228dac1732369039e24980e6830f05bc0c3418982de06220c2c16f0309068e0b881a2834b05c40d241f782e607da2afc5450abd15762a2855c8ab715142ad45598a8a15620d0c1710341067e0b8819e833b05c40ce43e586fe0f921cac37b07290e5e1bd83968883151c22045618a8a)))) (q (q (ReplayFast.packedGroup 6 0xbac0934499873e10c217fc5a30c85012e025844915ba0bfc9fb893516c2012c24c844905fe4a4c56e8b6516da09744098b5f08962d8c9a88b6b25f2216c8fc949301aa034c02e806526de023c0808105254d204e12e80690bee035c06a83c9007a1b3e038808e85ff24d45b08add009611240af8a3d020a14c43678b690a6e4ca49648b5f16d6139c5b280f110260bfa5b4c4990d9e097456e815f147a0414025844916da2d945b491d516d52da6367849904ba24d402584490bea1adc35c87390b46183c32446cf926a2d8456e804b09322da422c844f16be2d8c275806928ca17e45b586cf25272b74025893516c22da422c8b5f089e2d8c24c84eb00d251942fc937316d52d9e08a9292926b2b7402584490a6a24d42af4939a4de051249acadd0a6a012c2248499126a24e40af8a3d16ce09749648b6b09d24c945b6863d0d7217b42f1893b16ca1de4a1ec0f127ff1b2ca0f53258096112456e92c916d6126412e810516ca475697c936f23aa216c02e91f9264a04fa5b3c04b08922b7429a8b6725922dac367c6cf16c94b26276855896cf2d9c5b18add0a6a012c22493ff014e4b248f353ff87b614d4211841f0b4a190c307843f259312ec2ac46cf89d22b740af8a3d020a012c224881301e21b3c09051d58a6603c45b7d1d525f12d9e56e804b16d2114c8e48b5e95bb012c224849916ce4ffc12e8add16c2115c5af80690bee0f245b780d7007a20dc2d681ec96df012c5b38add16c2115c5af8449093201a49ff85f7079211345b1825d02ca4cb405083e301a200f40474add89324ffc12e8b6700961124a478b5f08a22d8c1ed92c9290a017456e8b6d0c7a14e421180a50882110c2678669287a2dbca288a3ca92702440508a3d2923041409f54858a4e138c06a8091014228f40829484a593012c5b3948f16be11445b183db27fe4b245b584e30892059429380a1088619343348b6f0e0249d444092bd06661e32a47c49927fe2d9c025844900d217dc1e4838116ca148427191ab1106176ca46c0f12871510e2ee8496a7ff2d9c271804b16d24ffca218091147a0414a44c527290b49d444091f9027d4b265b3804b08921264a468b690bea09749648b6d0d7218f45b08457089a2d7ca428b62a59312640258b67291a2da4224852529124b2402e806916be114422b8b6316c22b761ed8add0a4a138ca478091014228f40828121237a04fa964c499009652345b4825d0892035c06a808301224b245b180a1147a041456e813324aa04faa46c45d08aa2d7c5b1948780d2521aa44cb670a4a138c025844909324b245b18add29122da42fa948516be115c5b083db291a0174056948f888619343348b6f0e8a49d44408885257a4d343c384b3024152365b3852525922d8c025849929122da42fa948516be115c5b083db04ba138c22489351272059405080d10882110c04684cf074e193433488cd16de0c543a2878b29174afc93a5489a7fe11740568b5f290f13bc2fc9464a90b01a42779464a593138c0258449093211445af806925920e045b28add2872520e2ed9481910649d2a3fcad9085d0fee1c1943907f64f7e4258860a24f50e42ed88830aa13bf629493de8097449c77e847b16c212045af848516d211bc5b184e700962dac2e78add073e14c45b293df87064f7ca1c547d90e2239a458c42f0d221eae3d588b080973bf4893848508f62d8402592a30c8e2da4951946316d951ee2938134a8f3043400e544d823a3f9aa16c70128271d143c453979106149c9cb540581220e7c21a53f78a6e157a37ec65908691bde37e856b0ded4e2626e86d50a56126c94385db09664e229a8c4ed0ac14bce3a5832d2371484e6f7921304ad3dee1e984309dfb012c8044b4b8aa2177424d40e7821a039a41ed295077d1f0e433885a80db16fc0d2404b80da2dac274804b016a4bcc3e182eb1696449c0af847b090212142378a3d16be2da45b181050b9e0e7c1e1883d23f205047bd8efca24f2d9c29386bd110649a456e81348f874bcc025806d16d613a4893815f090212142378a3d16be2da45b181050b9e0e7c3e18126a24f2d9c35e8885269a449a979c04b016a01b45b584e926a20bac5a592f302be11ec240848508de28f45b08b5f16d22d8c2e7839f1dfa3dec44487d927d60ef41c18b64a5e74d4408e92f316cd4d46025806d16d613a49a8815f08f6120451e8b6116be04145b281078a6203c48e18383020d3bf65b48b6116da191c31380971df94d465b385270d7a220c9349351023204d29a8c6bd110a4d348e18b649c73000443c404b80da2dac2749351009638e40af8a3d020a4fdc1758b4b1ef622243ec934d15ba04829fbce39009601b45b5815f147a041427486cf024d38e6025806d16d613a424c893512722d9c0b286bd1102221495e934d27ee0bac5a5811315ba04842598e39015a018c03288cd062a0d145b7874b0f114fde35e8885269a012c893cadd023d012e9a8806d16d6012c0af912714794e0e444926f11ce4bae32b878ca24f2d94409c1050a8613a4244852d01e21b3c8e182eb1696204c5af8f7b11121f5c3ef85db2872126c1d887278e4e21aa7bdc315067a4ec45b74b398e3e1e62409c5370ffb13ac2ac46cf8f7a05ee8fc92ea8097012c5b241038cfa10ba025cb670d7a22149a688830bb62204293853d00ba) (q (ReplayFast.packedGroup 6 0x1c5c4a492c52a1e2ea44a78951176e2df41a087990f3a1d5c3349273172e1ce422886cb1695543e38b80f12ac2251c4a28bab06821e643ab927327e6507a4a4c7170a5a25244a58ba5175e2ec4a9a834116f21e643ce87c10a12145ca0f87cd24d21b2c94888830e7250e42a885b307020e0c224950f170e166c20e555baab6012aac5d2730e7156262dc81a4aac756245d6555baab6558a3e5cba5175e1f2c8d5556382ba558c5235589974a2b345d7558782120bacac345dd8bba4be2ac3c0f1271247445d447d58096058c3ea55858e02560e19e9382ab0320fc94d87d6aaff0ccc8a5557d90ca1f4c9b6557b89da49b2ab9c83b0f91545ea00926f11ce0cec38592eaaa2b13641fd541b81e214b419d8ad4928314dc27695168fab012ca8589410faa2e6c293927511024af4a0d8b5328da217c5d1541baa162e6c293941b173e49d4442886f02120bac8d68703147a474436585c70ba203bc3e28b3f061654541b294558656452aa0dcb9b0a4e542c33d92751102220c95e926928aa2e8cabd871728a24db4522941b167e0cfc08987390e760c2c16a84ef2ae555ee5d1935516a55156aba936d28351f56025815d0fa94da63a594550f911f5602589410faa51b49b49309148e2e9c5d59579820a4f22935d26b23551f569b487d502ba012a3ead309148e2d545d387d5296955de2cd877aaaeb496c1b187390ef6166c3bd87510e261df43cb853929794da6025894102ba4da2ab9c5b90ef60dac2cd81d90bfd4da602593692612291c078946d175614b419a8ad4a6d355cc9848b5501e255d45d5852d26d24d52abac34324b555ce2969309148e2d540789552aae308e434952e781e24b9aab7c8832ad349a498c49419282012cab4956d82ba2912ab4c941009655a4ab5c15d148d55a6025956381e24d9c441926902ba1f0452649419282558cab3cb9b2acb0cc4a055563a6122ea49cd8ba6aabf14b4aaed26b26cd4b9e17593889283012c973894312822e845cd853328164d9c18a888324d24a6caae871728a21d2441f81370eca2e8c36580830c42189c3cc879d0e722e0c28485170b6610942cf950eaabb0cb45a952e7aa16012c078955b25ce557c078940b26ce220c934833d2ab94b9e38b810501e20d043cc879d0eae558c4a3894517524b9c3e084bf09de237c3e682d516ee1b2c9a685bf0e720484a8785f100be1f12ab1c71706821e643ab852d2ac2253c4a892e709de2df422e88bcaac303c4aac555f9752475c5d5555d8f822edaaadc0f12aaa2d545ad95598f82555e8e79366aaab03c42969553865a2b52aa8cadb23f222049b3554fa91e10d2aa6c2dd250d552e2838558aa830c2c376836b2a821deaaa4c75125be1c4c92d879706c624baaa3c5db269a22040909439076e54caaa2c2dd0245550e2318442aa831aa439c553f806e20daa9ec37f0a3954ee12d836a875f0ebc39855398702107aa9bc451117954d638983410f321d5c27792c51292252c97355338a421542a98c669087d54be96d91aaaa5b47e4a5647d58faa1ef2979c1050e164bcaa8bc7510e26496c3cb836328221cfc3bf86eb0dca16cca8b552b8be21ce2973c71f2a524b9ca0853ad8e164eb2a94c71728220d0439f87990f3a1bbca93c5b3267554963cc879d28221cfc3ac87570b6616742c15523a6761e5aa90c03b0319547e380872eaa3b1c049de551b8ad207eaa8cc5a32a2f183c2c15515910a4d34440938b0212048c09380e900ba0ab40f58263031e0afaa89c8812a2347e4929550f86824cec3cc550d8312000c0d0550b89ba138c5cd5117a22e12547a355098cda19ac2c154ff8f2e1e64326831529fe10d2a83c3a909a5541624b93df0805540e29483fd27be125aa80c749107553fe42c87df0285211642288c6a9fb1c2c43488e2a983530409f54fb827e1f6c32c8855086953e62d48392a9ef0c0ca7ac81f11b553ce46a883ea9e31f7c46454efa39e49d2a76d32124e953ae1d0843ea9d313fc20054e791b253969909474a7e318e49f854e387a620eaa70c63d08fa1ae2a6fc39f1189449e29084d708ae0e0c89354dd89ae49ac2a85483a906126aa6dc3990b4a108aa6cc0530349535e3948fe0a9ab1754a2351c788c6471a451c87b1145534e303883aa9a31c4c39f53ef8e264fbaa67c751299b1c4c3cb54cb8a961334260879f02921472a64c70b2825531e2f885828dfb0e7c37e54c58b5a20daa61c855110d53062588430a97f11242a854bd8c1e1912a5dc4eb08fe1582a5cd34f0d7952de365883ea96b042417591c2a9670d140aa54b190aa23943c654af8b6619ca9c9d393093552b619a8888a9571504084870b108a239c3c354a9885e2b643c354a789a20552a52c4691269528e2fa8738a94314ac07986dd0935527e089871f068a0b42a4ec0830849526e38f83450f3d52663a2936f8e024dbaa4bc4e70706525607888caa9271b2c39d548f90aa1f6aa42c93b0a3951163a28786a6e70bd409184b30e5d4dbe32a8786a64b145c211841d007a0e62953c5370ab1047e942811ea52b1c6c13686c8a52713fc3c343e187c2198c21f48ab915623828eac74516db1c043c34b6ba5f221943e987c096d3004c07b4b65a52a125a5b1c0790ced2d863a58b5f8e021e2256ec65f0f1910ee8ec843b07c928f61759444926b0e8422048138212) (ReplayFast.packedGroup 6 0x14942a852c1a58246b209dc13b0fad58c62748122ac5f13fc217562d90de4d5ab15c2750d8e1b143cc5629890617dc1e656278e8a1cbc9c38786ac4b133c08884412c470f8c00e56218a32056ab0fc1fb0c32184c35a561d843a08a47de561b84463e9ab0cc33928ff197c1cf83d328fe1e3a9a1d6012685486e0fd91ff24354d0e9a183cfac0205640ab8111079d585e9c2879cac2b0194031801cac2700ecad054b9a972470a9c4c0f1271158462719274ac1f11544a2560d8a2e1072a97d52f28ed498e8d6926326cd582e1d3809f088122be07888aeac1308dc16056078af21be2adbc0692b6d58169aa8ab6ac071c2c9c05601825604340aa54838a42520a073c12b01cd57fe00981fa8f97135c29387d723f249a42ed88810f9557f6132832b1e99201e9f080f504ca201aafdc20d04263d0aafcc5d72bef0184afac7b3113d57ce0849574abe304ac28e55ef87a610caaf6d3e10bb6230443287ad01ea1b6caf5c4e926e557160778f6a914b149c452496592ca571456d54798caa1e32775c11128f10fee22c83d3073e3baa081c45907a6040c1fd55cf8a6a573aaf4cc5b0dba2f12985c0f109ba4c2aaf3d38d11c24d52af2c46f0abd578e37b8f84abc3196467e54a7a94e1574aefc4bd097e4cf2422c8450e65577627584810799529e28585090686529caedc3430f3157660778f10ab1b14d4ac655d789d612042b055d581e23c42ae9c5cf201950be2968109285d57463108764ab9f11ec2af55cd8c4e572e3a48764ab930e0c8014965821625923e1c39f0f852d2e0798b4aab8f15e432255c5a4de203aaa7c0972a9e0512a82c52907065412ae1c6d7127925961968964ab8321c446c530b82164c2ca3b55bf865607c486955bd8eb21e7aaddc4dd250156e63168764ab6f17dc24183c898bf1c0c3808c5eab6b12fc2ae55b3865a298aad6d5ad2b6a56cc84e55b58402083474355b3840e3a52ad6d0352b5a409aad8c201041e431aad7c209220d56b61018e70ab5715cc37c55a9807e55262d5818ca30f195c8c34b69800a2da2250c3331ff51276aa481228767310c36d8bc0875f12241d7885b10ca176c43387ad118204941d98730876304149858888875f1224250849d076204943de87ad10ce23241d743b187620ee443388bf0e61569e26e84e909c6343aad2c8490801568e294840127be126aabbc59d2aed25164a28550ab43169c0c6559f8a9615241a7559d8212048aacdc38328715666a019258ab2f1c043818c4aab2b498c2a8559389d221bc9a687330966048aac8c00503f52d2e2958b4aaa070e0ca81558f88da157aa8dc0752a35204640888e8ab1b11e42af4897912e1f9aac3d38726a955f61dc9002aacf14cc09b4e058642042c7028358871b012c1c681632acd55b6a9f83c4aacf559cab64b5796ae220aabac0ef23a155ae378877aaad3200c4538630aa8b0ccc181550b889a22f2992c0ef2a894ad6994853708f218f499292baa38f18f48e3438d8096058c1c6528786622b525c2c717258925169ec88808fab1d2c41d43c18bbe1ce21d6c7d110390e361c6950b00960eb43ea928702ba4c241e08ba70e024f2c52343c181e2542c2968717258a2ddc1e086cb0dda126cabe8b40878325144a387390b8e17d42ef85e90f8a24ec02f93d5170a0e0ca1c886110ca210c3d692b5078103fe29c863d083903ee07f800701f5558e95e8b60900f21944038292aab7470cab487bea50f012c9848b55250e2e9ca5a87bd23f25004ab5528782124a1c16e82e716821f14aa3c6ed29454a1e4a2894701e214b494386cb0e7217cc2ef85e916ee24ec08393d5170951a607891d096af49a49b647d5875a542c3ea804b174a2d5caad8bac96af05745d2946916ae03c42968a49287a041438b873b09de2de4a5687d70fb247e4aa3546981e20424a348bad05d64742a34d469280205745245469821203c429687d70fb247e42ed934d110250e424d91c30242154436582e7076e1ce43e285f916f10eb61c6950b0faa012c1d694692ac651b49848baaaac703c42969309128e25145aa8ba7175604241758703296a1d4494387bd0d961b6c9c58b4106161dec31c93f126ea1e5c18a92dd057a098c9995549a69a22148d55535a98610d2a34c04b0faa542c1c683ad2612251c4a2954917551f2ea1c87cb0aa10eb6078852d174a2ec4a36875116ae04241d68bad05d652d494387bf269a1b2c36d92690bb622145a194390aa20c2c3be8539170e1f2e1fa8132875b50f4aba438d8faa012c1c6950b0f9651a45d483ad16b654d45d9955b8e0246acaa6c881257a4ef2a9ac717258a2df40ae80f10a5a293408288df0d961ce409a85f50f9a1f149a6805f02410eb65d485410e160eb4ac38bb2875b0424078852d075a470c17387c50bea50f439c43ad89121ef43df934d10ce176c442839d287215441c08449075a2df4a87c4ef0be60f12a34c0f12ac21f043e491f9295a55aa5a5c1090dba55323e5c0f10f952526389879928d21e721c6d50b0a5a1f5402580f12ab62524ab1950f1752253c4a88bb70a7a1c7c1a087990f3a14243a185170eae19a496e8b972a6a15442248451089a2df45c5838d169554d629684891102220c41d92690bb60f4c09994391716020c1c0863b0849543e078956116d62e9a5a5c63b08392526078950b0a5a))) (q (ReplayFast.packedGroup 6 0xba487b50638516418ab4ec8210f695a6e07782f323a15a6632f878aad2f0e7c2288430ad2b196422a8432ad27272c4e3801cad2313443cb87990b7e0b240d2568f85160a04818568dad1a0a2c1409048ad1b41541429128ad17183c32056899e223e641458fe6ad0f199c1d2843ea90b14e4a42550589b25412b41c59b0b461cdab19c4df2c65596e25184b12963154496d8140a853044c19f815d02b110be22a865528521e1c25284af0aa2530c217542991ca239c42a9321085e128c2a851f78caa0fec38594b0a3eb149c9679274a1533a5481a8213220d411e2f8873c9dc3184c2d386449d5310fc05180d09d3f00ec0474e098172031c20f493185d20644843417da6ea1c640be89311dc2006c823946d04f644c26ffc0f111a124c64988dff02e605f40ba857d02de006400480150ade411c9ba871d098613443a8879b0a923a7c704877f0c8a3aa405f965a9c13002400a8539011d37fe0be825f06d524c60ba9047226a51b419589309bfb16942d4877a835f06bc0e081b5039a37f20d7cdff038e06bc7045017a15244326ffd0171bfd42a6832820d1d7d3b860be8ee106d53e8e862905f040244127c9c5390c7e1dfa770cee102fa29cc1b64df79bee3e8c0d68f92a08b1f14a1491f51759408e019806a9dc347dc2b4817d26ea1c7426687510f36408c9f885a30efa141cb418ee09d3f411485482071d3d3b860be90230b4e3b844bfc97f20c95a1682e82071d6958ae071827aa04715a4823817d0ea21e6ca36877f0ef6141c37885ab2d0a5974b159022ad0b4dd438e84cd0ea21e6c12f9683acfe19ca8fbd04702fa4dd43a8879b24b64e1430786190ef647dc1b680bf14e60aeeb4182bb1d0e082473842bb84160aeab41ceb920c2081c86351f7a3ee44c2b40ceb52186082c8b3567f8152030c220567d800a004c07c567b8006003c07c52478d36491ab2bc0170016023ab1cca0d0b9e26e2a20c12f0a3944ae2d38188a1df43bc89589bb08b626ba895c45d08ae273a877ca0b1372114c4ed50b592ee2b6c48a5047a08e05f48ad504782fa3b8418090cc9dc31d44b2e879a95bf0ba456f4ea986de56b40ae8e03025e48b24bfcebf040e43321d9c5ab030d0aee109902682fb496ca36830b02fa0ecc77082bb12fe0ad4754816302ba44acb2f852715aa03c45fd4ea9876609944bfc2bb1dc20ecc185925b12fe0b745a2497f92fe0aec77083b302fa51b4185962b26ea1d443cd925b1d52057485a4ea989861d442a48ea921de170c8554ea9840208148238ea9226542d616e90b4a1df3a8485582112cd21ddc89950b5865a297a770c3b305d60aee4bf83b328da0c2cb1587510f36452c10d82ba9d53183c2d3965703190aeeb2e90a7057641d4a6c82271dc12ef68a496131d5125fe0be836728da0c2cb1587510f362ef4b2e897e977b51b4185817d06ce0eccb159115056a43ba1d9c30b28da58ac0be8367177a0ecc61fd0ef21fa0a0c140827f22463d1cad4904092ff439c879830121350ece4bf8bbd0616496ca368c3f189e310c27483b3240930fe0b1817c94e70d441c6497f977a51b44bf84e12c7225fc5de817d28da05743a8879b2cba07c4539833105ea42d2539d5ed14d925feb3d817d06ce1d443cd937524b651b45ac897f13023154293866927e230fcb2e944102ba29cab3dd25b28da59ec1238b58acf713842939275110649a49b68bbcacf305bc0b9902e977b05f41b3830b0ea21e6ca368bbd17862cdc0f882472cba42925ded46d06162cdc4a9895502fa0d9c9ba87510f3619a49f88bbd2cba2efc296944102ba2942a20c1f10662025c0a1909f219e1f5c1089440a0db40b48368205207d59de73c906d042240fab3ad0411cf608448375673a082086c817417d82fa1d443cd965d2ce307c47e0566f9fce59b613f8f98acd742f413f902eacd347fcb33c6192cc346d428e5185a1a644541008205040641a48c296131d8d5656aca8732acbb18640fc56498322422280bc1bb202d05f60be946d26ea12f48d3830b1f422d54aab8b36ac730b3c5a94adf89c2174456f9274aaaf149caab936c9f430bac7f3417dacba0c2c92d946d02fa2d641328b4482fb496c185946d26ea1344b2e8fa12c7205f41329648ac732f140be81f703e23ebc13f828305023e1c7df95a91e013e86a36925b061659749ba84bd234e44ac3a8965f2cce3f747d08bc50502149c56a4fa19fba598415b82811f4258e40069648accf0cc4b2f56659fba09fc7c8566383ba0612b30c5272aa5597e52f826514e544ae6018265189d408e811912b0412081c751512ba092082c7365023a15a408c1098e82a097412c89590eb04024122895c205041240c2825d0ad2132083c8114f17a256597c825828f1e2d597e146828b1ea144ae8958f490522410ab2ed46d061658ac7ec565b8c1e48ac0978159014219cab2cc5a7030d595e004800b270959562988087027153662df94d8aca7138493a565183e24332b24cb4503ee0cacb24564f886613d42a8564d86563ecab25c06501ad59260f88fb2ac8f1e6c3ce871d267559162918550ac870d0c9a156418a46116c2a8563f8d7210e4358563d8aea15ec339563b8ad219cab1cc1a50e3a16fc3cf545da6ce5174440563788a21af215fc4750c7a1ae20b4c16902da0afaad2d5a5110558d627d842eac67) (q (ReplayFast.packedGroup 6 0x15a42b5875aaf2b038c13c55c7833a067c02b85c089eb15acae344038c5640421ffc3ff09ea100abc9c32d18a54e1e9c39356a75f136c9d7579185d62f22bc7c62d17615e3625e84bf05a15e2e35f875aaf075e0cb66900a96730d0459c5789af063f82bc3c5ab09955e1617e8fe6af073c2c08e8df8af030fb441d577f859a0b540878278aeb3079cbac81ecaefb09fc7a742c7858e0b14269577b8e3e1e7225cc4b90a391bd636086f4aef3150ca80577789b6139465d5775889a5912bb9c25f06e15dc62d5818aaedf11c4221576d85d61c0c4379353235a0af4365826305595dae3a8877eaed30cc4869576787461712bb1d76503e25d8a4a2c33312895d963a495b8884f12f42135763a9ea0c12bb0c33516c15d7e1a0836caebb1134641537389c249d4442886f269a4dcabadc0a102ad0f8e1d083e2a887115c1c194430aa11bd62d586f4aeb301440d256078ad2581a154c16f05515d5e0f88304aeab16ac3c05753849a0c6432c83570d2e22b441456db849a1c0432b83272db55d4632c95eeae9f4f3c1ad529f89d6119c94f574da91e10c2ba5c31b27515d263b294e989ee53a2a06c52928195d1e1948888a37b0c6c0828889237a4942ba2c3d3073e5c9aba1c5e30bda4ceaba0d7410dae1b545e8574197b21b6c648512fa2b2431c180912eae7f07ec2b4818ca23b0df424784d28acb15940f641c1a0b243f48a781c11d6141b6836911d041e080486f511da23a0824851573d8ad215c4300573b9ca639141078e48ae7305d40b882d2ae6f130c248973584f20b4ab99d1012216125479f510f892a443ab98c3cd078e2d962cf88368e6b1224294886c877b2d941de472d8e5a129439a572f95b257bab96c2b105521b0413d48fd91f623f400e572b923e248400e55b582ae056428595b4ae5311ac49a57278e021d2c32a94a8ae4b189c2e7845907a60e7c45857238c4e18b4524572188de156c25d84bf088214640a9559b8a52566ab5ac1712d692b7e3818adeac4f1c04b1355cd8a5e5732992c10926493bf626c8efc8e6313a439855af8c261912202c70b0809418e1479062947b0804ad7481389d228f2246c4e91025037624680dc87b30de41ec571f86165c62923c5b3248d5a4602b96909d3f01d474f5663806a598aa59c07903ed52862769410912b044ca59438b89ba52820b3c549112900be0b3802e805300a41c5571da3f22222362c6c50af215cc33986c70f3d529e0b094a6ab530a9cad4571b8a6e4b22b83c74b063a2d7a998c5332661588e1729260928325049514719860620749c6926f11c25c1a34cc44508860e9cb11454f8a9e117444388ad0d3110ee38e871926764b743cd407b8a3a01ec21d528f87a614bc94747318e060bac398569787a65a5a217c74b085d5c66376877aae2f138c26e89eaae2b028c069475f91c24a6c3af570b86fe15ec1be857508de5c2ab89c37b06fe14d423d841cae230dec1be85750ada13ac24083c5078e01a42fe51a18daa4682a01d4030ec15c3e3ad851cae1b136427289faae1719c421f57099e2e3d8413f8f20ac7319c4223503b83ba062280ec51b0efd1556b1c8a0a835f06bc81d8555203a06fc7075685ad0a430ab83c3350f125c162598140ae07002c00b808f2e0311f407f56ffadfa42e4107909aadfb080410490f893871124a8780ff1386113422b89b09387270c22889ae81ff0dec1bf80feab4b148c22683d32b4a54cab7dc47121015be61bd837f0a7218f421256f79d263aac1028e84a1030dfc1be9530a07706bc70d903b035a4202a87c37b06fa543ab7ac1df0f4d2d5e5ab86bcade7044c16a56f1931a0e0c4cb56ef93aa27041c18a08ac630becb1843e381360f8c2204611ad1619043088796addb49a494d93ed0ecd040e1cf853109ce0e0c07894391dfa216c4278102a56311a495856eb8c9a171c35854c78bce531a46fc4dd11bd54962d986150b051da627687132a491d863b084f70ed1561e3ef88e915b936c627b935e9b3313a46a8d5871479353e6a78d991b6208d46a856e987321072b6bcdab2dae366a1cdc03d0b4a0e6ab73cb0716021b5458456df86625b7ab72c5470a965b8e0018005014554362dc81d10b425432b70c1df03115b7e2a4854b06560ccc53b56dd994a197c6424d6b83ee07e40028d6aadb70d7492e878c9bab0d442a4854b06963752b6cc17303f615ec00e56d78402361ab6ac009011d478e01d912a9ad715a40c44d699ad635a26b6c07503ed35ae6b682011ad5374e2d084cb80760622264cd8b098e132426584b91ba6478ab69cda70422370ab68c5b9033d07060e0820d0f895b3e00681faad9b16840f096cb806a0622b62c1db2d895b262b886449ba7084c6e956c794fe0e0c53c56c58b7201440d156c38b7e067ab60c05303395ad62dc96b4ad7f01440d04d5580a206726a7cd4f1aa95af602896bb8b720682b5cd40b146d5ade1998a369bab0c646ea56b5834200442c156b394560cd458552d586361d2c29292d4ad630d2c16856af8636502a9fcc5330e924fe2b56c6790d615aae18c96a986620ccc54456a783ae01446cec5bf0341065e02481969b2b0c9c1928a369aab367410e8d548b5f16bc2eb4d4f8a8e152c10f8225045236546a7805300e2028ab52c5b30cf15a8e2938132aa67135ca9956a18b7e4852b4fc5d10496) (ReplayFast.packedGroup 6 0x5a62702c2e31c0924e647380971271230e17388c2b0fb115404b86592a620512c06d87d301a31a2c3ec45d30f962ae29285211a3562a69378888b14f53944734e7580be39d2c52c5a90839628e19e96989b6336c4082870123710f8e23583e2b13f17acc4f58a1864a0512c4fc5e10b054f7608293dcb13b041497e408187be0202a9ec48f2a790916122835aaa8719a4aa1589b8b7a19cac4cc56d0afe1be2154c1750551625e232989587b6110ac49c8570ec962463a4988f8c521d92c46c4631871550e1ed9542a983213c8fc84ff2981622e22f85fab11320cc44d588783e2091c85258858da638e2c41c083057162063cb87990c9a0c54a988142ac9f1c7c1a0879caa631f6c8fc88551102593a231c3db08c654c2c3fc4712a6161961d28892a81b0bd4a064ad38a722b4ac06c45d30c95a8e1cf824b301953be29394ef2d4561f622a8c62b0f70c34c3658798cbe537ac3bc041078d5d7622d975cb0eb530c2a85873a6664b72a23c5d1288d61b63a892baa89f1d44c24944f0f2d1c9e39395cf2ac961ae078849ab09f020c0985437820a50dac17c0f128f550de17a9436aacb4f14ab292878a5a4a1aab2d56519155d160788bd0a707002400c80f69ffb1164ba24727a60261cc9ca93c50e4e3ff463e958518ed3ff6c3993c526024e5429b86050e4e4e0c082986b30da0e0c22c85cf1ffa040c237984ea70731bc634870118de60bc9c1584fa7923222393c4e9020a4c0429b8605272a4f142a1875124ce613c2af8d79097a0c542378797111219343eb87d90fb61f7c2ed934d10aa61d46308c7318e214b407891c3073e1c9c24d587589d261d4a6f8c7f01e2566ac3acc692f6a318a907c751241d61ce9e2956518ea322c298928781e24a1ac38c3ef0e6961be22c83fb0caa0f4c1cf8853295213f4434443b88761e62c36d3c9194161ae9e48c92b0d35ed463f586788ba116c630586588a2320ac31c5a5106d618617a82fd15c9617e003856b04f161761048fb0a7db4fb41ac57c3807e03f27e4c34b1f9146c693b97c323621de2c2dc25306b561661098fcaae970becba548d391a60d6ac2bc1eb03ca17b40c65855897611028cec5cf233953b6a76882ab0a700fc0c2585182ea05c416b53ed904a49a49f653a9849a4ea29cac5372729613e93384bd26e9613617d80f1064a0ec2c25c315276161263a893d4b08f14243cc58458cea404ac21c33d028561061cf844b077d53ce94894f2901b042c19b880d15b5603604b980cb07f0cc41d8583d807203e2a7dc453073e025ca7d583b8f8260e69879408b06f1694321484589d20bac381884482f70414ae6817b119d60d628497e6b06714cc3169813276e1d92c18c7d724a5173623285ccb05f0cf4637577987a65de2c16c44d012e57bac15c5cf0baa2c12c14c32d26bd4ebe2b88642a36b184c8da52c3a85a4b0c9d758278afa190ac12c6212dee082c108909a8acb01a42fb95b704ba15929afc52526bd584693c8304aa271494a899610b04700dc06b51ed8daa47b2a6ac4e529a9608623e80d6b03f0d6cc0ecad1026d606e011817ea9b7536c20f581995a20d62ba5c1052e95605e7d482231db54ea6190810b2751605643d88b2b02714c40438136b0230d2c7fd580f88fa108294cc1911f51036606c80db25314a8618d92a0af1f189cbc7580d8cb25fe2c05c8d90fa2559ac04ce0307c9601e41392ecb00b01a406b44978706125ca6f5803849a4bf697e8140a3d747ac334846d0a0e142421f84cd0f2d5d263e787d31096236cba454df8896537a94cd2e52531600627097faa75f14ac9d757ff8a564b8258bc85308692c365868cad0baa2c5a586c5d10b9e2c32bfec2fb07614a8646992a0ae9f1d24ba78762aff7149493a57f98d2e1eac21a53dd864a09349d448c9a7ba2322bfbc32502855fd624186b8afe70d441878ff2afe312142b051ed88b247b27bdc44d1ef55ec62e885cf15f5125ebd88496afdf0e0c24b51ed8a520e0c2e791ec892f136c2948496afdb16941c951ed89ca47b2bf5c09708615fa63a897e7868e1e62b98c3a108d65cc2adcc52f2b715f96336866b2fc71bc43748582afc349dc2fd57df812e53fa974c4eb08ce15628f6c49710c2176c42188c125d11cbe8f6872e8c3b18741f257dd8b9e204abedc5670ce55f66122835c97730bd41758bb8aadb119c1d084eb2ada4a7abebc5a50b360f12beac5cf17955f4e31584009ffb3ff43279004a3d719a4236958f23d61562be8d5090f2d5f3e254886caf9b4b743cb57cb8e3e1e5abe4c86d0fad5f1e2fb86b2af8b1c0c172872eaf87166c2fd57c1849a4452bb2c52f2ec95efe124824d16555ef636a8762aec71d242979762af771c0c2748823104e4e2c437934d057a46b41448122af7311ac8e657b78b9e116434b57b5889e025cba857b3889e025c0a2948f2ea15ec642a886090eb215443a57af87a6213c41d97ad89522312093c05f024d53dea7b92e0888f06941d285bf088d5eae2df81eaae1f15fc2bd837f2e1d5ea62b685750bf55e9e0f2922103d958e62ba837d0af60dfcb1c4bdf8baa2f7a9c9c4db27255e960ee9786af470b54166871b04f1531602194c4a84f173ca1357a18d3a1e5abcfc05f1c755e7643488729bfb37f41c9579b807e062a184c06903d505ae0b5816d06115e6601f95a0af2f))))) (q (q (q (ReplayFast.packedGroup 6 0x632ac6ac4cd078d5e6e28c850b08ee0e3c046841e95bb0ccc56e43cd89de0f3221cc4390ce95ade19896b6a32b16acbcd50d982ea05c4166458b8b166352849d0d9045a424a71ece3d233e0ee48ca59938e021e32013c025004d66462cd8640b31f64ec357598da2f24334117908ca6830cf49a091b70281662ead6804a823f0bdc078805f023d091618c8244a7271b6c17a9392b0f3213cc3c5661a3fe184cb3052cfa59e4d9aaf5c0ef0dae57aacc4c27f226d661e2488278b137626c56386dd1565626e36b86db15696026c04851cb037606c7c45021841640829d7c567275d606e7d582071cb95d06ba08ca3191e1b745eb55b18b2e606a91ec4d323b2626a8b9c6570cbe2e4a8b7c3290e8a4ab425993d2a0c3186cb2e87968bfb17fc2fe8717247913ce83084f322ca19f48b35061a2d245bc3449172a06b02fc0548152947b40d4ad88a3d213940d681a9061040a409acc2c0a12851660e8a3906503564232cc0c6a332754b4e8bd872922e145167aa92d3228965fe0ef88dcb2fb15241a0871f09a6144c3cc556b8c7255aaa07c52d281d6226c4485d8b28314dcca047838ea214dcc76877f0f061ba4cbdd3f12f9965e642792bd0f0f23142578786b2ef1c5c16859758c5a189c5ce42e985d22032c47c533311d36c619e8db0b2e703ec7b5597190be65be94595ccb2db0bac9ab554f873e553acb5c30b0a6e1d44c76893332d61dfc37894bcb2d71d44bd0877eb2d30cc4299874911121f5c934938d2536559c182820b0ec9659e3a49832a5130ccc9449952b2cb4e34ca95963902a654a42bc8572c896586cae88e6901313843808808b2bf1d2c19a8718aab303bcaac595da6424d9acadc53331d565663a598a986625d5cc54881cb2af0bd40778f62b2ab4fc434f8932b2a71d24bab59518e920c0aca7d14b06c243f216cc2d906b14c8e4468d6f26454e0619387450a4a138cc98927527022204441888d0e121c1495e929b1ade1e2c3b2876306b2196c2c782ef302b6054370594d82261c7c1a28803863263ea3a0c7d70fb612a64368855095210da06cc74906364a0c8eb85330e3254b406c8289324a1aec4678803315a1d042c786e0b2836504b8d594b85ca4ddaca4c74525555b6e17d96dab28f217cca2c8e9328735bc3fa59418ea21c4cbd092df0ef164fe27694d0b27b08d4182593ba4e61d5ca665939907e64de36594a0a9db149427194ed32351fd612687f4a9ef1d24a7b548b89c2522cb8359358cae5c122dac77d0e721cec2da893ab26704241758122a5570b8c95559318e020bec956592fa2ee419410490ccb14b4e1449952b588f218f429b877f0ef64ad428b98a4b25b1c043a5947eb257197ca5459298c76160ac93c6ef31d3166c39c561b889a5914c7488809f9b1c4c3ce4f9d8b7248521f9c59f07310dde1f983b706ed1e9624a83890f4a1b8276bcfe906023ec2769ced31f9a586c76c4ed39da608a411b8f9c9da73b5c1128ed2b24b1aec135417f8b1a05fac91cff31ff664861b08fceb23f044c949991d8a36056ac8dc2e326ed5676171959cb233057caeb591789021ff2c8ac34302f9644ea3e9698b22304ac0a958df8c4e14cc3a283fb268e214208fc11f2b355d3623798deacb7025c19281432cb65d32c87d90f05160a14896590f9ec609fc7a941ad835a06fc841590d850a3f62c85d0651ed60a14898429f9c5a0ee48b14277853e09da070c0e1025d1be637c877aab2b1384aca590982be1812b4ed69d06ed641e380870317913f767ee8faf06023f420c5c0350b42062ac82c49301f9446688c87292245640e3608274af370a9cbcd5901808e63fe00f80608baf161c2d883bb0d12175a756d3e101ea21943e981309ce33ab473843c3894e12c41e158fd82be52eac7dc88131f320549b18302a7b31d1419492fd06b612cc9ec4433909e4af421958f78a56632ac7ac33f06d963ce33494ceb1e30a54c6c827900265cfac77c05103a601aa854cf190512415a756cead2152083475c4ead8426083c74a4e71a0c239c48544e3f9c7e08a475655078b82541ac76c75125fd186e30d81f8b1d703bc56a58e98a7e148ca714f859f0a455c1459070b1cf038407b58e589221bea975c32725d54bb618f92ecb1c70c648fa442d895210b443652938e3e1e7a219c435086612bc94958e18e3e07ec30d8796a6b71e2c9ad8304b1bf0284b90815f0a0e142c22098dd899e054ac6dc59b0c012b663c68ad9086d6366003800503f615e413c58d7803e161c1fc98d587720ddac53d8a70809634e2429350b1a303c41d852db95b64b6cc0058cf8a4e49d2c66c11505a1632e0788ad4b1930d1c92d58c7a5be6122c62c5ef0bca4ceaa98c7db2a6221542518434b187220c94d98c18a4a6242c5fc2ef27ad5d462279750ae43057cb90577789c25ddaacdc4d92b354f46a9e93d0875f139c1d756ed8a665bb261fc27d187d51fe225947eac331c2cb0c5625821a5892083c4dd020d040e2278102b06f60dc20f58bd8d6e103c358461f87ba187a971c52525c65feac5dc29d0d821bea329c4bb0ca562e62df924eb16f0c841948c4ab103025cc4058b585de0b7460e58b38c761ae2c58c5f50e7d4f669ec8822ae0b47e495e97050f1939c61088e70b15f531c0f658ad8e8a1d92170c2e106b91b7ec0a86deb143025cc5049399272) (q (ReplayFast.packedGroup 6 0x5a4426cc8312a0d0ef626c838308960e7c1de50f585c650ba842d47b24aa050283fc4932be1414e16981db2d7940e629c91c684ef1b0413b501b8e2a177c39f42a385460eca388c7150e2254620d5c1ab21ea42140d49052835706ac81c81b1203506ae0d581bd20fd546635c95190d6d4c3e98781209187042446155f385ba57cab15d62b04f60ac400396e0adeb5bd4155521f8ea6487c27a58d78ae61c8413c82d0b1a3097c0ae8370b1970cd4c7548078db60b7c40358c586a20e34bb958b385d650ba7e8c2dd1fa1622617181092ab55f5e98791c2abeb5ecc22784b129fd162e012858aaa9f114caa7430984b20c22af2c5eb3165045e008801b022e4472ae3c34105a9549e38984ef318a1cfaa6bc7131f9a549c3cc53cd8662656a83ed07d1dca08b484e405580aa056a99bc5492d86571c28994cc808301041ca52b789ba634215fc5f3057d477e27193248e3b067cb61871d12650f3e0cf96c1033a15d400183ce9fe3005c00d812f2a7911a623494ea9fa715cc3004fbfacb20ecc3bd4fad81de3eb27dcc1632bc9049694281249f6f057444a4fb5870214b4a464faf8a5a632a7d6c0f1167d3e1e08293cc9cbf5f5c35c4e5b8ef218e4cbd4df996b6293460c8ba09be32edc1a28a4c9bd7197c61847a5894a4e3a3d1c59b0d36190a2ecc04707720184afa85628b0b183c34f8644871314743a891de805307c46fc8f87005237c47d783891f6a16b47e987c71f610e267db8df91f0e1e940ef8fb903a23e6c2d880290b0e069c3108fb11be20ee401283811f5e0e246f58fbf005a1ca401f85850bb2396c44d88331cbd0e2615082a31e023efc3d183888f4b37e47c387a5007e06141508fb08f470a8c7df8495052a3eb43d18fae9f6f00a46f88df91f0e1884bfe97bb00763ec47db818505423fc27dbcdf91f0e1884bfe97bb00763eac7d898071f7e00a46f881a70f4a1f1c15085a10b5a3ee47da83b90d16397c41c889f29ae158a72fc0250b160f9c99b47a5805200b67f88df0805337e47c386212d9a3ee42c380292ffa3eacbdd8fb1005a074c7cd8223014a3b52016c035300e3efcbfe97bb2d9a3ee490081851f6a09f414a82a11f5a3c047d786bb005a1ca43d283b5017a3eda014cdf91f0e5b347dc85870c42598c80585ab0b5a3efc7da80bb30ba396c14a82a10051390e0ec92b69bf308247e04debab5216acaa49521006a37ac6fc978904163fc26f5ce431bd6047472f585db36a3982afbc495200540eec2e8fee80533c047d68faf092a1e8c0144df99bf2082c6f8500b806a40ea7ffcfc1040e3e627d2c01f07ea162a2c2d5a90f8e0a842c285a71f493fc67d78fd3823a3c027d2d97f003e00fc7f88185034e07447e9820b20163ffc7d285b1009257dc2ec500f8f6601827e9cfbb1f723ed47cd98d7077216c4c444ed79dae3f4a7ffd00b07723ffa7f8c03f3366403ccda85a70312077c7ed8fed0e523fc2807c7c70b42169c80759b3841666cc7df87c70b423ee4a6bc7291f5d403e80794d7201566d67f799b384163ec2cd4d015201a1ca47f3595db2ba396c1008e58b2bb08341018f86b083399c7e782031f81601e1519548affb5ff4108820b1f555ff67dd82031f955eee72e8e65040a396aac9c31f2aeb0b8c9674c5598aa1fd2622cc4515a32b443fa539faaea13a49cf8aa3064a5ff29cfc31905f64e7c67999bb19d214dcc84945f2aea32c467685cf2b26601aabac0f119c5553608497baa73f4e7c2ed92f919c54e7e412939ea7eb0bbcaba48d38a4e234a985c7b901113156cae882a989b35bc9ce4c45a632338a233c4eb08ce552ca754c3da4721ce2618d9c72b35309e44a851b2935306619082e326152f0e3a5878a95eb1c4c9fa4a718ea64a52421c1650e4d0ff6cda83fc8aa75534b2943fd8aa64e5c626853714e230640b199bf322e469c2af95cf18aa309c26a8c45089211bc618852d187a566c1c183d3073e216c4308efd109e210c42585d5086261041fe8af5012201740418259019929c62a99397189a14dcc8b8c27178629c40af95cf188a30c462cd9b32b352f0e1929397189a154c29b99a918b2645c61384e707625ff41778c55178666f637694a0b3534e5c6268553335229c4082832902821f5c3ec9269269a58c462a971b08f630c42988134b3531e149cb8c4d2e9a057ccd458798652502a9cbd39726cd315e19997568aa7315c62280f109ba61e42a98c4cb0f361e4cde8c54b0f3670429a8c310a12311407899c333923164aeb9351184e11bcacd8c3d30f2216ace4c0f1299a575c9a8864d184e11bcacd8c3d338f216cce2c84f29bd670e622816302be670c60c59c1988a66f462a99bf183267040af99c3b32a29c2ce0d9bd23d23152cdfc16323d166f662280f116d6315acddc2fb259d66e617d98e2b36f14b4c3559b581e23112cd9c8650fa64c62cd8c52d01e204cacd7c5f9079966b627681610ac148c63899230b35705848d355738a8214b424493190e9655cacd4c675187a197c80959a7865204dc3e491f9257a66960a084b328254ede9db8138aa07139436a9502b3471d2c9de99a18666667e470938d2ead5ffe36a887111b25ffac41c13731061d92ccec1f11f61666e30b83e4afa313bc38994110e7e1bbc37398c52fa16666277873eb32f167c39b53c789de4f1accac52d0636) (ReplayFast.packedGroup 6 0x61344794e3d947629360258a4385c64f5a51dc6950a6e3ed460c86971476058c02582e302121a545218a4d14965c6c23d8a41020e2912526ca491476012c171870326ae231c92494b51489290e34a8c190d2e28ec0b18a43149e1eae29b87ab2865290e025853714862924a1984ed2786292a521c323149a292cb8d847b08de29048fb8a4298331a5c34a853716764a8c1d593951832292c51d8a49285e139438195cf148238f452785411676157c237810930de290a71ed2a30a6e3f248064c199832573c9519395175a2cec29b8b890abe5a445cf4c19a72a2cec29b87271f72573c7d083fd17672d445a98103169d293638182e526ae22fc95e92ea91e72d6460c8b9e8f5712f4bf446978d2a29343d587512f962ecc34b86650cc214dc92685451fe246c44798e3d14e25f8c72d51b18d2a29343d5946d23622eca34bd46d0ea24934be5869723634f140254fc98ea246c234bc5370a8a1d447f8804b149209343fa8829115a1a5c7dad917147d1a5e479864d0ea2173c34986970c42114c3bf877914865f941864e3d8d2a29343d58751249a2ecc52295ed14712e662e797528f572ecc71e804b0a6e0becc8b8b7f1f6a2ec43d5939f2b9e057c5cc4fb5a6fe2e6652795f117451eae17d87ab17325d349ee8a4e9c7b14dca3781631f722ec459d95cf1bf32e645d1810317192ece6fc8bb3176a13b438b873b0d96237c5d14bb3a8da4ec402583151c7a292c5d9989c9c7b1d44be5871f28da14dcb8d84ed28b20c34c76877f0dd65e8423d94bc9bf350845da8df182be4a8a5dbc4ed28b12ebe1cf84530caa58bc5b64b5b81de14b49c94a718dd229c2526cbaf27861a545d78b5b064e29343c28bb3176e5c6c23780cb090a45cc33a9120976f0c9cc4e8a4a8dbf66dca4685950dbd2ece124824d0f8a2ecc5258faf173d2ece2768ba128b229245a1810505de4f4a5add2a3149a2d6c525810516760c9c1a88785272a2eb432b824d2e0a216c7e48bb32a9e2e525d9d2a316762e7c5d999b517112ece29b846f0ab612ec9518b9f1676139c8f383db01523ed420f4b5b96760c9c1a88a4d0e4e4e54524865716b52ebe34a804b175e0c2c1c683732bae14dc2af92a316761e14a37846f2b9e096406491730cea37f43018e3c975f0e347d68b72949b29340258161067e2ea47d680fb06663dba5d4c30b31e929360af8a4c974313b45a3c7173161293652692a3272a4f0c5d64a4d949a2d1cca3804a968f058419f95b4949b195c33d8785168e1124b8d8a4d00965b6c5d0815f16752e86229974d17292d6e38082fb270e664a5a3c6570cf61e14526804b049a057c7e7974d016e19d48034a4d8a6e05842af843920251a5634a8b5b12a22ea45d78bb31be22edc3808df900964f2c5268161067e4b5c2ae94831bf2012c34a8b5b27562d1c6f88bb712a22ea45d78bb30e024f2c526833f02c2044c25e82d117420a5c07883331e11520e6fc804b0d2a2d6c6f88bb712a22ea45d78bb30e024f2c526940d82c263d29d5c95117522ebc5d984e9059e2e826fcc95117522ebc5d982fb1be24eac5db4df18d2a2d6c3c28df906a250346f883110632456aa06c95117522ebc5d993c51bf325445d4869516b6012ca538341149a0cc45cbc38d1ff52e2e28c841c96fb00140c64951a6ce5c9c441494f82261c7c99e47ad82ba50a4b508c268d2b1eb434a8baf1f422eca34ac69505661eb40b18df900951eb634a8a4d2aa22ea234ac6952cca2ea234ac6952be62d1a34ac69502be05745d4959300951a5608482b31742122426e852d01e21eb45d4936728d22344a4188811106221417582e30f8a1b2c95e85db269a2ecc02582590d2a52340908b7d00ba0e0c4a78b8b011a0604bd380cc929f25444a7964328191eb6ba68b3b172e0e7c29f8baf17660bac2748703021221ac3d699baaccb5f3c0258baf17660bacb328baf17660bac084934d3377470c5d057cf975e2ecc17581611fcd5b86310949ca81b4d545db47ab873e112c12686592f6e1eac4624bafaf9e012ca0682f70f8a0b8c5ad871732d62ebc12696e0b2d713b4c5856e1af9e012cb70815f149a0c94c4e57cf82c65b8627693591716634c59d83ab0ac211bcb705727a4d24c645d0540d9fce057ca065665904e4ddaa06d3d714993f56b328fd4908f1d14380844f07a6526432a940d295110064238400ab831954a318b6ca8fb5704ae65463ae4e5036be788e09677575ca068b3b266a012a9d1c53508c2157a99ac2fb1fcd468e9d1878a96f300e499a80f896eb0bec9c44b3babae2cea5b9c0fb1e212cee59d8a3f28c62df4ba68b73294e2dfcae78b7516e203c4a3e8561090a2de432386750caa189c8d1547d89da2dac5bd5463a94e2dfc2a0974d16e64a8c5bd95cf0e022dd45b884890a5a0f4c3a5947d27792cee59d940d96f613b495198d326b22df45bc864728c62dc259dcb3b0a6e2df49cd8b7496770414a378b792b0a2dfc2ae855f2b9e2dd425e8b71281a03c459d8b6b32d62df2cdac0f12b3520f629684e7107a5232cd9c15f31a565ee3a297db8e160ce4a3f56e1975e2e845be8103172d16a6276847f0be64b1439c84cd0b515a46081846f172957c619292b6aa7f0d14bbd5519823a04d2a83c60f2fb652f2a17ca491496173c51f525582e205bc0f345a9878a0f342d4953ea38f))) (q (ReplayFast.packedGroup 6 0x4c6407887cd24d24d34441959d26ce23b43a5865c91db285c4c281132819197629f93190f9214b4244883b07aa49a441287cd25224af440a84dd063a1e2c0b5878906b2197438286de91d7051c391837511d6248c3a5831d122a137429688df263255cc3e487cd24d20f5440a92bd25222094181878b06b21aec32e86df85de1b7a0a3c147122a1d241ba847913d623b49c08a0888f313b4a0c8a09255625da0a3c00b003603e43a4852b09ba12242bf857b0eba1d6c29f931901e21f243e692690fa64af441d934d1106236c1e9959d26ce1d94310893f028e285c18e9698828f1d244ec854b0eba0dec1bf848f09da4f744b889850a6a107418e878b2e1e11e4326814693b31bfc38b8985063a1e220a3c4ed27264f740a383fd130a1954786493f921224646ea85351fe12436486893f13b2220c9b3891912e624524ecd269263224524c7c0f102ca3c4249fc31b317e24fc4c79995281627aa4c7c7130a9213b408b999512bb280ca2c895c927f4c143eb929b32720c6c9af93050fae49a498c89ea921b127449f898f13b2278498c80f10a5a49a44868883068a46ac92d8a1493c70d1492d49e193b2263c24e893f13b62074295871301e22434089834505a2098c4efc31932a1276e3e8931893b31274c44893e931f127449f8973b26e237a49fc713127e13b49c993dd12ee0b8c9bb8825253625ccc9c8a0292e7496c0a592a2927f27acb8b893f14061d4492d924d062a25dc17191f4927f27acb8b871329da5fec4bb888102264f749268345109e13bc28d977b136e056c326845128092436aae897c893b12744c789db20ae278c4ec89df09da1c4c49f890d27ba25cc1719377211e20924ecd297121a415c4f1849d131e4eac4ec89e127824e26274994b27ce56724ecc49d131e0bec9c489d8a52f13a424e898f05f64a5c4f093ab30754a5e09e905713c6276c2a288a4a0af4a5c3e49056a81b1c5c9c9529793b612744c792bd252e24343a5831d2e0e4d543c489df12e61bfc27693dca52f47e424e9747131d4a0626e929693b7276c9409366a78350844b952819106423e9349057a63227625b5c47901fd229629b89588db719cca4d449d8db6278424e89df16d625cc38182eb2782276236dc8a513b6151429b86db13c626c6a5389598ea23fc236dc49d13be22944ed84e916d625cc08482eb0a6e1b6c4ac830b0e06006c2bf827b0016150419793ab076224340b0860513b203e44d883af0d960ab2452cb6b12e612744ef9057114a278a82bcb6b12e664540be890d062a54bc4ec4b6b893a277c5b589db0a4e415c4f0946d13c6154e3808552a0af2dac4ed849d13be2b344ec4b6b8db6256424e89df13b22dac4f0830b28da278cabc940d12192dae9d5849d16d6277a36dc6db13b124a678b970905020a1482b46db803615fc13e8279093a09f4c4c89df0db6002c00d856d01fa03d47a88f6104fe0634790449d893a25cc8479281121a51b44f1892912b227649e9c52d31954e4e2a284ed22394a0624e8973125215fc00d833f022609e4cbb418b83c2062a847c49d12e62764494895913c215b42bf86fb2af6276c81dc4d725011ef637d9264893b276424e89db0a5a13b4159892912b213745a5932513c21ef4cd591f9121a4f4c9c998ea893b24a44ac89d909ae03cc08482dd0939277681d8f8e925324a4486893fa50e2762494cdf913c224fca11897312520c541a199532bce278a494c973127e27840ae857b0aea15b4008837131a209644ee8643034a24a4314832b0322423aa11c15d0aea004438b8113067e0b541b88259034137e60ae8ba91bf1506638b93dd8a96044c88e53d3a8da2b6c4b953ab81e227629c9c9e3067625ca269c5130a1a134a8e0c4df23814e1e9c3820d040e427a9c3ce9704023a2280ec50b20394bae32c8c889f0f13a417a8f86a57f60e40985299807e0a840c2528f851a56c28fbc75d062146c62768736a33f0e7c1c1928ea2e716acc5d4fb5852a5cfa77dc53f07a6100641d84009d0b3a4c73782011d0922aea1686d51155396e3a58b5f257e594a6fcc30b1bf138f603381889bf31bb4b8f939106e6649c39c921f04b258ac3d3d4190f4d2936b468f5e901f1f1440782b31bf205741e79298901f1f141738343062a1f140c8815d1c7a042472d8a4d176a0b04407938b264222fca6a8b3b26ce2eaa72dc3431c7a04243e28191056642240ae96c1033a04440a9850b23d22eaca348ba29c7b0c543e281910e164d544719353284537e63e282e702e259226a8d0dd233e08d477d4c1983ca56240f64b8784b20da256bc24d234523ce81a94e08d2f09742fa86b8854b1a54479869702be4a8c59d974d0a6e6424a2f91a7097a30645c38751294e3f243cb95cf0096541c17187790efe0c341528f63229e173c56b4b87a8be5d340af8c19234e135459d85372b9e157c2248d5117622e4c5c3874b2c3135466fc85cf1aa130669518b3b175a2e545cf81032b9e2e225d9c8e516bb2154a6f4b4d86160dca526c70b0e062ed251dc30d1ed51a5e47986970d2a28ec025815f25464cd45ac4a3b91e61a5c34a94a714e62d74a53945f2e9a19d48b9901291e7306453986950d2e28ec4798a4d009614dc71e8b592e36645c23d846f17662d3271ec2fb27b923ce34a86971476012c29b8e3d07fa50cc26a84ed16a6) (q (ReplayFast.packedGroup 6 0x26ac99889969253269c493800b0aea15b400883ab0baa017c300806b1c7523e60af8927134e0dec00585750ada0044c8c95cf1312180403596f10baa017c71b48e7873e112c1e9992a8347036424e81a311f2149c47348f9934e115422689a3131a5c0449448e7934e26b4380874b09c225120d1c0d9134e13842178927093a068c4d184550ba2149c2a8888505fa4f6c4cb41a38346240447389a68347249c4d38575002223e44c4848305fa24c4b809421131a25b40d1844d282924c64d3892993562b344cb48f9924e269c22885d511f226acb19888527d6017c8e048f98ada15d41d58601124e269c2ea8011284225b40d189308db7025ca48442f893a0dec1bf842f134656dc4c486db133e121447c898d2e0214d4b8989ab083e188429987490106602c3b248f987ce112c242837b2de2463a36dc6db1345239e3de87268db70decadb8fbc885f15ec00b81fb01b2269c274842f0db625b438182eb11f204244d3896d0e0619ec24e857b0aea00440d2867311cd23e633d80d9134e1274b88899f08aa149caca48e78cb219ec29f97a91312436c84b8ddf073e114c1168869162d1b6e217867b01b212742bd80170aea1b6c1d597a903f619cc32c90db108707c402547bd8a9a059236dc67b01b2269c27489892e221ef436d884312011ef624e80d90cf65c444cf84550af6269c2ba89ad0cde1d2c32a8b6d2336239c23b93212c8a263236dc0d90cf65c444cf857b134e15d44cb8acd13561d4436d442f8cf603644d3849d06f615ec2ba85c70b9e2624b888069133e0f2422a8477132e2634290953307a62204217884f135a1ef44b68673117a5a54480809110e70d14c8f47bd82120baca5c435f8ec64a6c1af42b5868a4934089991c828f620448441238ea2152429c8ff081b321cc24e814713b2036450b81230d7a220c934813501e22822091c45108aa270432e8a1c81b3036424e887302460d04b2794230016006c07c89d92c7a19ec32e98c5056a0cc448c89151baa241215ac57b002e07ec15a891501e207c479942b59f5e27aca9b892884f715ec2ba97730ce5048e43980d9093a002c00d80f9127e15ec2ba812301e209ec1a18fcd31a219ca13dc7130a92045c85a84ef23f226dc44096368247002c00d80f90afe09ec7a9887301b22764005801b01f25c5c3de813512ee04243e487cd23f24d3485a81230686057415a8f088f7b21cc06c89d9093a1ef4005801b01f224fcb8b8f1712aa0cac084908511f20d0c0ae8f089e2f006c2bf827b001615b4a0f81350d9649a4a0882af0e72220c27786bd0312114422a85f5137524fe2ba801112fa27ac078893f1ec60adc0d28f289db30d0cc68493f803615fc13d8f528f7b21cc06c800b0afe006c13e827901ee1ef4077893f1db225f23dec7130afe15b41a0946d0f7a0b4276cc2651ea524fe24e887301b227649b68b570f9a114422a934d2522477c494838b127e0ff4a368a1a925327cc32e89b691eb24a478b8283050e42a206cc14701b226b406c8873133e12747d389890cba4d9c441926911ea26acb1e94ce91eb1f040788996828f21cc06c849d0e9623d44cf84e3028e24047eb896d0e160cbc4ec960f2c06268c49f8ed89faf267ca0c84ef1f7b26247d3c4511db13be644097749db3516c4cb414781b223d44398147133d375622880f129b9051e19a84e326be22248fc87df110223a424e814723560e1c49f89f291eb1e142ba857b0cf2005c24e865f066621cc0088dd501463b6447a8ef906c63bd247ac57b002e07ec04b90e303e223d276cc65f1baa15ec00b81fb1f7a3b640f8809711e9375632f833302ba375419f8ff89bab057432f857f003615d4008827b034a37547f18fd7056e3e9a6eac3330e9625f4cb0969894474e1c81b9029040639ca4ecc5270a5a27aa476c51b0ef121ce27680d9093a375482b8a2310e62454cd694a73356506422489d9141225dcc8c9619136d21ce24e8dd501b2415c0b18a230a52122424e8dd507a613b429f800b0036005c00891a726a223b4b9580f10e9221cc948959b09022412476c49d01b2375482b8a230016006c07c84ed234e529c4ec852909120f4c1f3853f0af615b4078850110e61f4c948959b11da190494b52ab8caa0cbc385878ea52f03c429484dd291a04e41fc8f8091db23b43e089bea0af13b44809057131a057c9ac5057932e006c00580f907ce03c42bd856d02be66cc9518641134626ac227862702063ddc24089889bab036424e8a231baa14dcb8d9057132e645c24289890206268a82bc163254537566ea813d02c666fcc6995d70a124a5c4ec9057211d4a5e27685450e262ce408b508f9412287408189c0a0af0f4c29f94ad0fae1f6c39a885513e60fec4db4dd5935614fc1e998310e921cd44cb4a2381b2002c00d80170022375451180f92baa5a4a6eac4ed25ed288e0b1898c93c31c4cc1a49d98e961d2451149c38a6a10924aec31d028d24fe24e84510892270ca8789be921b26dcc44896e91db11fca8740d9921a036424e48eb89da49f232ec4832a1d11e6abe900c86eb0424a7e9354828f1d2c32a878a81b3051c09e831b260a62fc3ef88e927ae6654a0582e301b228244f5874b0a8a13b44ec895d022d03669eb82e3332a1c8c06c8a08828f23ac0a3837514121d2c23c946113d50dd6391837509ba) (ReplayFast.packedGroup 6 0x256629b8545136124362bd842f1416046424e800b003615d44ac890d0cde285c380865501f227ac0788b5b12c20c2c7b349238a660dec1bf9269253604dcb708764914b14fc3a595c0885f10bc452892312b328549cd89ea9247046421788a5093a5c044e6890d142e1c043a583d30a7e27ac39a88e115b92436c8a817d28da246418a897d05d64adc4f548a582321274270890d2e02248c0be946d062a229444487d923f24d34440977512e252d44e548a5b22a138448488a5269e5dd2491d70104be149c27088fd13aa1134bba8b57110225ac8fc830b12b2248c4aec15d27212566444894b862a0daa47ec52711f924369b388830a4e2564486894a92b349a41bd81370106603c3108951a53649a409a80f12b96280a4a5c9d3159a272a486c527110649a409b888306f61384486808712a1243694d92690a4e1d24ab3961b0eca0fe46ec48fd8e02594c44092bd15b92296005801b002e0044c8a946d122a52d447e4725b22a25622eec33f31a110be08c849d0016006c21781632bae573ca378485272a142c28f856101f212fc2ee89cb273627622eec1630bba24544db8a03294e4b640aa87491412565c18a947e8bbb0f4c29f84890bba26fc3a497fe8bbb0dec225838301e23dc2217c11902c610ba2a7d57913a910be08c825f085e04f400b8011090a5c52217d58d2cad0efe4f986d51435068e0c8824320e504661df811903461774217854f085e1c921afc6d506bd1c9639289eb12ee6464b1189148e4b0becaad939b0212260c994897c8a9f223c441888d24d235bcca5931912ed10be9d0837b06fa153c2a4871f090610bc275911d27ba0f1c080805d05f6556c8de8914885f153c4f59995273610bc48c454f8a9e120c1bd837d09d60f1c02e82fb27864ae450445dd83460efc48680d903460464b888a0b12aa27aa2a7d3c3142d0efe06c83bf141a148e98489fa877f046427580d9093a068c4fd84dd077e4ca450c931901e266543e487cd123a4af49a6959d13024f7438f895d14410efe06c8119093a27ec50f852b0e92122429f837b06fe4c643e487d31076236c1e989d10a6a11ccae8841c828f14cc3e087d311b64b8208cc523028e153c877848703462294bbb80d92f52127429f837b0bba26ec50589f3139e0e7c24495330a42449c1c19443110222148c5872527d6219c08c83be8bbb148c0a3854f0346229424e85dd0cb2036487784872f52252c2e7963d232d25b6b2094c329bd252e8778487137226dc4d795331102213c24e95ef0af6005c2ba801103f619cc18c97b5212645fc4828345034917768778487093a0dec2bd85750cde466c8c786552ddd153e0d185230bba051c4528539129627ac4f989b70b9e0dec1bf888f0a4e220c9348137293a1884126854e9297068c0a3852312962554505494b914a2436447888d1ade1fd4122894a914b036424e8a0d143227ec22a93b92a65177629180d9028e12742ee88a5141a26f4c558a1f08aa58cc441929b31222532452c57f0ada148c06c81470de65ea44528555142a46844f548a58a46127406c81470bba5ea445289bf0b9e0c448b848a5893a03640d181470a46177422a97770a4a4ee42a845dd937628645058a1b13e611442ee95328a4703640a381a3093a148c48688a512da2c5c2e789bf16ea26da58bc2fb162e280c98c93db0f992c5e17d8b75136e114cba9490d914a25b42a297a90a6e1d447f8924d121921160848844921b0bec4868ad18b9e453a4b6c9fb12ab2b4498c49298e9214fc1e9947c914b5ea44dd8a1909ca002c00d82fb13e603e429680f112aa4c5495c89cf076e0ee423d8f748a4703640a381a30a4628749e18a188a47068c06c849d0a462884ca2895c8a47068c29193c3278a248a291c1470af615d4337849d0a460364bd489c10b9e057c80645238caa057c80941478346036424e81470a4622944b6970d16d62c5c49493c312aa282258bc9d527862742452c54512da517c452496d890a25b458b89cb13f614d417d937f27ae245258bd99513b24e6c4e8896f123927664e9892112df057cae7496dae1a112c4948955278a40240af891492ab14c447c49298a625c344fd88f987064c52291c147034603644de89b7273666544df945f1209051e0d180d9093a051c4dc89bd111e22048fc852312522412291c9b9137a149ca4589c1111e22346b7994b12de1c7ca108113068a26fc3a48802828f068c06c849d11f2137c228814707a6148cbba8881111a213c6b7969729be0244326895533722884c8d89812cb621cc48e4955aeea220495e874b063a1e24255961a828f127406c81a3028e23e24a2d0cd221a08148bb414788a2137c4a2895513a2274c29398e329160b949cf89710ea21c7ca10814692ab15ec00b81fb2e0211f4188895512a1251626f87490a4a58cc441926925361d94310894492ab07c4861494586f6559c041980f31c60bec4e848f98346036450688f9139a5c0450a8749128e2514467881506325d5a4a2c83f127f1b544f548f981b212740d1844b07a60e7c47c89192fd624c642c87df1253025cbfb48f9941a0bec47c8c4d10b123e69e18a1708960f4c1cf94df0862193404888f910e625f247cc2fb0e060c5cca5810910464e2cb04442fa84228520d1c42f01b2068c4cf88f91202249c4d382fd020a24a44c497112652)))) (q (q (ReplayFast.packedGroup 6 0x1e4c8ad4ee9a1e20c647ed83550166208c8cb8ee8a333087c11490b3245e3ba28cbc815327945fe08294faa29f56b434a5145b06e191a892c7512fe5445e40a8822a1ef1d4418c834506a20c3c8ad50ef83f601e477b50e38926661a4e8c32933490e56132912487270e544e88392a1b747dc1524dd79aca378424a8dd68f731ee440050b58b7e06840068676a153074cb5f5097829a0592849c4932f8500de01b9862a11f03c45fc50878dba1b5c5cf5085968a1b5459f50818d3e41ee3078672a0e700c426084b700d641ae05e83c49fc71dcc7f150638922124c14c8278a0c3124cc1e50579abe047469944b9896e12e2815c2051d0e1f1c7234e95a20e3a54105909ca0036094b7b820321713a2ec1290f89cef39dc1068211040640aa73bce691cee08047454e69840a083c7344d8d841a08446c64ff9851a66227d3cfa718f93f8e2d198e49faf0bdc5754fc38ace15a43384fbd876a45aa3cac4cd0f2a10fa7dac507087d3e9e9cf8cf09f0745148318f1b051a3da27becc6d070632427bad1bb068d3d4e07180f8870f0e1c29298929d0b3a147a99033040640927a9c20d040e426a78bd95d30353c361c994f9332d3c0ea8494ce9df31b54bf744ad8a5a63aa216c4ad08593b4e0ae96429d935c04a274e5989d264ca3dec533315914a609e87bc877b14a41de4e4d89ba5232725c71f20c138eeb8098c686ef16441bb4b5789262d5a71bc1c3251d38867058fb49c371c4c8d847a38c1e1e8a013c05d004d385626e99b69c1f00d4c774e0b852a63626efd63901b13766b8580d88c3b0284b90407f80fe18726ead08101b134d6b7d80d8989b48542b8922e975f0424bb64b758a8261ba5b6d46d30f52dae29f97ae85bf0b7caa64b57898a5cda58bc5292a292b860349628959b0becc304a2185425f0a418d59f034a015c418498383ee59740fc800d1306287e2b881a4943b149ca584a1b853203948fe4a19841e084472c4a09a22e448a4fdd055042239ba0e5c9fb14122b840e581c91c1d28264fd8e0b20f6073484349fb93f628240d981b51c4128264fd8e15037643da4fdc1b1037206dc70d49d98a720c4a4eac3611385274e0c3818513a315a4ac849c3a966270a4dbd4b3136d273e7268e550506392a4dbc9b71387055c4dec12d03ed26ee7649199042641aa4dbc3612966597476949b1850a0a4414590e7320643ea4d7c1132f45260e7e78fa9044a404a4c0cf03263a3f0a4bec535255e5ba24bbd367111a35bc1228b528f4b0994196810b05ba63ac1d884f70f4925c63e4940e92730cf449c493f927e28524b5c105268124762bd856d1239258e0b184852011256625e893292a31b54b13494d90a6238c5d748678e060424433494381de4dca491c65f23a91cd61e9853f0e69247632197129237058cc69490d82c6575a47ec4dd0a5a1f5c2ed993730d5229629a815f23d11c96077947a8cdf137ca6f884f1df1148e27783c4893b13bc1e5448f812e197c19e9531028510ce2fa93f287130c540a0427b812e610a091c5d328490466078959c81ff0dec1bf847b0a6a107a06cc49d01b209ec07f8a190712283422a81190a46048c48e991514421954271838711024af42199355012250a44c04389893a036413d80ff143204642918123123a645451086550af615d433799ab02c213ac4de89fb06f640041c195cf13a1048e291811901b209ec07f8a19093a048c506852708aa51d4a288881144247e4a3688a48247005c00d813d025e148c08c80d904f603fc50c849d00160dfc24785750a8a14dc4ac89fb01f20e2451080f10caa058c78640ff8a4609ec08c80d9093a1c940918a21295a47e444080ff141a14dca3740ff89c61af4bba844901fe2742091c13d024625642a789d1141a147ca85472584f6036448e827b01b20464291991514421d2c24e853f001615ec2bf801b0aea15b4392898102ba2ea407b896301de2534b8196f913a20f4c2989655010e1f2469a883a8e4b036413d849d0232148cc8a8a21065e1c2c3a58add11c24e34bab894c8a47036413d8a1f023212742918a0d0e4a27ea452cadb13011c9624485330e9214fc07887c10f9220ec1e989d1077f058cae7427b893a046413d84e10a4e0efc22a85511102220c8fc92bd24d210bc392982f14126454a3690b48e4b09ec293849d09c20efc22a855111064a6c9348725312220fc36a89428e4b149c9818a028a9f1524392442f8e964dba1dfc42f0232127413d854f12360efcc8a88fd14390efe21783bf04f5153e2709451319e287444091f915b60ff4a3683bf94360efc49e427b921a10bc13d8119093a002c2bd801b0aea153c50d895913e603e43378a1d01e2197c7c1454fa73627ca13dc49d0232153c217857b0aea09ec3378a090e0219549e5901302c2245213dc27b0232153c4ac8a0284f712742a7837b06fe1d7429988a504f61f5c934929b12a2559cae686210106270c4e5427b8232529c85a83412c9e058c13d48a58e922292484c7d10f812296299853f1412526442388e1139614d4491454fa736002c00d80f9085e036424e854f01e25c44bd489bf0b9e114c0818f7508f6274a2a7c00b003603e4217811901b212742bd857512b219bc452896b09d64724cd5854f121125aebd480f11efa3e0c2e78655138122964ac852d07a6113c4529711211d) (q (ReplayFast.packedGroup 6 0xbfc18a83650482648c0a5411789da152438987690b3a045a17fcf611dae0a4c0a583530eae1d643a885170a1207e417f80cb02c602fc8a2842312e22cf415d83b311ba061439c800704f2354c897972314a92cf659e935d168525c63ac81f90ea225c43e282f3228d25c615d83b311ba061439c803f21de25c217fced706a60bfc81d8fdaa1df07c419890bea0771d640fc999c9fb714248778a392ab2291c8f491a085ff3b5c1a985330d963f6c17f92e111b24c8481d50ef86623fa281dd367148e4f345a042ff9ec20ecc3a882930eb20bfc0fc89dc9fb71d4428491e90ded3d8612c814a9daf052c28d8f611f6e052c0ae875704ea052c1a187590a36055c9178ed69e97451c7b5811d1c593ba63ab875925ba585a1b7c2eb28a90a4e0a5836f05251b7646f8ae685273d843ab829304ea0d4c07d86dd01de3d2c13293cd1ea11b7636e83530a663ba41988ad511121f5c9c699531f591b76149814b06a603ec36e4f618ea20c4a7a8d5bb14d93ba669a875711ee2964939927b0e711b763a885090dee1b747748a5114b2297c17586d501e23d82774cee9178a55545fd4ee9a7362efc96d946f17ed1b763ab82750ea21b5c0778f870f4a311c36e88de8daf1bdcc4d80ef1ea23d8417a965e8527052c1a090d90296593c33283410e3e1d5c14981150dae0684bbf4e75a21a3bdc6d4c223211920160fc8a3d07191b5e0a583410ea20c4ca9d42939a6a1b5c1498805279a0d4a402c6d706a6142440293791aa7354c9438bfa9aa74e6c198940b17ed201636b814b2c9e19a43328509100a51bc278480586821c7c289854932fa13641d482d7001e4712149c3530526297c9cd8a588daf052cb27875725ba19941a0871f0eb21d44cbb9273238a5dfc39c800f0b4645cc0d0825b315e1a5c06388308527052c1a98d5306821c7c36b80ef05ea22843e6880526c60a4a6a9c14b0a1251bc1a98abb20762aca62dd0590502413242bc45b10ae5732605d89132c6233a5f1d923043e404a4b8d89b1ed203d455995c3155d052e0a58be312e130260cd82d497e755641a94be381de1d441879972978f099407780fb1e9525c64b88a6197a64c245e84971829625c438984ed17a2524c46f4a1191421f349a6886f2bd525c63a88353029625c407d80ef14c125c65eb939b17a116763ab87512af6167437d479188a239d21b7c3430ea2057412f831306dd1876a88885a872b4b9444443538c3a0e541a980ef0f221d445088bc7157a1e9462883411f9a25c46934bc782c61e44b27839506a61d4428491e90aba03ec37b84bd09aa1e7418a8bc705ea0b7462d4bc781de0ec4c4d8f6094230e541a9879102961d4464c8751150e04142848a1119463f342769917062a1564a198c6d31d611ec2378c9f0a6253ec66b4a1181de25c627482f5307d0e563c8835302961d444b8830f2a7e1d443ab8275183a62d41ca4971a94e0d4c3c8955706861d447e68bc692d333ec3348d168f2318743a8896906a62f8c6888751142228543c887930eae146c26e940f12e2237c3e691f90d964d349299325157a3144089815b0e725dfca9285f12d412f8e3a8861d12d20d4c5e3cd2709d20b3c688496986a603bc3c9814b0ea203ec4b48163178d25a628480fb06a603bc3c9814b0ea247a44b48a60978f26a44d5876914c31bdc18797411ed11876aab83538ea218740a58bd90a360d4c530815d1f6e2f1c19583131fd12bd6266879c92d3058c41849678a4e22f2418c31306d90d4e19883528c3b1d440a58bd9062a0d0c53083538ea20d4a0a5c75106a20c3c877814b0c3a301441896af14c120c63a8883118aa3022418c7511062302c4b38345178e0b8c084955b17f9259e3a8831912d21d5c4b392730eb2146c7f48fcd25ba2f8c0ad91b3097e044c1398af50d96237c5fe4be3816a02cc053922f0d72169c8a748318ea21d0c447888d1ade652cca68bc68c3b43bc0a587510a1220c40af99090c3a47a45f18bf326fe1d4428d8895178e302c1728c091733114c5cc4831a1de052c3a88a6106360d4e7d78bfc829743bc0a5835329da0b8c084955b17ed0d4e8778d530632052c3a88351061e2f041a9936682971d441a8830f02960bec8a3414b9aa643bc3a88351061e1d643a1814b178a46a418f913d0f26450c8cc8ee88297354c877875106a20c3c3a1850923d213b40a590f71b51052e28491e909da1c4c18c85130a92456c7ed814b029a20c287bc50909da15648f48d5321de1d441a8830f0eb211ec065910d21ee45e49138fdaa1ef19ec340868522ee66448b84da98ab214cca19847b090211bc06591bb14ba0ff45f88beb17c2150c56d83d30fae1f6c9c6886d10aa0c146d4821f29bd200e40193669aa743dc6a94353a59a0d4a6a9c3191aa643bc8de8a5f31ee2fea8ded0ef237a14cc94d9399278a29628dec3190ea20d44187882506a70d641a9835aa3770c6c52e512582ca3fca6a9c3190ea20d44187915b224a43bc3a88351061e1d0c284834502ca13b42ac9433019611bc23d80b525ea29745f88beb0a862224299809707a61f5c6a9886c906320c48bc8ef7046e4232418c5c11061167638984ed2942167439f51b18f820eb4ca851a1a10e45ea36ec6d70dba311a8cbd4d9211943be3a88351061e0bbc8a343538eb20d4c7ed9179043e08a487790cc9fb7) (ReplayFast.packedGroup 6 0x12e4571938d24da2384bb08aea9c67447c70cc2131d391b7636e833306ce0d8c18590511d864e947898e9701724ce470c820f1c6604747b64e199c3204747a04f13a0ce084c8884ec386ce0d8c3aa8f13041a4224761807523c13c4e888821304123a5c0fe909e8dbb07041b3836306163c4c19986dd037a070c8888e19042602e474b46dd8d961b72867d52d0f913a5e7618e96a113083c8674f1386ce3c4a0e0c1c1206f0c2c07d4e2380ea492a52ece7b2082080c81740e18ede486452e80e12455371e1b38dc520b243f46e38201266242f4700c7770ede598238cd14b26be46220e0c3670e3238043e2939920b243f40e081a9037e4224b5e8e229c031c647c2877306ce380407795fb1e4536961088da49e3b438c9474e01ae7659d414593311d251c667c287730e960d9c1b1937327263c740ae80b92732380438c93869c0305e481b81c91c014e6617987c4a57f07bc10092bea7270cd47c2877326e6057417993878d96237c517537386ce416478987c521fa06fc05c8e229e274cc487e4e45842241526acc28d051e3c546ac8e452cc2080c789537185223cf41008f2ea6c70a2c7a2820d041e080472a8f7f24863cda7c2cf8526c64dbe146828f1e454d8e7b1829120b14d7e1469068a6bb15a42b5947103f5419e106821120cd4d3eb088adaa1d343a4879534186ce4102070c15d01c13c661798f18a663454c1079058a19f080486752fb8b56548297ac0051c06552473b52e5ac0e07e291fd23f03ed41468799149041e414278ec27f05023c7296fd5a91e6543a6889828321d14b6e61f90bd04020814101905922a6584c75852cd83aa237285cc27504e615e4aff450d8a0614343bc417782ee42e4145827f244e48d482552bfa5720a2c79582091e854ae6b7e909aa52f40cc6be8f151afe5a3c947ca1b0a39489e79a8f2b041e3c4a8e8cf47187e0a2c147904123f6448a8e2c2f501de13a495f4bf197d62fc45f08bf9211e47061e98b169d873b0c1078e72a37b0904b3a820f041a3b328d0d1a11f2a08041068fbb03fa39928ddcb9d17620ff419788aaa34300a40fe8a18a33340441b3911ea29f1c4cccc495992b2469a8a2c2fd256d450e08284e3143944be16685bf225d44f638f811305aa309cb5081588b2f0ccc455402b8b2e00ac71c512f833e068438f98cc963b2cc432f8b1ca1ef58040898159135e635c90a50ef822e2ce24e8c713022e1e62451c58f1145181e19494130e0a1c2425587450a8214cc94193d913a2669c3eb929b10da1ef4303858f04220fc44515071b2de4d52477d07111de28c2876c32b32a523be4778a28945b1494ae6845b29cd23c618b9371222e0b62477c52509c604244778a3311e24eb451b48f189c61c4c51780f1305e237c3e692690d964d3494888830e760484a1c855109de0edc51648ef821214943a488ef11e21c0cc00893d05d6220444188850d9a1b4c8e8938b102a49a494d886f269a03ac07695670eca204c246832b060a0b040378609009242862d88e38a0e341c4579930915e141c619698291f5e2c8a81dc67f23f2208c3fa5029849a0ff27edc25f30410be61ed82f89ec301a497d4f53a5be254a7a8c74729a61d9276bc533262258c274cce77207a42841038e98975f4d345d780e91cb13a26c0e83549bef3a94826820721612326627955f188d1cce62791ab188d0b9617288c90e6537be13f828320e12fce1b0817c97d303ec7a982aa978f0d8c0be4b4baffa5eea5a1c6030b3a1f148228df695ef0c64195833114c92bbe5778af72052082c7394af7842608247444aef9d86419c10390ce94bb380c925495f92be2974876827f207d297614682832061257e87d9033050e439a4a9c4ef0e26512a47bc0f5281e474cacd483190622bbc1758b0690630b8c17d8af68b1b16340e38dee8daf159cb6445ff8a72108a2cec0291cca3eec1038f94871716840ef85fe86a713bc1e342ff83aa5a8215cc5a70f8d0a4e1a1815d2eb5045e0a5811705260d0486c4293822e052c149895306560ae44af9367110649a4c17895a8573529c47b8faf12b50a4e08b938302de15bc0ba87570ea21bec47a4117822e2fcc149411785260d4c9e6814b022e03ec149875101de0ae4a53859d3136578a15cc2930296045c1a9851b2b763edc557411781f60a4c17f814b06a60ae43ab827501f6052c1a98751294e1b5c7a88117178d0ae615c8aaf169629ba15cc0ef0eae09d43a1834305720994add8c4285733d3479d832b18860e2c10d885b102a0c1a08bc50923d20d8c08b429382960ae4a5383430a3603ec1498bf701e23dbc1958fb717810a4e15c829306a614cc9b3888324d24a6cc179891167d1a1e601939b17ed0a4e0a594a705260d4c2998c0126ce220c934908f02690ae6343829302960d4c41881630572296c9b3888324d260bc52c42b982c62974a8982b88f7302243dc99248573058c29985170e861424198925322962b543eb811d253638d4ae687650172031c15c8be894bb544c60048318d0e052c3a888308d0f0bfc149814b06a61d443a183150f2629746a9868706263fca343c53306c6451c8bc86870d0245ac3b280c711b238b43e8951894bb2d0c52e4d539f9e0d8c8864b438a66423c56a4b3d86560cc452842ff8ea20c4c17f4971860259aa1d9d94f20d209fc89a42ff8296))) (q (ReplayFast.packedGroup 6 0x3bac2be91a098bb03840f88fab01c20c2c5e381f1322a34ec014803110ba317269dc0e11e2d3176052808f1daa3eec111961d0c7a18dc9208f9a977b39dc6d64b5f83ee52cc511c07d02a5261638099a28f8f03841b8464b81f65752070c1c90f8e0cbc4c287c7061603ec1a8838d039203841b383630c963d5c5de80f10e964d3c0ae8a588c97261418580fb03920acc070864b06c60bac5118b5f023a03c45fd8bc71c1a0adc70f4bc7806a5b34aa4873896bf3d3415b8f2694470c2c1b180fb144604747b74a238616038472383631c6926163e393bf03911f1e5e381c905660c2c3e380ef01f6038432583632bf91f1e5ff8d3b02ba3ebc53141c994e62d7c18580e1178e35240e4864b01de312caf6940f18ba1f34948927b130a05bc39c88dd0b4217e42f3893b1856566c61b8a23274907265e3830b01c236843e380ef1b5e351c1b181c903e23cbc17a815d06622b226d0c0e106ce0c2c6d190371b421dcc97d80ef1c9136861b380ef1b42080c79d8f4505063cf2723c03503a606126d1c30b01c239446d192fb01f639526d1c30b01c239441b38e472b520ae47298da71b460a0c8568e6b84224262723c3671caa1dcc0778e469cab395479790bb0512429a72ace551e6e0a048574e55851e0a0c7964d499a922d7a729ce511d06369c1418da29c8f3cd479582111c8d368e8518e8d0422437a6d0c0e106ce0c2c6d182051caa3d7c7a78e5305064bec6d04e558ee6584c4e74e499c92080c1058f429c9339241028e529b433d1472a82052c263dfa5ded0f3040a080c5de4d498666351e070836706c60c2c7288e731cd6351c6a48da122963a0414092fb1d4139ce728836706c647ec3e38e811d1639cc73c4e8b9d16452a740ce5122963a04745d0d1051e3cca740ce731b411f1e3e3856b2f2939e6101820b1e820ae48884e739ce6080c879828f222539ce8a5828f22263b141029613230539ae8a590ab05060a0496f90d09ca307e40fb8b7d8ad22df2700d757103a1f44937936d1112149c55d4dc7955211445494dafa6ba382c0c64da7a0023a2a6d1cf3d1e76392414192fb1e893526ad482b921d208146a44da19e82394410296131ed9352689991490506460a6a3c203041643a43b9911096bf0c2c5e38a7316be2f245df833302ba3ebc5284b5f86162f1c07083630392351c6a4816302ba2d7c603940b14c52d7e3a59757271a23845af4d49978e0c2c1998da69a8f303419981f10e960c1440e926f02ba494c52f41c983924b3416691fb037d072638b87390e7e47ec25f997683830cd47d741bf8e2e499416a40e186a20e340df80e11a8e070410681c89a8f0d9c1b1830b1ada4612511c637235e4d2c36441c981c20d9c1b18a231a8e3a5c6a48e0081c306fc0e480e10e3235b4870820f205d1c66100820520dd03860e481bf0e32086c43f87730eee2f1c1858d9f1b4243940708f390736435424a833317fd07260df91bd039221fc119c201041a3a3a0dfc1bf06160d8c1b38daf230906fe0df8367046607b41b38daf017236ea119c3671b4636bc5e38db5214a08cc8904dc3866630326ddcec3208136d6307869b246d36be6d1876f0eee0d9c6da4da386ce447c1b38da31c324d026d6ce991b5a084c8104dad9cd608247404da39ada368a6d3c33102ba298a6d1c3672082429410491989a835bfc6d14d3b97920574ad9471986ce0d8c69d8719217a369c8a547199b5a35041b38719224648d48e847199b5a350469d83631b5e0a2c38c821b1e7248d487247199ede48d438c4daf9a760d8c817821b20d136b669d836706c61b2c38c8dad051a59ca6d6c36706c61b2c38c8d3b217a369e10d90fc9b1f39e4101902c81cb001c072922c9af7363c1028d7a9b47409410290549b23489c1028f1e82ef0804b7f820f051a05dc86f4d419a760d9c1b18c3f1a8244d410d90b09a8325c4834897104fe452a69dc30b03ee07e4009857904f22da462d4aed95da350469d4a4d841e5a34bbe8a4c98b7643c62d8f229b17083c751827f1d5535066a0820f1b7609fc6e14d419b4e09fc6d14aedada62bb46c782111afd2bb613f82131b75289e07d88f483930d9c52e91bd1b22364c70041bf978e0c2c0df8a271a822bb40ae8a6302c6301c5ff84e3020a03c4c1787cd269a04840e494089a8306fc5e38d4101de058c9cb8b309b131b2c9364d41a06e0d441c6817901de3c62513c1bf06ce2f1c1858d41144d0a166c48d8b1e7a0a148734d8b851609fc79d4d89a0665a3c78a4d4182c605746c48d41149d36266c480fb01de3cf478a828d11be2ca26c4c17905e640ca6a0cbab0f8a0414b4d4aeb9cd63a4c13f828d05163a4474d92351c91289e0b1830b037e2f1c6039367110649a4c178bfe8dbb604c8e7977483830d8c6c58d8906ce39cc5118e0120cd06fe1b181bf066641a20dfc351071a07043a5836706c60c2c36e87770ee62bac0df815d144e0cd46a082011b5a444c6d780e11e822b9c1cd910e9a830c2c0418305103a1f4409b852d15cd06fe36e8aeb248635040de8201037e02e47094d4195d6371c0e1836701723872575c6dd0ede1ddc1b38aeb1a823a140de8ec3a14a081c74e4d419a8236d66da8db72cc135060de820d1a8234fcb304aeb8ede1dcc3bb81c10e960d9c1b1830b02ba289c19a8a2303de47fc8da934f060a) (q (ReplayFast.packedGroup 6 0x724a9d825f06a211c435383e503d60b2c161819b27c624ec24886c90ee214741c68dab1b36080c6a2409f8ef64bec03bc38d00e33a54038807704063ae203bd0c700e308441028e86805f51b412f8b4d00e200bc69d8077013e0194b66818d0d721ac42b3856908e219e204fc07701aa033423895210ace15a42d096ac80ef584c62e95a0805f097c5a680712ee601dc0178fcf1db65974114901280ef01dcbb9939104be2d340a7809f0eee1dcc3b7863d10fe09c499c88f521c60b0c0f28d69015509c607d87e2813f4e440a7807704be2d3404f94732cba289c35885f525c9027e03b97732722097c5a680fb04be2ef4b8189d5029e039443e828b05021dd43b6904b02ea418c1618a1b0d8207940f380bd0bda178c35a85830c2e47646bd929680ef4e4412f8b4d00e22fc441b814f013e0354066847d267201dc4ea887d01ca0a0482591fd02ef004c08ac007011d039691392bf1b223c5203bc25f169a01c404f80d508fa4e44066933908e25dcc19f8837029e2fc43bb87730ede01dc47a90e31a9e4864072812f27a1027e9c8825f106e053c5f88b4d013e128431e8d691e2e4ce447a90e301571ddc3b7863d0fc6380c018808e813f4e4412f883717e21dcc250409b813e07c483e822320ed01c612f83732ee60cfc04d96e305fe18bca59946d04be053c03880a3001e014c08a80f704e22ef405586b90d6a16cc0bb86790e2e15e4b9a42718eee1dcc3b7863d0d9e1f8a038c07116d228fa100c76f0fc505de17f9773067e026cb71862f296651b412f8201177a02ac0bb42018c7a131a0bbc6b9177a16cc367867913b212e204dd77305fe18bca59825f013618e4250409f966228c43a5810503e20c1493c8144813711c42a3977305fe18bca59825f06e6053c100809b2e061b3c4ec863d07b62754b4380fb013e4f5478e81770509027e3b6893b02ea23d204dc20105fe097c1b9814f0136027c23885472ee618bca59833f177a035c3bb87730ede18f47f882710fc64e0cbca8b6727c647cc39090530d6d1f8e5de87e31d09080617f825f06e6053cbb9862f296608040528033147f3a145de87770ee61dbc3f1c8f515ce438c6ac8bc48403097cbb982ff296618bc2388373029e1f8c04d833f000e04bc005800901ae023401c8a3f0ee62ddc7c693712176080487d4b7795ce3bfc5abc28f1f2d2b9e1469362947f151c4ea963f0d6a16ccb50893b16ae01ec3ba887da6de41b23f1c00b001201940f280d705960b0c0cd803915ce0a144ea8177a09605dc1408d908c5f0cfca36825f06e60c2c317819908e21f8ca90964b03191f8e2d085a72c7d0666b71818d2b42168431786b10d7202c40f581990336028c5be86788c5f596446e81870d6258fc2b385690cf10bfe3179773067e0c549ca946d04be52cc1b9830b261a3f047e78be3200608647d496a105fe391cadb900d1bf60ee451f8b7f28a22dda317d77304be52cc017c31506a219ec3ae88371f323f047e781a704ae0dcc3fc87f70fc621f4017821917c6400c7d485bf06f605c416582c315ce18bc80848378f8a3e647e781bd1fcd131e3678f1684e3160438d801d04e21b2225cd60726d501de3bb876f0c7a18e434e869b01a603540188837011e0034039807700d641cc25c851d098e0f1269dd217030a317601a80cc9833429410790e0981b40bc38c904095cf1dcc3b78ae697e335b40fb94b301a603340068005090601aa5e4c47108811e9607787a4978f474cb2a4bc59b1e40fa573c6c927c527566a089d494431f2440a9756859b07dc0fc800d002615c42bc81a104f20b32180cbf30601287e8739043041e44a250cc0291fc1275695c903287ff11641c183fe894300a44d784a11f9526be0148fba894308047ca415794b22ffca248bf6829f038418581f1029e2fcc4d781571f821ddc25049af861603840a78bf303e2533cb2e80fb1f5600a4780824704863eec078908f0ee6528c573415783e2053c18580e10ea23f0443f92e50ef1053e0f8814f01c20c2c0ab830106c23ecc43f8e511ada3fdc7c882131cc50c06070830b060221fc250ce511ada128450c8f95041a3992250cf8930b23972180c1f101c23f020abc3310666298a0a7c0e10616055c1b081f1029e14dccd586050abe12fc2248b5f272a5d34ae780291f56091c5f8414f861664540a78157067e0c046068c0328ba2f12180c30b322a055c19f990733466454070830b1f422f220ebd45d177d055e0708371061603840a79601322a075c0ab8159025a044c0fb83011ff5075e0a794b306160384b00991500523fec18081d725b2044cbd198e7144200e491c84a10b39075ea5980e12c0264541858301022643dcbd1923903ae5e24250c7733352370a180c2731fba0cccbc88c0c829f0384185814f13aa0d84b009915143e26bc13984a10601287e0a783610a9603841858a1f25b24b5c08990f70a32146ccbb81d91e3a1ce250fc17101c20c2c0a789d506c25804c8a8273079e0c040ec83330e7200a43b98ff6829f0c2c070814f143e26dc1b8833f16be394444581111831287e0a7830b005b03ec0f880e1005915f6050976e860303ec5ff80f11e0a3c041808f08829f03840a789b700a20dc419f8a1f03f1053e070854b06160dc45e381f11b3e3174932814f0eea1db43b9953d1f56152c97a8e770062) (ReplayFast.packedGroup 6 0x4f8a01cc09b013e00bc0ae816305660724a36825f2b4e0454ab58a7106d60aa418a807701b204bc0a286cb0ef60ac443f8be9007256b2097c25f257611f4a70863d0595045601781632b4e026c04f815d05660724a36825f01f604540978157035e05740f48527056607241b583151f5e396c52f41e994b236c45fd41af8d963e0a0abc6cb01f63e0c5ff8bed01e2021ca77412f8a4e569ca36812f06d60c540ab81af11be2ffa0d7c2f5240a34720abc1570e96396c7008a5e82af63ac46f815717f504be29381af03d2632c09741e981f607a44578a5883d307a44a18ab283d303d47aa41af835e298c5648aa3156e021c75641af825e481468e82c519c504be09793b517fd04bec67888510de547c4578bfa822b097c95d94e10c7a1d4cabb86f880e7142c28a850f0a364074b3095ad00e60454097410f89e2136204dc02f021e11c404f82b30392097c1a8809b0d6a198c402409b84be0acc01781c906d60c54087807701f60bfc238809f02ba058ca3683510c7a18e443f838d2b5a0f9405c80a70ae612443a984970006026c34d84430a0e1df436586e504e207a417a9579180d026e0f681a1035e026a24bc63d2b5a123cb8184710a8e023c0098e0307c61a643b88db51f0624bc7d181ed15d22f7c6014077813e0acc01781c904be0d44ab58a71055201dc1f2838c8553002400c80f905510f9631e863310fe56b40539703091e47ccc32858285ff043c238809f005e05740b182b30392097c1a88919122e0bfcab58a7107ca01dc43f93e3071a56b41d280a7257647cc44942ff955e137415981c901f6296c7c186cb240907a60f48cdb17ee343c162c087238907a695b8133010e0cf46744133820a5f5ccd8410f813e00bc0ae816305660724a36825f06a2066417f863d10fe0e3408795ad0d9602e4060848f02661adc8f781e9035e2c8c7d78a30826721fcad680830c6618e431e819901b21a6c162893b0b061df494a851f02662a9c55f865f03e24322099c8890fae49a4cd8813301de2fda247c0152da90b160cc85e10bbe0b14078848f11121f5c93499b0891f2a9c54d8abf1bd62a3a17fc02f02c651b40ae81990566072412f877b0d96043c95d847d29c21d54b5286b483330cc41998abe821f043c6898cdb155e33d432f86db0a821d2c298809707a61d02087c4891c2a14b442d91f911122a9c54d8abf0a7e0f4c3ea409f805e05740b182b3039251b412f835102de027cab58a7106d60c54087877b2e3e1b2c03b82ff03325384bfa86b10c9a0b1470a885b23f2222455d8aa71536125c54742c5891e343a0ccc35104be00bc15981c902de027cab58a71021e01dc17f877b0d965c7c1b5831502ba058ca3685c7058a1ad423e848303320f04247cd1319b633d4c968cba8783385442d91f911122a9c54d83bd151d066668081991a1e0ef466242c586a2097c01782b3039205bc04f956b14e2043c03b82ff01b21dec365815d02c651b42d995250cf24aec30c82c5071901de23886b90d6a16cc3318583002e0df41bf81fb1792029c03b42ff805e058c04f810f2e3e569c15981c90ef61b2c12f836b062a29c4ab5816f02ba51b406c8145257611f4a7082cbaa4a1ad20a2c527028a396c1658ce319fa542c55b42cb9c2a216c2ed91f9110622245569775154505162938199028a33e46848aa9295a03c43e5419999be0b1c54f4145aeea11344418145117a2aca0a2c5db1c29043e12f82b3005e072404f836b062a29c4ab5816f02ba058ca3683510c7a18cc43f838d0332160c16495a7021e1b2c14e814505960b1417f83c10dba237c67c43c191be337a17fc5271cb6237c67186dd19f90b1e70a927f11110b1646f8aaf19ea07c404b82c5014e3b8a0a2c7210b8e5b3435385e30b72374c16980d1020202440a242c591be336c0f880871d0d072e22b8a1c828b569c0e5814504e3237c68741458a4e49d444091f9028a22bc55941cb839609c42939275110222148fc886f028a1cb417e8a3684e32cc468982fd2861072e380872b2ac622fa087c09f02de29c4159802f039255ac319825f02c605741b581990b060b24390810f0396627c2db84f104e1043e39087a7055a06040cd80f9021e0b4a0e5c25f02de0acc01781c9013e55ac538863d02c605741b58199059618cc2c182c90e4253141a8838d062a51b416181cb0d6e16f413884f10aca38f41e441cb8182031c0f581ca84e30b14269877d0a06141416341cb90fe09c4ad38189006a072cb7180d108921a7417f9155163a149c2a88881257a2d84b5c42ff96422cb4519848f16690b2e23892c685931bb41e041998c7a29c41be801b06fe002c06c970301f206242a38bc90332159405681eb05960b24161911d055a1bb42784271a2163af410190ca833305bcb6686a70d36178c9f18011002e0df475440ab81a22d8c35a409f82de00bc0ae816305660724a36825f06a24c347df95b71ca2027cb0995a1000a001c0058035025e02ac0688199071a05bc1a882b303923efc728809f0c72568400583e52dca00d4bcc96130c7a54ec13885050a0e1dc4b4394a327c613c438d86c9058e0b0c21e8d5305fe12e61018ebe87cb145cb43893a84e3394413883e504063a9c727811d1bd90f966cf807b0d6e4b3417fd0c9044a41da138d0f11c2e047479f40ab8c6618e431e82b3005e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3372457c2fb05d60bd46398c2d17ce05845d448a99126338c38085372e9a64246698ca92c5a2532449c9cb138e224ca53894128da2a6466f8c2d258225943658be7061663b2449c75118e6224c54c924d185a219e4338ce31152234c67048a98e160c8c4498a992e9a334c6f8945f19be3374454925d28f1219e4498a9902be22bc67092671be213542758cdf10ce32a2457c8af11262a64c8c84e719511dbe4498a9902be1dbc671834512770c647fd48d391261e9c54c48af91262a640af95d711262a640af876f19c60c7c299974d19a632a44338cdf31a64d4466e8449049a0b8cba797530d96171c70d486791262a64ba68cd3073e14fc0af994b104635e4433489386ae336c3ea887da8a2338a3eac35719b61f5466e8325049a234a41bc9cb138e533cc798f530c9a334c654809708a254c23eac35719b6272c4e3883709c6337c98291f911025fec6708f5319520d5c66d883719be0414a6798f30c9a334c04b84512a6262821abc9cb06ae33749e28cdf138e1f54671994119c213b4299831931d64fbc5f347d586ae27144e483290faa3384402c889236e181a3eac35719ba4f1498b8cde86af1f541ab8ce28fab21f43ea87cb19c10d5e81d8c2d06ae2014670487da5e630b241bc3510a521c9a1abc75d27621d4418a97cb0c9a4c143eb87db271a21541ab8cdd23d64ca46698ca9012e0e7c21b84ff2eae0a921abd30523f2208c126974b19be2edc5f382ef06ad2016192810532b62f9c402980319b920164e589c7278a337c3f1c4ed27dd1f569e18cdf176e2f9c07d80ef05de3d8a3e5c24d27b11dbe3b7864d0cae197c66e84c719a51e9e3b7974d0cbe334a3b7c7450ede336c0af83272786468c66f824d31a633723b7c74526ce220495e83270f151cc62378d192746338c2b084eb19861164804455b9a3e1d24299873119c614d41ed84610ab612ec8f380912e9a2adca4887d724d24a6cc4147319a3e1e9cac78d192b9a1cc43b747a78a6a338c68f996717451dde0b18ff28edf5d3455b476b889633f2398d511119d1cb63168629161a33aa395c4fb29511c96a2988ce8df352a427d94aa8247139c02f81228d63195c32c8d0a885f10bc1e994628d33091cca746678cb25c92331c66730c918ce0b8816f03c918be84390848bc3088c76841c79c5a41940e391708bb33afc8bb820b219916f6938877a8b6f0bbc25c454780720974b0a80d48a070b8c98d44c7814211c422188930a32637225ccacd1fae2f5a24bd87331490806100812f041e3fe2100c27f050659da072c0e5225a4134146913a825f39b48188211209102c62b58fd2813f0bac5df402f805e04bc18580e1272a02c404f849704023e647ec9903263a40541488f10892f0c2c1388b3728ba4d9c5a48881322a47e49298a3884030384b3740e59bde41641439156813f04bc0a780b10616027c017825f04021dccc81904b092e275414080e4840304bc18580fb040109d6b608d5501990806097814f01620c2c04f802f04be080447a84b904e908065de8777040112e613987530026001c9ea808e892f40dc09740b1825e0c2c0588185253200d424b40b1825e02c401a803f092f0384247cf11289a37ea058c12f06164c34adb848f005e038412f818d2b42168435886b9092e383c05880e1302e0384c908370892f0334a6c9856891f04bc185802f04be00ec90b95212c26168435886b929c202f4047800d00da615a1f2c003001a023a1e0c0490b6257e21c4cef7043a43241148ee285ff00942ec403986fe00e2165d10d058b12e4866421b858a424410d9078858b086411090d283d308b480f41c983924294773822d2105072677b81af843a4332097c09f04be0d441b99651071904561be837f087e036204fc1af04be04bc04f81af03d2097c06085c30d69027e0f480e10b8e0d441c681af0ef61b2c0ae8163022a0724017825f1ce25b34055848308e20dac18a82cb0782027c16e82c52e3e2fda165d0f11d4e08448a041e9a72a06bc08a81c9005e097c1b9830b217252ccb2e80fb0d6209c40f485f51a760dcc62d8271861609c204fcc43013e29ba162c2eb1a1e027c55d4271829e2d020f4d0b903d252cc5aa8c2f189e021c17a965d1ca235b471f8aea83d309947e841c984be11f431e91ff0d6a170c56941af8c6607e20abd5910311045643f852709c6097c08a830b01c2055c2248551110649a409a8725029e3eb20abc6b516c6170c0694115822a097cb2e86b50892252c8a1411584be0454097d65d0d61045608a877b061603ec070802f025e57540a2ca6d2be62962097c0e1005e097ca5989b72d8a35b406641158a4e138c017825f0d9607e430c86b50d6211242e38551110622142ed886f269a385408a815d1305045653693250e622964b8f8ab2813f041470a885b06d647e41c4409b90fe01de30d877e80730df45e480d8805f00bc1a8838d013e00bc15981c904be00e4039ce711ada28f201cc02f007201dc07d825f0566072438b809b013e0574a3686210c7a21fcad68083014e030403987530dca1b243be892f1f06098c2838443022a04bccaf8bfe825f657c5f695a517e9045652c8a552b4a295a039c63d04be21fcad6848f2e065b5c0ae80730c6618e41f293e30bbe406c39c84b70ed61dc4c044077856600bc0e48a712e3e0b24154807701b2) (q (ReplayFast.packedGroup 6 0x2204441888723f24a6c456809f188e0ff411c845d14d9027e0ff81d726ce22048fc8adb110a2054aab83510a4e0cac3b389cb0686027c4de869918162e5a34ccd1b12ea1a541758698937b345cca98b9c92eb2ebc68d409f813e2fea3b3c539322a1d9c52241d783ae4d9c44092bd12ea0ff44c1c85f189525d69b38885269a21bc440938b0a4e0424a2e8d191a3a2b7c19582eb0e06204c2468b290582171c02e818f175e07ac120994e8ecf05f4180809b03e23ec41b290b3213a0bac1238d1483ff07fc1fe93671102220c8fc92bd2536494c42f8a6d18961176c8a8c4931822d4a0ffc45d0e26555c9b3888123f22b6c3b381ff26ce220440a91f90e260d4419589cb0686576c7fd87432eae0e323b3c11712e91ba6a7a897688bb075c271936728ba22f44408815065637e4228c9831a3d07fe29c8751061607fa1a7c36f069e1394228845d2b264d9c441929b110220549c581090cf6149c1b78991132a323c195926305d61c0c36582c1057a61240ca826919221d24ca98765060a07d4451461fb0921ba437887510a925c0431e85391d9210ec96e84c3270a3dd41ee861f137a1472228c4e50ece25a44ec8d3506223fcc22895930719286eca99117048925a6aab959317a11d9e272845da8ba564c64941d783ae2752228c47d13b2138c293832b08ba20749c68815264249bc41288cf0aa22b6c4b4899314fe32443a4876712a631942288c7f0142550a3b3c6cb0dde1b9c3b3927325ba519a4b4c2e32fb111760f8832b0cf625dcca9874313fe533433286612cba25a4977845d21852766376984892ef0cacbab44e592ee30521a7c34f06dd0516272854d2b4e149c93a888123f2075c4ea8adb2aae05145fd83430656027e04f914a93ab555c5ff48098c7a5c7a1a7c54d069e569c40489d526ce3b64440951114d92756017852724ea22048fc88151db2272e56d87d521da2912404c02f139631246258809188d272e017936728ba220468f88150656260e3a49757174522f62939275110247e495e8adb2c091396aab8bbe869f097c23e802f0a4e272c4c1834f1a6a3b6445e8b5309ca2914c14869493075144a2e8a6d16a605740f889831f81272e0eb89cb177e2ffc5fe8713022e60a44bad5db14b1075eaab81d6917b1c4c962852709ca25d46118a6d27de22f425d84513119139638992c509ca2ad4546891127de0cacca984bb103a118c99096371549139656d832d0fae65944ff84e532761ada1a7c25f005e312c68f832b0e920d3c0ae8ba3130607c4bab80291f56205412188cf165210cc3b3434f805e347c3a48c4b06560d441a78ab72ee64d3c0f8838c939757cc6248c4b279a1c4c08b95db0289272608b94cc938f17b4ba192dd2525271631a9928936f082488f494ba9ca20aa4a1c5a10b561cf24a0cc4b25aa3122469d3611a3d22be814835a9153405c9219650912711d4be3487d8e221ce2434d23b0e71219e28d924c906f11d4af2410f8e3e044c2a58ed3330a3edcbcd8515021d1af618586ed24ca1af234bc47d0d2d200e045943a8473138c082940b2912200c1138239233a308a401c4e3020a522436d809108be30e23eacadb15691e9e0ae8b868a070c8c281476f94da4c9452c44e58cc2199433d8ab513fe25a48a192ef08bb11444a98cc086df1174639836f19c60d5ca308cda88bb117454c815d09c91af638b94592a821bb4b8f873906d60b5427799271c8513961b78ce306ae336c29384e50aa6337a272c45d15321394616833f02260d5c66d84e306de338c3a5997704c613f467097fb11022054aa244fd82260cfc38b82d532ee4b64095815917520dc48fe8c3c89cb0d5c66d836f28ba338a22ec35719b60dbc43e4395867a64d21c3c33107290dbe1b78a9906ae336c1c3951319c10e1e1b78a990faa31cca368c2d02fa0c54a3b91f91102042c1ab8cdb1396271c271838719be20dc66e987d19a657cc35e8be708ba5f44654438786de2a643ea8c7328da30b40be831528ee47e44408357111e336a1b7c38719be0dbc63982fb06ae336c27098e286df1394616838719be0d0c1b744e582261c7c0ae933c870f0d5c66d84e518e6138cc8a8ce10e920d0c38987991396271c4e889492a4e3374654845d070e18a45c144e586ae336c2729593185913ee4a489d089cb0d1492d8ce10e921c4c1ab8cdb0226200a1abc4fb09ca31cc1ab933519bd0d5e27d84fd19c213946398357153213b42ae87a719c650d4616872b85c63f9a27dc35702be2a62272c4e519ba0d5c54c94a719c6195c27d974d0ce913ee1ab8a9902c2404a272c357153213f4670815f2e9a4dfcc8c98d3090a334c2858ca919be15841cf84e5097e05540a98315012213ec63988670ede30b227dc357153213f467094a725b2338cacb8c2d0e8a197ca5584fb15b10d5e3958b1306ae31cc0b195d7195221a466f98d326a23374224846f0ba65a8c66948698e562c4c1ab8c7302c65e12395c35718e609640b18371062a0d5c6398163020a13f46708fe70e56337ccdf98d30a3e33740a087d7253662445c1472b820a0bac61683412792338a27ec8a915320d5c63984fd005e337227ec8a915320d5c63981051126338c2a085371f72058ccdf991719a6469c66f8ca90caa114c1cf84d50e02253443484fd0e5522a64548df119bd22a645788a928be) (ReplayFast.packedGroup 6 0x60cc440888324d24a6cab3876507e220ec1c68d788dd3043c3a4836f30662e6a349c0912ea112ae40a8c568877330c660934918450c0638586f8821f043cae78163021f043c7f9815d07ce00841808d130e962abcc548b9a877f0cfc1b5410f88760f9c01083011a26043c686825f17360dc4cac8aaf077e0cfc3858c42877f668c5cd4301877e0f9c0108b9b07ce00840878d0d060261b4688874913d6279cc548aaf068612ac27d8d0e895754ec2558b2286030f9c010843b17361a4c3a483011a211a4e3498343135d1a4ec548aaf138656fc4a78c4288770f9c01080e11a221d245cd83e7004226f2138cee90875043e1df83e7004226445cd810f18861a4c68988010e964d5413888e11a224a6cc47469397361a4cc8a814f0f4a2aba349c6e91735043e1f3802113222e6c4e5810f0d26344c3a59959155e13f46888725311d1a4e5cd89eb13ce0d04a368fcd1a220c4c1b8864d0e9218a4c4795290482235cbc688ad053251ac349410f87ce00845cd8d0f021e2614689410f87ce00845cd871f28da3444cb4810f155d272e1f3802113222e6c0708d110e9226f60ae89afb1522aba4c8cff302c626424cad10d06ca456a4c8c3e7004222da4bac53318151ba668887490dd2623a4b4c81512ed2596b2e88bd8c36533245bc8b7117a310c7f98d0f02ba2abc1968adb12ca1f645d78bf6917b2e6c45e8d13068251b46888749311e233c8fc881512d22e1c89e975706622aba4b4c15d24a62aba45ec8b71a1e26145cd48b79fe622dc6218b9b02ba2abc196915b06ca091c6a948b7973619ec38b88b71a260d04a368d110f322744314875922ee649c32148b7973621a63a599a110bd210e07d95c517ed2026199915a9003344c9df8c428fff03ecae247d590ce22523b3c94b0fe91d8e38f8b6d2e72187a3aac70b33451bfe0f889ae8cb72acc55b93c314fd11764ea945114b11146985880087b31f54624423d988e2b6c559421587fa2b6c558402b917a29b4a288c4a80430dbc010802b042a0f649b3888d1ade220c94d9269110247e4293925308a21fd453f8113068a08f464881370e921d940418621249a142428b851b0846225405a815a847b0f649b3888123f2494c4468d6f08a21fd453f83452aae2f4444192690fe61c7c293875124b61e7c647864d14e214e40898997132604dc041804b2cba07c4123845d24220b540c785bf047a46bc04889af02b6233428c81810846032c5de445d9602098417e909a88a34d9c44091f924a61c7c5588c8d02260d1418c92cf31f60bec3a48d1524b6345a1ecd367111a35bc44092bd07b21fd442f8c9287b33464a308c8c842b008401583d90429043e08995c706821c7c0899851330a036408743d9868251b438f85270f32146c9b38881110647e494d92531f6e2ac455a989114890856293955726ce220444191f9257a4a6c929821504720f642288d1908ba347cc488ba289570bf48a3445d867e0c2c5d181f102ba270c7d8445190be4ef43808d1487b34d9c44092bd23f2494c10a833f02262054cbb82630d7a09ac1ec9951060e0ccc0f88ba287b3345c42f8d1e84d71d2c3a48d1e8473275442f8bf8842b2adc42f8ab0805700841b7802b0472555c9b38881111a47e46b7821526ce22048fc84e30e3e494c13583d90632638c17d89f715663b2408983451a361d24c7d43d984d64d9c44091f924a6205438f899314fe3b24089834519221d24168826310860c1a1a7c58f0e92654cca88305324a07d4ab4426baaae138c5fd99b917a10856929826b13b2085418c824506224ecc52242159326265c10a8a7e84d7045c9268a588473153411c95a7013f4d9c293809f04d647d49b282fb1a3909ae6498e5b191d08e611c82b306de07fc9b3888324d2149c09a80eb1102205413e853d013e114495e88150e964ef43c583052d320c0c25587050cb607cc135883b0ffe0f620ffc7170a725c040ff423993aa555c9b3936517a100ae01582390e3e51b41a0964f0f3219a433285090a2e1d5c06c90d9138a4d9c440888323f249a476c9253156a559c0418ace84734d9c441929b24d2220495e881523f208e42939253069e044c19f845d0dfe347c3a495670eca020c5d1862104be05744e18b4a8dff149c19993bd1cb61bfc68d869985a2098cca845538a4e1d2c1998e5b2eae2e7a22ec33f02260d4431e830b257640743aa8ba902b60e349179650869f2adca8e8ab28473149c4ea95570aa62fea015c02b2aae4d9c44091f9102a08e492988090bba2adc55a8a450666654a11cc9d50e960cccbab8b3e842b0d144a441ffa8b229c437684bf2e7221a204fc3190666324a015c3412ef6274486c866901b22522010c52706de0d3c04f84e512d209f49b381091102220c442938b102a4a6c437934d2b2626444ca8c8d065600ac647926305d61c0ccb68813091a396456f82bd0582172c2e4802101d609a40c981d70dc61d243b283050c4607cc71c41d7a01e22da015c72306de0d3c04f84e526ce220c94d87ed24d2220440a87f328ba25a413e8527065655d44c88995191a324c0158c910e921f04ab3876331821d94ca8830501da163c13481f30dc24c2c45b402b865614e43a886ed299e1de4326862110fe012c09b813503e202144bb824701d6439411d874d0e9e08540ca81930055027e0ff81d726ce))) (q (ReplayFast.packedGroup 6 0x573446791f9109e494c53f8113068a057cba681590d2631fa02ac36f005601546488d171a22346c9e282fb0a6a2ad41c3d74d321233ec5cc8cc080ab00ac1b783870846323c68a8d0f1a3a2acc29a834500aa057cba6990919f232fc18c84531fe9108e1c3836f0846344c4b78ab688470e1c21140558faa0d14089871f08e6155c926953f0a36015426944238a661d24015836f0d7a1c6c4f789f31562343417d815f068a225429a847b26861464046939d0846156c412471b80560dbc35e82b30a660c64605824d0e921fd4178981f2e9e208c412881524d2654418287c108a3036cc9281f301da114235ec993132e32346458a7f0a6a11ecba6990902be044c44a8345184e31fc632851902b24d0c326839f0b9e114c048808d2ff2107c1209822870f00ac1c38c8f1a2a1a4618d8605820a600a1c3c02b070e4f147c38bd0870f00ac22b85330e920acc13e833118160e1c9298ad501b61f5c0769269271a4a6c09b8305107e07cc3dc455b8c424d1a22bd3c519190fc638d82d08787116c22b8cbc82ab021c31581f1048e085c3f587f1102a2134a7489768237046c32f865719ed051668f87310d79046eaf08d18805705540158144821f25345ba886f27d60f0c08d9356805700aca2f802b021e0dbc298853702c2181495194a72e9a19d41f88cf7196633f467c85cf0666461c6cc833f18710fc69fb84490a7e0f4c1f8874b0cbe379c436885111c21e1a1f8c3d327ee112429b860525461d746618d1d1a3219641cf85cf116218ac152414582aa00bc0a2430991c2239443688552f590516015810f06de14dc0b199bf2bae3ee40a2830919f255e455243098e96150429883d3061252b46bc97c886132ac45598ffd1519051629b8fb902c6575ccdf814519f233f467b8cb3047b3f24ae9414582c614dc7dc95d7337e08f44ac946d02fa193418a830929be214c42c886f0fbe22240a28ab12fba2aca184ccbd151a0414bd9423d956e34648bf8cc282ab00ac087836f047a529c0b083092976055468f8cc104d6634cba68d1b0ed633ea0aac23d06120fc4015810f06de0584ba6937f090a142c2b084bf02a6055404883150e8a14c4bb18b8f095315041e9865f2d32238425488e487e300ac11e8161061252eca53810f06de14c466187490ab633f429f83d3073e112cc698d1d02c252eca538cc309ce4dfc242850b1bba4b644368c4b2b2e04243dd4309805608f40b094a7021e0dbc18491e90a164b641f88d171892347c9aa88e510aa529c68f81612e9a575c32b8cfb29be33021f8d9ad08920dbc1f8874502c247a428592d9294e5d34aeb869107fa33dcbed8cbc8d2341c4ae6928b13050fc60b094a70a6234643a4855b2b9a33f41ecc3f1119d0c26015823d294e0f643488d171a36312468f8c5f1b3204241759355065e171c2e885cf11c62c9c66093530582063c1844691821e0dbc34894a72e9a043c1b788431a2a0ff49aa88e125365d948dd48438a8214c48388c47108e30e2400c74532e2345467b8cbd0ed71c0447346bd9a3a346467e866719850f66015823d02c20cfc96b94a7021e0dbc1ec8d171a36347cba6990919f63ff4660469182c2529c2988d190c4e1d242ad876519fa233c22783f18cb22daa11ec02b047a246c1f8802b021e0dbc1ec8553956a312456d87d724d21176c0982a488771c4cb41861087e300ac11e891b07e20f6468b8ab50e9625aa1f8c02b047a13b41ec8a0313fe347ca9490ee87b300ac087816308b908f6087836f07b20fc43a29833047a29cc35e423d821e0dbc1ec83f100561a4411e43d980560f642a9810f06de058c24295d7201210ec8f586bd19f6112c660443b956e10ec2ad876a8d7b1d24c198b531f422e7a1ecc5530056043c0b195d708ba345c68d8c4919820f6438194f132d91a460b1825f06e20c54348976314891a463a28105306646e43808b9e8aa708f4087836f005651bc0b184852bae14248048b390ab61dac661423d847a00ac0b183f1021e11761b7864732ea40421f8cab52af2346a11ec02b021e0dbc0bd81632ebe058c087836f02f6593c8778b3906820dc4aeb85090eb2096489786472cba3ee42af8673052a032406185bf168505ee68f8d1902f62ada10acab715b6312a0a2ca6d0db630e2015c23d028a043c1b793672aae220c9349813005608546fc8b3e842b043c1f8855306dd00ae08783f106de4d9c44192693026555c34a802b08ba2964a368b3d281500ae9b3888324d2604c44388ad110247e427186ed2e3e0c2c39c86210b8e1af401594cf0c9a24bc10a845b0d211af635e831528162912392c5070a2e1df211ec145047a043c1b78725155e645442188011bf22fda421caaf028a13f419f80e10d7a210a392c72518862b6c3eb92690dd11c96a368d132a5a1f24374d813173508f63748d108473021cbe94145916e1c9411e894f005e05149b3955711024af411c4145a8da05124a7d55717f9154e9b3888324d2604c34a423d916e1c9411e810f06de4d9c44192693026220440a8552847b043c1b79367110649a4c098885110247e44a78695061664540be823d062a502c5d78a6c929f043c1b79367110649a4c09946d0d2922de3928d11116e00bc68648b79a1e22dc07d995717ed22de18588b68aa7154c5d147258dd2043c1f8c36f0e9214f4297835126ce) (q (ReplayFast.packedGroup 6 0x53fc225876306dd09a60158a7f24a61f5c9c683311922654c025423f805655e453f40558056000411f82691916008464782bd09d2483c63f80552ee90af664887493066012a134c00128be00ac11f8001192214cc0158c910e9247ac63f853f191e13a4242815f26fe6464ac6943518ca0dbc60a839f07a6112c084870305d636fcbce423f8056323c274823f013e322a11fc02b191e0004015945f19261c046489289009503ae075834e847b057cc8492af0a160dbc0a98091095107ceb9791d482d34f0c68f409382d24f0c5028a070126347a0c9c9e513d2024c688418f87a6113c29886570a82217c3a5830882f7116c3b340ed87b25732000c17b0326345400093c31a31000611e817b03263454000823f0ea249341fe870302121d4417d89f113da14dc3ae83172712652c07780ed01d6208c412882727161fb4437934d05820af48d6881324a2063c02482690d96171c2c481bb00ba1de43718b250c4222cc0f582a50f4209040f98085042d08f60bd81931a2a4f145584193847a08fc0bd819305c60b960af8fe68327064c11e817b05c64ea455941d7a9be0dba0c9c23d02f6000438184e905c604243ae994b062e4e24411882705be03b4126938b10de4d34172872f05820af4a23935724a2172c0c9826903ae1b8a11ec17b000208f4623869115665084ca38d1c847b05ec11f800106ba14dcc84815f08a205a411e8c2288a35d3429b990905f65084b6d8cc3173233f21aec17b05f608fc000802b0aae156c1b782fb049a114417d85370ea24ec4c8b97cb062a19341ae8823105247e445688892f6e2a322adc17b047e000401582fb0a6e11ec22e91c9254e3f2425e9375062a09341ae882323f222245688a8c8aaf4f5c536445d85f611469eb865a847f05ecad3823f1a2a66e4686423f82f608fc62a8d0e870f4f0c689423f82f608fc22882fb070d114617d84238a62093418c8e89010e2e6a11fc17b0042343c17d89e913ca00043ae823f18860424381994b062e4e24411882705be03b4075938b102a21bc9a682bd058246b4409848d04d217242e580490dc622cc3d0887b03e61d3c182423f804205ec68793c31a260bec9eb8aaf284200020bdc17b005608fc60a8c8d191e0004015845d0a6e108c53f990902be5d342288c6518fe324c2ab864d12b111761b7842312de29fa211c5370e062b6c3ec886f322e65b4632423f8056323c000817b0a6e00ac646823f19261c049e58a7f084611441b7442f8e9615042174451ae9a642463f8ffd18c9108e0158c930e024f2c53f8537191a057cba6847b321231fc08d867518ca0f5e2299006847f00ac3ae87512762493418a8a7f11121f5c934823f08ba0dba11fc02b020a4724632847b0e4e53ec9538c7f0976479c02594b30166621a0bdc02b191600849b38055910649a4c09804a800301540bd80011a3634544fc89f5188e036e08482e30a661d2418b937711e2208c412938b102a4a6cca88305107e1d9413486090c4a1b84459887b0e1a0654160400182f6015400089ed13e2345c1fe80938e06042429982fb0e924ddc18b9389271e208c412882701da03ac134938b102a49a494d886f269a0b041829567107e1d94409848d009201bc3698609214100060bd80550002312406d8703021228044fe82fb09d20c5cca5938905be208c41380ed01d61fcc9c5886f269a0b0415e97c532da204c246804904d233042e385c90b960174371929f116633ec43d87a103ea1944049824d047d036eac98d10800305ec02a802b0002036a0b4d3c31895000617d84e907ae0424381800102be4bb4126831f1046209441382e50e5e4e2c40a929b269a17242e585d10b9e1b340b482c11cb212340c980ed00c21ec421192af2b9a0dba211c9b50e920c140fa887680030bec9308703021214cc2748af7121e244c76b874926ee108c126938f0e5e03b407588230eca0b9413486d32716205431185c905820c1443c819303e600021ebc5330e920c64605824d0fea0bc4c0f974f1046209440a92692536654418281352b9a114206dc05502f60bec06d932326cd036e17d84e9188627944f481090e064bb4126831f10462094413872f05ca4e2c9a686d30d9a17242e885cf05820af472c848d0326036c07680610f5e21ec3d086230e8e07d432883d70c1913962728c4282f701540bd45578a7e1c0c17585cf08a64d5c1cf88bf108a213cb1a44238e060bac3a4810906564e3c13482670a66233c46c88d5271620543e8886f05820c1409a91ad032606540fa81f301da62120bdc02b192232340158533182a0cac605804a80ab00ac02a854d0042569c0bd98cf111a35bc21184578fea345a211c0550042108c5168d14884700ac02a802102f60bec2a68387ab4e638a0bdcc8d145a324202ac02b00aa0e1c2118d0f1a3634543c287cb02f6196a211c02b00aa0e1c21196db1a2d108e0158055070e1d141939930870f32446458c8f105a29fc0bdc15f2e9a6464ae7880106dd0516bda948f0db5015602a802b0846051468d84731a290516015805508460e1c689817b3232057c0a243878056115c2ab8d171a220bec0af9435070d155e0158457068a14c43a484731a1a0bec0af974d19ee0c649ce853f07a635cc438882a88af115c23993c51569115e22b8ab088e75734ca188da884732346488c8b1926) (ReplayFast.packedGroup 6 0x1cce97983fc8de3255402086f10dbf0c9c3a586de8e634efc1fe472fb32a2afa38dc5392655182e98c9573063a1d2c46f87c90f9a49a440a92bd25222094182860b06051b7e39793188d774efc60246b18d621cc498c831d0e9655cc46f87c90f9a49a41bc8815257a4a444128305060605ac305c60b0d761374296878906b21c2436f46e3ad321cd4470416da62a1f2493487d323620de440a92bd104a236c0b6835b860a504c1ad87bd1ea2081438483ed11451ac638d84ed008214b43998d2f332a137456593152e9a057c6859359188a0e0c2278cd10cea1ac437147338e3613b4020852d09121ccc3a499952632137456287c90fa64c54ba6815f11b6341c9ac87650a7e5e0467647338e360104276852d332a4c643e988db31225734527815f26b2311238dc71b0e622554a308d228e631d1498c831d0e5f1f249348815257a20949ad471b80822554378470da61234aa378d3091a491bae663892d16611ba639d92250e7d126eacc849a8233137408c4169864605a2371c481200d1b8632b83fc8da7195c193874515ad05a607884dd02d11b3632b832715ad1af608b924c8d23597414a8bbc847b1e6418a823c8ca319a451242e1849e0b8231fc6f10c7e4e92134c39f08963bf211fc097073e114ca7f404189ba1a4411f804106a214b413486bd0d9a194429b9329276250cc18a84bf1f5e1d8c54988f9153d1b3698c87c923f2205498283190e925d5c52546bd8d221a4c11f426984d2010498c87c924d247e441293050fea2b02134c6910082508413489551a5909a63488113068a03c438f82688d27057c3ea46918082622498c9269104a09145ac465b8bb6566a328d995158d188e3cc851b112a02cc0ad423f847e0104ad38690847f010411f83450c4508fe02095a70a5a03c4328871f0226508416882630cb608fc6934691b32a14b455d865baade49d2328c0410c47188c07882e31191189629691c3250a3932311d3192ab649a408488830e6518360509621265917860ec85df8e3e0d14b7945cd9dca4cbc84e45cb8cee2d8c511434f8b8639c2020c9730081052e5148a67023e29a20a3c8fd111101061a8814701f6010409e898e8083051c4e88041068a0d440b2864a8083051c020834f01e213749ff8351029653344e8873929461a8cb6885cb05de0bdc1718ae28b9703c407d8f071e7a3c940a685e0869f03ec1a8816501e23c1c17782e314a1051e020834f0b960d4409e8165028d0f661c3958a869f01041ec834f0b9734d493d85c9870e162639c85df0bd249cc99d9294869f1c4c1a897e9068e0d3c2b9cd3512910f6602083d90ab71c4c089834530a254fc27d866901b10f6602083d900821bb4a67965d31e603641a8892f0e72528c1c385e933021a6c1769873241a0a5c078855783e2489a22ed56f2ff50f6669a927b07b1114694e97fa886305c40b7825d03cd0f6638992c50e72528c1c385e93276535cc39831504c60f64c448af9125a30a21ecc0f123610e1e0ba8009003205bc1aec0f9055d0d3e48b891f29da23ea18fd6830a6e1bac3bc42bd8ae60af2184d33b29990bc641192d085cb23bc51a4147868e24ea020c041028e0b7e6f8815f06a24c02160c4ef0e6d0af62bc8672828f051c020426b8142625a0a3c26b01e2137498c8319028d0ace05085cc84d70d1492d871312aa4c2407881131a4609a61688263047d048e2298122847f0c648d8407b8a7601ea020c041332a08fc27692f712aa2a7211fd99512aa4c2455c423d812e57d204fd88914e9010604f83e70e2603c4cca8041254613b4b8d848108de032c7869889047a516407d8f471ee609341c18a90847b0ff4535810314cd0106078925b07ce0d440b28f1101f60d1ca2c84ef0082400c1c19309151d05a617193072b39051e3e69269269a2094ace88ae813f4c24cca809f12aa2b0a04fc0f112aa2ae4c9b81468127233c3b2405580aa024c04f8ab3260a47e44118245173d027e049802b013e0594274805505f61c9cc718aae813f01540498001005611748f582fb00560c6404f87510a6e4ca43d597cb2866193425f876306de4aa4075d1f9109e4c1455294df1519027e18c82fb06b2027c41195111569027e17d8359104647e49828a1b1489024e02a80010056024c18c80eb2b4e343c04f81692842064eac984e482d3343c68d94ed2ff61d242728113068a1c7cc7d40eb81d634740b4945f1a3505a6299874923d633e429f848502be5fc49bf99192b1a12fc2858cbf06de054c1cf83d3089602442188d7510e903aea2f83190cf6346cca48c47022614cc3a5974d19f2197cb4c823d11c2239465f9269271a4a6c42a87c1114220fc3b294df01d5024e0008055012605a40c994210056139402a831f00024dec4f382fb26ee209416f926917ee187c374836e832700ac27482fb0326139408983450e3e0c64c7183591a22208c3a498f883274dec0c9416985f60b92049c2fb09d20c6404991f5070d024ea2f831905f619ec0b4809306b214cc4129269253609acab3876507ee12140af8fde812705a4299809305660bec1ac8823104a2054934929b04d620fc178813501d61d9202ac0010056323c02a802b14fe13a492991f9110208fc6498269057a322c0109775241e31fa15ec751005629fc8f5853726521eac63f943318ca1c7c04b84bf073e)))) (q (q (ReplayFast.packedGroup 6 0x5a644482ef274d03ae1e1842302d25abc0758ab1156e28bc18e82548787108c0b480eb0a4e00843769233078651d44468d6f110247e49828ab1156e0c74c2d8a4481d729c429386ed06a2533ca08864d0e7213542778021070e0f0c2a88881110649a4c0980eb08ae17c417640eb81d6008222bc5271e06245495089f284ab4d9c12a82f726f905a6211845702d262dca0541698042149c5368ab102d22ada22bc35102ca496c18a84230a4e008422b940b14da2ac4517845b1296507222bc02124b60c5437692310786450c3958a6c8847108c6868aaf26c2344a211d25b062a34343028aae87b3112c24c425380fe094c1ec43eb81f6576452c43d986a20594bf9435797f20d3608293f484a701fc020825306ae0d341ec96af15690f66b578915121e244448993672702220c55b929b296e16221abc34d155e344418d853313ca27a44f389eb0cf622243eb87df253623a43038d1325e21622129c04100fe094c01096af07b22ad2129c04100fe2abc686831b020a4bf41298b9a869b0d44272834d06ae0084293853d06a21c4cbf38743084619fc3eb91f90fbe49a44408137319e51d424f83eb0a01108ea768ab487b328b45584359a5de528a1abc357128229b21abce050a062ada1a6caaf1486310a193c0ef177d0b7e33494cc80ff010403f82df114a37c4cd9815f2e9a1e141ab8675023635dc19399471a2d0c9e29885410e8a1b4c67b831d07a6644a16fc04105be01fa18bc32727da0c5a16fd4610e960c7416f8bf701de0bbc18bd2ad06b212cc25293e885bf0d449a284e5063a1d2c3668d0d05be34440ff836f05e22e6a16fc31d14362e6a16cc65f17665a620b4c45b314d01fe16f804100fe344c1a693671106036e9349813174501fe06d804102d201fa0c9d8f3299e19344ad8bef1ea619bc5ee4169a4b60d141a884e506de064c69a81692b2663cca67864d24b60c545fb89e719ea0b647a98823338a32ea0b4d25b068a0d4427287510dda254cac981691975064e92d834506de0d44272959306a2139468682e3084505a64f38d35299a50fc32686650cc233d497794df294621640b48b2280ff036c2a5804106a2064c2ad8317022e0c3c4e897f3299a50fc0a681490cca01fc77b41a5845a433203fc30f1b9e14ec28e999b00fe003486681a5045a423218bc55b06a2139469a959305c634449ce83171046209440a929b32a220fc13186cb26660f621adc44101b1064e06d804106de1c4c1ad819302260d14168826326ce220444688151ade277c22b419386a2064a1adc0411a1a11cc68840db914a0f9c02080db06b60d341f38e3b0042279a305c1f117550f460b9965086b70f9c1e8831914360d6a06dc04101b60f9c1a8834d24b6533c1a284e505c60d6cb2e81f12179036e02083e7069a0f9c389804106a2008468689e913ca0f443fa831901b6208c272881502260d1434c40db8082036a1e8c0211a210d6e0108b9a869b008468942f1aeae0eb4c09409f8702027a170c74b0dc50b2632a8c308357112c0d540418dbe0102122c53f29c5027e1e8841c8083027c020931924d220941228bb482d335bc968414b8c6a603a08fd1f905e1046633f925f05c1027e1a681190082027ccca8351262e059408f831d3021047e98b84dd0c4a1cbc305943d24ca0b2204fd99500820d3408c809f02961c5c1ad816909da23ac2d49493023d05a6984816886b703c4020834d0232027c0a5871706a217d45d088df0d961cf425f96b104c64c243788abc82971c5c565931909ba237c93486cb1106515cbfd8a970e5e24b45d08a36813f046404f80410c4a0d3433d88df26126524365835b02da23aca51814a8c4b622453b411f9c2a4a4446a8891152a28d408f8aa082d30d440b28a3101e2237c17b8f070d9659eca2b8a8f2046017c6f9414b82d2052a2f4c087292d0c8e191981e87c3314c0c88b3082330d34cd9811882db23ac2d44119869a01040b6852d01e249ac08c42c9859203ec93d871701e20d44a5194570c4a449c5f28b11061a0bb47df81791e350b2638b84dd01e214b41a886ed28b2528c538945709760bb416497390e7217a498c931524d25bbc44185830aa211241f08625224e1b7465c4625963624b4658460ba4f618f429c84dd0a5a4f5428b9319262a49a41c08883297e107208cc60b023203ec07883511475046608c871701e214b41a886ed294607fca2b82ed026a1f349488625010e566c587831d05ee093c7444625995624b458a411989ba0d4437586250c7a04645e0830d27764812312c4dd0a5a62245e08c2f2ae64c5447b83d30702309461d85f309de4ac208cc53901e243d4084811905c61b2c31287bf27aa0e049348517309e1092375c3510dda528c176988915e60c7498c82f7049e2e42305d88911be314c365871728ae528c375445d81e23daa0b6c04108ba22ec020834d08ba05b45098a0f0c1505b63a285410cf614b424480f109ba237c3688327263205b4ab946f1863a46c21adc8df0da213743a285410a5a12244bd8979063a4c64ab993150f9249a43e98815257a209446d835a88bb1c3426e845d0632286c5d546b188e20284c4a434d8de20d34276988907fa362446f434d8d621bc402087352e364a8c065834d01f603c41268f46869b0d445db834d06324a8cb8d80cb2f811cd63788df10d61) (q (ReplayFast.packedGroup 6 0x1636c548aba8b1306cc80f455b841a39122a9c9951fe514ee19e958704f5147e13f8e908a07140c314862b18f5140e64f862d18ed12ce634838318ed128e316950485eb0384951424f810e18b412796548237046c25182f5168212cc2818b4489670a949a48b37008212cc025450385ea2d0441682a485eb010417a804a894701040258bab1692128c15244fd866a3ebc01544e5a4ae524226ad39b005512ceabd84a58d96237c015435589ee2b5217ad3d30055046e08d842f1682046c2178a4702360ddc2178bab06aa0cfc40480e109fa2e9c17a84b286ab046c217835488af087477b442f8eba0a921bbc04100950c0e227842e82f7195c32f8c828237046c22b837714b6129419f8113180a301c3a284d509ca65dc131833302f60c0c365938d11c2217ca518c0089cb1a1c60244d5867e057487b44a5980a2f04603935511c249a43e083eb81e200aa1bbc11b08ae0fac2528abd1a560ddc38b833f02260b4413180ef0e9613541998303271a238442f8d231ede48d4a5144d586ee2cbc17984b3867e55fa252c4a302350fae08d8457094a349c1f58d2a894b28442528d2888af058c22b445d805603ec22e44a58e8a4a0401544a3ab7600aa24fd74d123664646858d2f020633421f5c3eb0055126695e92aa88af192c01543eb8e022d6a08dc3eb023601045e98c9919361d149408c8a8847114c211411b8082046c5298a8715121d149408a7e823713b4020811b17b22f6c29987452e9a057c9ac99b3179e2f345ea8093889e195431399790125108e273870b08ad046e276804101de108c07d811b19225d340af93593366321c63d8c9f089e19540818c6d090219d47bc411b81f6108c077874525025d34cd9830f0cea046c7b3447386660b62180c4e70e8a010432a98df073e0c0460844578caa0e7c37c44238082329cadd8c9287d7010402a974111bd0d561aa8baa87b314cc94643cf8e4230221e1d179232e3bda1d8d7430bda09543cf43778d7631421abc0d9014200e46ef435596aa4efc5a041f58e9e07d4182435188fa18f4359434d8e8a623a194c0870c56085a193c52d0a620dba192c5db07020b8a191d4f92fda1de217dc0f118b101febf193e30ef1010603f804106320becc0c931880ff01fc02a419383261f6a190c8551189047e045811e863b0d442db431b868a44f218bc2111cd10bbe0dd85d685db008c2c6429d853a1bd2171c52d1c990afe012837680ff1c8c03f42558cca198433480d90b05094e31998ae849f14bcba4424d84fa26c2124c47b12f908fe08a998e842b137c4b641ff82e20f3a0ebd21f0ef506ae22595028327215408c41699dee088c8864041808201fc02a41318cb2537a08fc47d240504661e983d881d71c7c089834530a2271a06dd9550d56375203fc04100fe03ac0b488eb09da4c5c06d81190e2e2d1c2d4873b0d96047c194823e823f2ad4517889105ee4f3c965411981b623ac1b793170326046436592830aa504660ff8c490e160b8c40694a3164d036e276813101b62d1c08c8b29064a4c1412482f7274d046627694330a12047c06d87170262046469a94cd0f320c540d5864d23d623ac1b785a903ad06ae332866123d613b45a388eb06de1bbc37392ef0b525344b5a816f13ae24ac4d986a10d4606aa06dc8eb06de093410a80db0fad09361a884ed13c250ca08fc4ed24da528ca5082151896047c594413189da50cc28488eb06de4c5c48a8911156a2adc38991eb299a1e64552864d0cc2199418a83d328224bbc07d8a5905de03bc0988825049a0d545a38249145d04c636588eb06de49a4b76813107ee12147ad424d94da296417788250f7e214440583550ede4f942518223086d08fe9418b271982041444482f7237d07fe8b78a4329460bdc578419394da652455a417b8a6653da0b4c0eb00fe01040b4817b09da5c6c38b8bb70a6e0464c8b92f708de0dbc0ff819317f208fc65e41938326093419498eb17de19540eb424d97fe330c11fc10501de0bbc98941938ea20c94c75819283ff2ac452c80ef05de07fc18b8ab683ff4ec418a824d2855075e44498eb0fb62f745ae8bee83272f7411f8bee82f7010403f80eb02d205ec276835125464bdc1b7971b018204643ae8193316e0d2476380870549064ecde831b14860c9c56a417b89da4bdc1b7971b08de14dcc8b8a6d15622a34552810909ce05ec55b870b16e905ee54684e7299e66f4326876f27f6537a0b4c04100fe03ac0bd8169064a064c4698d16832718144f889ed100a34620b4c17b064a64dc0b486051a2d05a6192816882f72ac455a817b0da62ada0bdc53306320934c9b974e82d3560444441198a3e14c42ac847b06dd03ae12980eb00fe01040bd81690232064c1a6987917fd064e010852724b663cc18a80d931d6064a0bdc11904a905a608c8bf7155e05ec689832901de0bbcc7583b102d214c4273824106de0afc65d417bb1e605ec4988cf482f7279c4f594cf31e63d4c71d864d19ea075c65d411986a2551c176811903fe51641b784d50a62604c3e4926923f2220c93a9305155d04661a8954705da046401098c902f6604c3e491f90cfe13920bdc021010e149c5368a2f049e0c8c55b4119955e310c5918321023103ae129807f008205ec21180eb0a4e4a841ab417b88460084293817b156109561a8816507d5) (ReplayFast.packedGroup 6 0x6382028d17700822c1402886af0096084c0618ebe80a345e402092392d761ab477b805922d611142158afe804b45dc6e88dcf008a009433d8051033e4434345917103aa115a0cfc051004a19ec8bb8dd11b9e01140e884570ede45c2028c0250cf643340209177008a41941048051221a1a343458681009645ac8b8917906d61f2c77b9221068210e2028c05104b21e7a028d0cd22ee419410480510f89015e832819f00890146028869922f101468669177004a011433e86d322e10096866804122ee011402b8025034e01440e881d3221a251471683730f963bdc0538ebf00de007c12b87f70f6e02241fb80b522d50146012805722ee433402290650412096488681b7174a149c10f9179034207b4028836b00da0efc1a08a4927fa2ec20d0c041219a069c8bb82090b26068488641b7808a45dc8668057004a41941048259221a164c0db86b903da031c1b941b7834e01040d0c1db106638b2012c025219a0114343910c804b06dc02b90cd22ee37446e7804504be07142df81a108ae45c40e7820b1d7e00941f241c5808a015c0db825f038a073e0e787c488af168411ac4cb2da1073e8a3950d22e2073c716900b104e16ac9698bac838b45e48bb90cd041618c475f41b7a19a41948bb8209008a1f140cfd147038607140cf40578082011402b879f03a225140254057a19a011402b910d036e5a8422b41b780ae1cac886419fa2e25af471640578f3e011411a85bf2d4e06840cf805900ae451c71680411ba2373c3d58b05036e1b723d5ce2d00821a8c352917122d6073c1dd940715f508d611a90cc8dbb073c8b84235a2f23fcc11a86dc8f3f0104866917720ca08240254631846a18c22e6d0b52c9e222a1c4c3890b9917f61998c9a899716e4b5d8059101508ae2b385692d9e06820dbc5a10bf901168468045221a1eac022879f221906c684682410456154a022c04504b206c2022c045221a42343d587b8808b45dc02081b10fd63afc02281dd036d01163f58ebf211a132c8b891770362011441c476f8d121dba022d1471c5a01040d3804b010e01143b748398fd63afc0209177036f06dc83247cb835e4432265c04122ee132c88687cb1d7e084402547cb8996443484682230ed63bda3dcc7b92219132e02091770362077c83287eb03973afc0dbc213009506d626f81ca836306dc84681b122e206d43e5910c836b44340da88390f8a44348bb894504223afca8d84ca907338b48bb8587221a1a2c41c41b1836e06c484648398082419410788338046484a0d8d10d22ee06c441947cb84461f2c77b48338f8a08441078ebf1ba641920d8d10d0362451a414c50b171506de0db87eb10663afc8bb88290f8920ce0db87eb1d7e45dc3b3906490570124c7f476784261f120dbd08d036e1d9c7164829841635ac86641b7836e451a413d00b2d9a16ac39c48258a1222d2411c041160920360208c948fd720342e1908d22f202a43f5480d81520a7e14f908c9017015c2fe48098b421fea402d0571b7920062d986750ce23f0c30b89350ff5194e32999ae8fdb1fb48af83bb1c491fb61da83b71c511fa63f6916c833b1fa48b34003833e06742b3800303111fd67798e4104263b723f9c61b0f2d1fc630d879a8fdb417c10490c48fd3430c104905c8fcf1864a5747e58c3247941f181fa8f7f0034002806a8b7716cc2dd873e8eb71d6cbc597970d8e0ab4a9047219c9620ba304c66901b21994330854904aa4e1499d8491238d17162d985a10c01134e36184d28b63079c2df97588b17130c289879683371d6499d961703360d1a177c4bb097a1714a9142ed9b9a372424a8d5e853f069477b4197a19a08c48ad4025804a065c71696a70fda42320cbc1cf228d00962e190cd004a38b4b53908d045a1efa012c2ed20ca0f9c0128720808b16c4177889911361fa441981970b16047415b91631ed644c414d930c804b01742df81d1034248040229163053e162c01288210f6a0182176c5c3219a182410482ed1c5a5a9c390c721211918c60548ef685db161c1f382ed0fca1f9c41c88a70b1618c48b18689082245aa0abc61902ad1c862e190cd0f5e1c823f6c1b9228d1b4e91c86d28fd708dc77b47cb815a3fca3dfc0a51ded1eae112917916c61eaa3ded4b31ded1ee610c90cc8f3f1e7c86647a98f523daa3d7c0b31fe51eae1118ef68f4302d47f9468788ae5a84343910c8f3f086484647898d3a52f22d7c67d0b5d1e1e2d3900a8edf1cbc8b5476b814e3fca3b3c0c51fe51d1e11491788e6b08d48bc472f81963fca395c68721991c861168ef68323305c0c88b028e1b5efc581824b19291be663a8c8b0706319a37ac29f22e11bc629b976a8dd7195c32c8d048dbf087c86646dd81663bda369c2351ded0f0e10c821d043e0f0a366c52f31591aee53d8627150d1a668a390653306070cb538e2c8d0f087c8bc467f8c5218b4676466f8ad615e4321435f8e021d141af464b80820cd4abc8ad50a6231e2319c0410a6214cc63d4625ad8e29ea280c52d16dd027e24482e3013e14021f7c0f1091214ccae688cf11b220ec3e8886302720fbc171460780822a0c8388a7a8c0b00a47f745a99d4e413c109914088bb046c22e85a88baf3f0c91145a98b52046c02085b781f65d147b545a98ffe046e08d85a90626053c18645a981de0c3418980e116e5))) (q (ReplayFast.packedGroup 6 0x151486d804100aa14b4078809f0ea224cc9ba86d71fe218fcb3483151f923ebc2c088ff1506173c09a87cd269a52d45328a712a1229f40f8845321ad027eae7816321b6057c1aa80f10a5a010423d8535151215043a5809f026a18f43e4945315051b5e3b197e88da7573c0b183108d9b010465146ad8082321a34ec041193d0bbe0208a868337066c177469989da1cfa347c31526e9108e3a28422894b12949364687820a1732342c30b02351a0e9cd8054814714ac05146819c1e0b4a182c74b060919f63a4872300aa01bc46c886325f118c607884890e8a14cc12287c910b6233c09c82e307f262b2076c44f0a661d2407641c78daa071a303c0f11925048626e80f10241173626e931901e24c3a2c9c041131516160208a7e8b03010453c443f81e210fc785452f8a5e566c58b929109fe23543b242c9994e32446368c87059231ea1bac54106e9158e1968c3686ab03c41aa4529900610821aac33106aa62a2254c1c1194911ce17583fc844b233c46c91f90fa2222409a80f1044a324a22bcbb9235110fe5bc8e6488570bf41738c1a87df2a243038a6486772c1c3938a2a866b15bc2c086f3070d0b16a9c82e285874da43e041238ba62104091427794962ed407891d684af323c6358c85034a31e2118c74b08e505ee0bd92ea84572a1c19d8c1c844b0cd453f41b1866a06c2110c1b3150d076e0d98a88839b1ccc54141c7a8064be20d9c1052ab506c61978a64813f027c98141af8a820fba0d2c659233d065e6158c4b238231020bfc6270d9905a619984a8813f1f343e99291013d02d62cb81c1150d028e297836e81134a2c037c52b2f79015e53e865f1511008e26d835e801b003402b800304c1003600687af00ad003602b80031c5a010477b80a3211a07648b8800d22f2008c8b58683077610ac63491cd1905008e3978056801b015c051908d03b245c40e890651c5a008c8a38ef7008e069c00684570e424334037916b077601843d887e102fe38dc118828b04fe45ec8ad8f6b22620b0c13b406f80ae030c75f80030082081c025405780ae44340018e2d008201bc044908d2d4245e405a9171039a1a1458240b580de015c0448f9d211902260378057221a000c716804103662c1404491710d1e1e848b540898006010402b8e2d221a06cc4928b03160a249c037800d0b361e848b5822508b611548bc8afd15fe183c2d9924707b6160c115934b043236d420a81db219901be02b910d000638b40208ef71cea01bc8b881cd160a1a148bc90b5035d01be02b800d0b3639d46e78dd10469015e02b800d23e20224037916b221a45c43478003008238b41dd8c690792325402b800d016a320c2268c7708320b1402540b5a2d644348b8868f0082028454185291fe5022602b800d011207548f8800300821daccc5408980ae4434001908d0442456c84b8ff280df1e8402bcef7221a1d1c77b8169211a1f2c39098b88007015c12f8057034a0034037887f219a022491c800320ca071c0548ebf040e1f12044c00d10fe433477b873500de0694006860f216a10fc0cb406f84b2015e02b81b1034a01bc77b83732d423e7405a86b680df44343a3821d0b25015e02b8585034e06c433d910d1c5a0104006869d0d3645ac8b883bb228e0dcc8f880a7219a3afc162801f00de095c3fc87f7113a20d43db85631f4a02249699163023a0f9c3d44585a21a3bdc3a385850b27597486645859dee087488644cb820a138ca4441b1834a06c4886800d099616148bc44cb89960daa0d8d10d1dee1d1c8868ef7034a003430785bf044e087433881b122b5015e8bc8057221a00342c2d1f10dbd015e8bc80571ded06c68668341105d06960d28585001a47c40d890cc8b0b0694846910d001a08648f890cc834b4234051cef7001a21fc0d240538b3616142d9988b2101000e0e892150ae2169c001825f0c85000e0e89659000648542d38189000a478c900805304be1b5c059871b1752028a265c60f0b7e19c41a094d8839f1fb40e744578c1e490221fc5bf243a5b0a21ecee3040e3b7221cc4bb099a5a0a0edc4910eae076c3cc437f808232721adc2eb182d0d4e0208c9685830cac1fe422b8c1e16cc8ed8673087a0d4a10fd0c11e62125486541db8a921e4cb3341d78e260b020e7d1651c4e0ee48ae41cb8082266a0e2c10d322106de1be837f06b506867278eb3092a3af20cfc43f0f2a0e94a9140598dca075a022d3f1126500962d198e8801b0094b2e9177001a011402c81d522e2161c0129207221a1a2c0e98e2d034e01048bc819f06e608a477b80a71d7e02d4108825722d61fe41dd889d0b5d067e006804522ee0094903910d033e3bdc020804b04221dac75f4059808a009485a8045001a00948bc8059189a3bda0cfd17900b3481c02bc22922190036012965d001a0094886917904521ef2006d065004a011400680570b7e016412d8721249d01668bb802500ae170c75f821306ed015e12c804503b245c48bb8025008209740e591790cfa01048ff80a901863bdc8b584430856320a006c045004a42d4022802520ca45dc8bc800d0b9a015c02c91710cfa097c599865f163e067c3b38ebe833f31348ff80c30885016602280251ba2373cb68825f0456132a028c2131d7d00368bc8045004a4194020917700ae014433e865722e22c2cb5d96d1001a) (q (ReplayFast.packedGroup 6 0xac1858045016a1c8c0b0853123d603c417a82fb2736139404b8cb685eb529c8f580f128de12140b185090ac212f43cb864d05ea2f1c97c42f5955630c454a416186160584a5d4015816a027c188945f0029011605a809f05ea529c0158045060247ac46f86cb26321f24a5091f90db63352180c0b523d6036404f8a9f120e1f8a022c2f500564e6c02242f5a3ee0112127c0b523d603643f14045808a027c18580b5294e2a8406dd28700550116020809f18f60dbc93d809f008202d48f580d90b261d4429b877926d618e406d93f1008a491424b97cd2cba0a5453881f10b6242941218afc8463612c6084225873a2b820d8c36326a21a8439f407f816a47a4c9f93510a121a84a6640158a8a14dc3a88ff123d650cc03f84b7097a005400c8933333651020cbd12f2c9d05feb2e87f082c34de428480b508fe13ac8f580d906ce0d8c19a879904e213342f58e5e82ab02d4a53831080ff1d4429b9433097a24ccbf486650cc229c403f4107b27e533c37692450ef102d60bf810700560bec05a81070056027c0b0815509da2a8c25285631f5d05fe08380b5049e00ac244809f064e4d442248161044a2cec486846f1962334465c80870c5a1d2477d41618462058411280b5020e027c0d8802b0912093c0bf95c926a2112429884ed1676021c48d846f05ea14c40cb42f58a82332465b862b07a61d2c200417f816a093c9a88107005612240b08231044a055417a838301e20b8c42d88652522213c3e988d531a611bc180965502fe2922180cac307f62aaa17ac531152a634c2378a9112522a2a127c163020d08c611884fd020d08c61188155013e2a744348a408463041c48d80b4844b041c17a80b483b700ac07d80f307b1065e252822482c324340834155820e02d40b0802b03b608c4127890d2e9a66cc8f4850b01e24b64cd684492f1e065c2978ccb02aa2cea127c02b09da66ac24f4231820e02d40b081db23d2142c96c84ed3356027c61b974d3366336467686750cb233b46798b8d0c8e0cac33f824723020d8488d41dbae9a02d4cd9810702c247a4285890d25b200accd6844909da66ac04f848909ba076c0788301049e566c43292910fa62354b2a817f04622e4a127c24f16750c0615285e91852055466441db83b60c04182832f0e8a53241ba88e1073e4e34bab8b80860b0ff44348b4e86032dc44348cac83b7150466b8c35195e0a941cf833903e21c2c084886b103e0c120d8d4f90c9e1ce2083c0b5013e0104083971b036231f4242848108de32846378c890206324a0d8c54d023602d4083971b2546030425481db0082027c5db83490362012c1c98301010e3b0431298132e3a1f22180c30106dd12a608383ef8a6e645a164c155181d076e05a8df1020f0104083809f18fa02d464982c9008213b40ed860711be31643658c6f0e761ce438b85f9183e0b9c58542c98082041c6498041020e1574650809f18fa5d34c8c8c89020631ba083c54d020e046a115c04118b231b2112c1370f921f4c8fc88db2802165a083c22505920104083858519224d2460a4107816a08941648107013e08ac02081b11f5e0fba083c09f02da0104083858518ca264c60a8997020a500427384a90fb22c049a6812785ce049a083c04101e20c0424c8109283623fc4808581020e0b9c2548a2a8933010462c8c0e84570104177822b1f5d0c060208c11283629ea164c225016a027c2ae974d3232057c9a8844900820c041648c7f18ca3244c6f8c8c85930c0402080f105921d14318862702fe14bc4678c0f0932318a318c4dd0912150402083fd096631a4641870b02121f0c1714301808231dc6308c7b060231c22cbc17f07f91576cd980b4844b02d42ae871709da1cec36588df016a16140208c910e2e13b439d86cb013e18cc11292588abb02d438b84ed0e760a642a2811305a65d34c8c815f09b214142ae44a9890a17d412e94a30e2265aa1c9d7ed298a0e4c57744a39bb6378c1fc8d4c84ef1b2c1de40b58a9a12a434280b4835f021c25140b584ee165c04f84a9064e00ac48680b50c621a545da8bad0e9206ba318c5e901e212246668ccf0e8a0704b2a8a930f925d3433e42778952165c04f8327121a02d4a37850b0056058c078864b2b36216c95e85e90d2a09dcba692d9176a4d543188b508c9733345bd9765010e4eda2cbc09f016a33c42548b890b2e21a467545978056058ca37850b03822a7c96c8755186512a605a8041191e02d40208ca5013e31e4078864b150a5d34c8c8c8518d65b7461843d988960e0c6188f710c9a193cbf686ae842f01042c09437179502d6020809f0a9a117405a875d061614dc15282171f4e645c64985e918dd085e05a875d0b2d02d604f80b5042e1354015890d054a33442f48cf286bf03c45e382e2842f02d402084a8816b027c05a890d02c600ac19384db0b2e1d1436a835f2f7a0f6446b83150fde0dc4120825f04b22c34822872d010e07c410b4597930a0a9205ac0b50b2e015205ac0411922027c0208c7b008203c405a974d32321ab46f58c6c85930b2464f467d848a32d231fcf112bee4052254c67d194d027e97b84ed0da6027c02a92f709da12f4ae7815f02c6010429680f1150a12a43478ad4813f573c0b1809f06190d5629f83ae813f1b4c97b84ed097e12f425b95cf02be058c23d85352392) (ReplayFast.packedGroup 6 0x1e8ca638265128e0114c54891884e70d0438f87390e7e0a64bc64265816a1c7c1888341013e1e643ac875721b23f342f385f50f46531c33980450e86142401582c90d96099413998a912410b2600d800b01f20dec01581bf03b207541b88a09071a46f417c9656808b17843ea82b5014e01141c6419ba94610c4a6886e70dde34d412a819a858360bc010419b83365332150c2b30ce509de1b1821b143200a4150978284370d8c1b084a0816b005412b8311013e1c4c01580b50d2a31441958faf157a576c1a18276816b086c365802b0a564b8446c88630169086e015941129460e1c39c92650bce17c410d8749002a0b0453798a916a90b063a4852b002a0abc16088cf312208c2160c74912d10abe00a9555148d09de30d95be84e71d0c8ee42658056148426b84510d29095e0838310843700ac38995db2bbe0d0c28d933b06ce056c00d800b06f652cc91080f90436282211ed82f192108ae9888e5884430de4245950083b7010464c4137acba2d7c26887f2813f041c04f81db0d29036e05082b3099e056204fc09f020e005469380db026e3b6455e413784420054c54925309ee1f5c3ec9269269a604c09b8ce701065dcc7ed834100ba12346284221802a07c41b1815d02fe5da455e40db802a07c469182470442036c55e83430faa270cb268c50844300541b3836302ba05fc55e8331213d027e11e809f0e920884bb983150056288498c42218e9208f404f825704be34d4299836302ba00ac29e848926321f243e6926910764a4444182e328ea0fa4c548a9f045608846e3409f84ae1d2404f81f131522b040ae83430faa270c1608fb284af6004441929b24d2220440a8533127a1d24ab387c10d961d9410580e904220c1c13182af04ae0d9c12c8d6b1f81095e87e9119023a5b3470e423d847a005426a874931523b6455d423d89aa00546908749311e23643e89319005508c6c548ab8845719a457a8462844320dc19a8270842f222453741db802a071e26a8ba68363071c0154107a6ce220c934982f005502d670a802a813f630c9b34045ac9e1a44a4f4015816a00540228973005501fe1a090d92a5100560228015016a027c0b1802b00fe14dc3a8830b17e610bc4ac8fb92a0e03ec0a7965d0ef203d42ab96070b5656ac339407f808a00ac0b18015013e041c0d881db00fe076c0438647087d076e17d8b3a8363041c022809f002a191c015890d060206c49cd82fb199106c60b1840282ab55546144107808a02d4a53809f020e33bc54f99691711041e022802b016a529c04f939b250e2a8203fc62d0c5634b2022c015016a027c02281070a6e0554b8d8df1322e11bc03f4161808206c203fc07f064e274418a871300820584c7581b19506161453e81030b01055608380b5008a005404f815482c3045c0208bd5179a294c11e8bce82ab14dcc8b81170082000407d80f102aa0584274821703620e0c0ed845706463d620edd3b1062a0b3c0ed41b1808206c453d41db80823ebc52941558a6e645c7e4854502be1a4cba6926712b2115c25b84bf1eba21740aa999b0a3a04ac1398f4904ca2f54bea8bd682ab0ff460785cf1835041e1878045802a010404f804502aa1d7429b82a5020e31e4c8b8c6b0bd20002083c0b50ea214dc04f810682ab027c00a8041016a05540ed822109da64fc646899713260dbc0a28c7f08de156428494cd24ee19ac97794a08443005400041db82aa027c02280b512e6010463c8faf05f61a1c98c831518d601743e684eb322e1204948850905c61e641c098d482ab076c0aa858483b7011400a8041016a027c11084ed0e2610ec0ed8f0d02aa2a0c31286bb2325076e05a809f008200540228221327e12240ed8633323217bc2f2890111fe0bbc18494d701e20c543a487c12362237c3e482630d960914999950914f9088664e8a850d9a6464ba6825683b7010404f815514f501fe4b9836e808b00543918001008a02d404f807f0a6e645c0d880f103663ebc1758315276212620d8c04103663ebc175823080ff011405a809f04ee4e6c09e8041044203c47d782eb04560c5460e99170e3e611a022c723002a000404f8041008a29ec00a8a8300fe1d7429b9917054a18941af407f80820bbc35d81c6808b646405a869302be5d3400a8041013e01fc3ae85370ea225642af82a52a0e11243bc86cb008a021c0d8862b2a0a0b220d8c04109660d7a022c041182231c463080f10e060bac022407f84ee01fc0d88627038d06c602086ad020631b203fc041193e11cc1fe8c8318d21b540788703008b04241aa4015860a06c405a807f022e0bd459c8015085e529c8f5809f005601144868485153e297c55481db152506c617a807f016a13b438989d1036227220b0c04117ae2a1425688df03660c54ba093b1235101fe00a804102c20e3403f4161802a0bd405a91eb013e05841828b9517122dec2258962860b0bd4015801527360a92180c2a50daa01041c68b3b29e63be217ac01506ed09de020824fa73631ea022c8df1f5e0cdcaf44015808a00bc00a8312808b0c3400ac2f5002a00ac244830b008a14c405a91eb01e2093c46f82fb2caa1b2c3e494a102c23334bbc8cb4849f005401580b5294e01148f5830109da64fc12794110b8e17cc481827712150c0617a8015005602d4a53804502c217a454942f5802a))))) (q (q (q (ReplayFast.packedGroup 6 0x12c0e58085012a187c63a98130f921f348fc934d24a62a04a108c171916237c2f494b50d96319c4a98c96812b021400a8135008a0c2c020804b039609dc64d874b0666315cc5482f1271a2a0463a88e10296325c380878f15ba19343588c80810b01141858041009604d400a81f1101a091c06e8751027231d429c813702ca0214645931911be1f34365934d25220b8c1c0924d0ef2305c43f94b5012a3d8464b4085808a005409a830b0082012c0f8880d048e04e463a853901ba1d442a4808523fe59740fb807d0b161472042c015026a0114185804101ba04dc0b28751249a0214645419583f207dc6b684250ad200141cc4137802a04d4022830b0082012c0f880dd19164c643e491f924a604dc5404139b0260ca43f787ce81bb0054022830b026a2034020804b10d2326a04ac04b002a07c4406824716060984173909a810b0104022830b002a04d46338c170212012c0f8880d048e26644ce827d01e217a463a808509f21d343a78095192e0d6c38185cf075e1b6406e81a7213642dc0ef81d903c6409483a8e132b62065444b40dd992e305c581860304c25a7a04ac0450a721d4437694cf0ef2504439c8637097649dc1504085808217a463a80f10a5a12242738109065607c41238999133a25dc40c881b103a4e3494880dd10aa1f743e88e1505c604e41c08595070a020c042871b190214fc32c839f08a621c421a823b0f760f5404a81950e0e38e209ac041026904de09b8fc082971bb40a5419780523fda0a5c5390c7a11f408f93d50a3620943a9808d24763bac4794135808a0c2c05ac1bf0095011600a8197026a076c09a8015008a065c695874b0d2a02d4c548abc816b057409a8015008a065c695874b0d2a315c9c688e1016a07d4385814b18a107d6199874b0f1e2b7432684c71a05065e0cb8135008a041c0e141c7902a066e3a58c56832f010409a8197020e517460e4197826a1a5409a814b032e2a1c867823c832f00ac3a58196829702d42ee8310826b01040cd8015008a04d40a581a3957e1d24c548baa8297066c0228015026a326c0cd8015008a04d40a584d51a51052e05a815d0bba00ac0cd8045002a04d46298749175625dc40e87d110324a4430580b504be14cc07882e31c2a595409c83810d9633a4041814b294609d40fc81a31661066e188819b026a00540e38273038e066c09a8745002a26142c641c7833604d400a81c7016a04d42ee815d0e8a0ccc0fa42778082267a110c041182d066e0208135016a19ec00a82210336322c00a80411332267429985410912237c36893190f921f343e992bd2a024a4446d82e3315a3d441f688a30e124ef20cdc4fd033508861888135044204f400a8045005606647d7419b802a291c299801502ba066c5cd8b5509ba03c440784330935088600a8135016a0c44110825f0a66011455784dd01e2126c36594a3146206641218d53222908863a2815d31a2066c18a81f5802a315c3aa938d11c25a643c58c3b0c9a131a0b5c041151104d6020804502d604d4ab08c9282d7138c97185252ff6220c94d98ad0b1e220495e88150e9214f413e82212ac20ccc9de81f516c205ac38287093029099e0fb859c846759d48de8e192331086e0d8887f237a38ccb3a41b19b7608cc52e4197a35612ac44040b5802a02d40cb86951a4601144348d2a832f011400a80b5032e06c40208c9a8363065c00a8045016a1d245d581b131522afa0d8c197008a005405a8d25175618a410d81b11a51086e0cb8045002a02d42998d2517561d2410d989081bb099c06e421b808a005405a8bab119e20540ae819b12ee314a0cbc0b5002a065c10d426580822a020cbc197016a099400a84fd157109ce523882d174d09960cb80b5002a1d14434896b148d065e00a80b5032e086e406821b11c2217a10dc041002a49a498c8c8a832f086c05a8015174a09940ae8015174a1d140cd83fd032e25da132c9851a41066e089833f0335086e1f582c283371c5c16a99770532066a0e1c041194d02d605a8695037f4d9c441926930260b020cdc159187a0dc205ac041026a02d20cbc81d07d6242209ac52526ce220c93483eb02690556377952a813f17d40cd404580820114188809f037e34d40aa85c906820a640cb4155862206fc76c80450436027c38992c5005600540e18b2f02aa2af212bc32d269d086e04f8713258a00ac0e182c902aa0b3a0e1cd350056070c4a4831511be03c436591b10e72098c9999272838749ec1c341bf8622027c01580450a92070c1a082732c9e2ce43d185b30a26145c3ac8e4b032e19cc14b8299052a50440df84bb046a5a842cf844105ca1bfc1b380c11779070e12b8311008a0a4c01580150386314459782651579070e01582af002a1d24118802b002a23bc157862904a249ec04f802b055e1c4ca088739097613bc13b965d0f4616cc40487fb0436070c2b4879906ce19cc28b967f0b3909de2e3809f1f9a533445e82770eb24c9a0e1c01521f240f417381c30d0e29ba157c015055e2d52149c311013e057414942e5871a18fa149c3431f9a1c4caed87590a36577c39f85b3052619ca0aac10502aa017c2e642cfaaaa2be2164c01514ea37fc172426585ce06ca05ac4e326ce220c934982f0582215c6464045802a02d438f8311013e0d047e690d90f321d0c3ab875904e6) (q (ReplayFast.packedGroup 6 0x61da0dbc0b5036d072e7e08f99040e399a0dbc1b7039505c638f817102ea0d1408982d6836f06dc1ec816f02ea002400c80f7002a642a0e5c1b7039509de0b9816f2b5a012a104ca3d009506de0db82770096053c0b9816f02ea03943b982c304820d841d9830b209a42c41049138861705cc0b78970858709dc0db804b029e05bc0ba80e50ee605cc96d8c3f209609fc38c967884ef09d40dbc3d10095036606c804b016a30040b1890d17f2423cae78be109ba2fac1c18087119506d62b3963a822b65a402540d980822f5201cc5092c1900960208bd28037002c3bd80250a6e13b42da40178e02668c0254011809608cc1b383848017010400b80111356012c00d801501b2002c2bd856d08de3ee40b181b7022a14d43678b630c926172008c01b0072005400880550daa1ddc4d34039803600542bf80110ada005c01c401b816a09dc0258017020e28540088a0d127e00ac2bf856d0de6002c00d81b5008a03f44b0818d27c203d49488f210a0223541098760836b005c0838011141a24fc2bf856d00731bcc8bd4017802206d40208017141a041c4d34017808206d41618017061609dc48089ad111e22048fc83953086268c0488038861706d400b804b020e00bc1858a0b002203642bd85750ada119423589cd0c8a595c2fd85550c56021c76541b5802e376429b82c32e024ca402081b48587005c1ab40ff862a1e6438f8af6802f15ec2b680170096153c200946d02fa64540fc8d35020e1914b2b853706920c4c505824706c9005e02080d90586263429c840301fe118400b42c38082265c69a80d90586100c29b92e88587268c00889a706f615d42b685fb284e26220dac0d908da06dc048946f131a265c4c48901292203c41bc40178abe030405381b68023005c0da857b0ada0044322965705860d02119c23300950b0e215837d0022595c0da857b0ada1914005801703f60c4c12c818906d60b0c92d401186fa06d406c837b0af615d42b68465036e045433884010c8610840538010880314e42a7437d836a0364200846506fa5c6c48e437d81b2100423281b701220df41598426885706d418581b5016e377a213c04104ee132c48044018802100e05a8276880306d406c857b0ada0054237971b036e04543209351014e02cc5b18070836b036469a803908e20d5c04881b511d6246cb8d8041131a26b448089ab132e1504a48874506d30dc43eb41b59a6a0d5c020840106d206d40158107038224620dac99f12020cf408293f903690da60208d3506d226b20dac9ab036a5c044c64401808234d41ab865d131226e448289c1005e4fe44df438d876a38c2197c045065d0dde1b3859c85870c4c1b082c286d715ec2b682750c920b0a008c04b0022006c00b800b2db200a42bd856d1a6a190c808434183f60c4e025800b0ada01c45de804503190b0e2bd801703f60a4a038c07100950a96209914c85270aec025407f808a4e42025c041009610c4083804100960a941c689470802011400182930682593c03f836b2d4e109a149c401008a010402582a5071a000c1bb927b008a1ce418996cd05262fa416142f1808a1bb41784401871a0a94020804b0e26045c5a090ef2bb62d543d28a46871b005420042a5854a100c0208695071a1bdc3179014854b10ac201804100961d741528ba7168210c4a36842f16a910c6215840308b910be403837688570104083804a88070114200c041071a3fca1fdcef7029a456a1f8d8a3236e050a1f6d91508b90dde015837687d7010463a43e9816a266a1efc04113410f66020895687ab010449243c181160f7c2ff430d861a3c1a1b2c36532450ebe12c83be85ab0cfc16a407980f2486a1d6d30d08fa603c35c85ed2a410e4e10590a4869f0d3c51e43859f3240441098e66824f139c09343798cb61f5a1bac3fd064e2caa1b8c5db24d266c4c3882e2827704ec444436d8e8a5324370878a824304844444369820e285a1b1c68922090a566f48ddb092a359a149c29501c60a4a090c1050fb24d340904355820e0d521afc11b06d10d6e19c9793157d0d5608d8ff285d31c0c174434986560cc4537433582fa1172197c10708b90ca600a8ff2835b110422183a5249d06a60d48329035a1622196c4db12a106a61948e0703523842194ce1d035a4102193c8c306722044a6443239802284469141f38cbe07ca18fcf8b05023e3218bc34113a10c4e01a803305290c3e96285f310f90c361468efe861715d42bd8671022909a661896eb04d10c1ebd8982b18d10c161d6819a860359b47ec42f9808a0dca17bc36100050bd68d9827885e31d44a67877d263e1ce205ac041020e02d2172d147055f0abc418426d84da0fc214bc04512b9098e969914681d31b2c0748263052d0b560ae836c859f177c1a182ab0f590b26299950082f719ec0bd4139842204e2161c0452e590b060228782856306dcb1242af85ee10aa08dc04502350ab62c385ae8553011415442ab808a1e9a150c02b0b090a6600a92b4852f01141564295808a0ac2149c045055509d6022831284e70114186423d808a3f8a11dc0452cc5080600a98ec83eb011490b41db808a37420dfc2410401065602296f4829706ec1e04139a0560c5a09bc715282d04d600a915a81bb13b418f40958bf2194a042c53923fe21fc0ca4045802a04d4022830b0082) (ReplayFast.packedGroup 6 0x34206fc5a708fa05f40c6804504ba05bc06f842b011602640688e0f1ce9037e02585a708fa05f40c680450a36145c12e816f0a9604ec09780a10afa054c30d80df059504ee23e817d0a2609742a585c1027505f628b8509007605a6021841e8277146c28b850903d64824a6d8e09014a054a097c4350752134a06fc045083200ec31a863b0d3e1a6c92a81a708264534289840b0c7a19ec05380b92b6e07ac30485bf086a1afc36386c30eb603e400780df09b2111c168831500060d2c13183fb22c645c417f8e2c81ef3a9472b82891d9d00be05a802e81b30104646402f81b20104017802b1942117407b8c9f176e37c40e640f7991a13b4097815f150603dc63b853508f6041407885330e8a0cf449c88890276320c3eb808307b6176c162412f8e8a4d6463b80f715065d3464183330dc503de3a2854106e21f5ca5640d9805e01041bf8017194100be194802b901a00ac691802f07fa14cc3a480d9027a03846929429330a002c0488cff02d23392070c02f07fa036440682cf101a00ac01783fd06460c5c69040d98056348c3a482310095002e0d1800a805f00bc406804b0056348c13a8749065607c47f4825702ba2ae2017c80d009600ac691874903e2095c3aa8ab906863492015c80d00560c540be83331a4900ae0158ab91f5e3432015c80d00560114c8a8d250aa62034025875504860ff41d78b2a805700ac40680d9005e3494877834307fa1e9455c402f805603643a58731101a012c19f823080570cd440640138022004cad485ab2d963d2a009c0130b4e06240028129240200fc008802b009607c410f40138ef6004602280e10022004c02280e10096053c07b8011002a00bc0c28235048e04ba0c2c0e10096053c0bc8f8904a20ff416d8f8c825f3f147c4824d04fe260207bc04521de0cba009c04b2cb2485c4e98b4a8023004c09780f70096053c00880e48027004c3608579025e03dc070804b029e01141488b6903f60a1a009c12f01ee0384025814f008a09e4bca801305221dcc133412f81ee01140c3818530be07fa07bcbf306c2085c070804b002a35b407b8773020e06640cb40f781ee04bc0718045242e03840258291029d04be097804501f504be022921701c2012c185814e81ef0a5c0468045242e0384025814f01ee0c2c0228297011a03dc90b804b025e053a155c08d07a10a5e017807c846b0ff4af98b2a842f011408383ec83ff012c0a7804505463944b2c98531caa08d4015820b01e6273a0d0d733034208447b29161092a45d206dcfef1f1e083c7e3407f8c320d52005c3290236002c6958abf08ba057414b8d2500fe0aac06d82d50cea1bac0ff83e1211501fe1b2804a80170c7408d8329042e11f4005815d04be0be422e400b84be012c55d8a5b122e002c03f910d000602e405690171dee383c6d4421786ea012c08d832904b2085c1df830f157218a432b8247220e175c88442178652012c1af8abd157229bc1a6835b042e233a1afc04b04b20ca40ae835f062a0c3c3a2999f06d90dd60258329061e1184434837488c3012c08d832905aa21a455c430f90d2348a0d1c0170345002e005830e833f002c0cf44578016591a184c00b06110d6600583588763002c1d840eb801603aa228c00b100510fe00585bc886b002c4e24433801613ea138c00b04e110c60059614885f002cbf1442b80163baa160c00b0581109e0058ed284a7002c129440380165d0a200c00b0ed10f66005948487a3002c9a143b3801654221cac00b27dd0df600592ee86f7002c938437980164e121bbc00b26750dae00588cc86ab002c2c1401d801600720d1c1a30652041c69541a3820e0d540ae832903450d9618a897486af1fb4713432982c60ca210bd1f9257a532410b40118ee600421a4c56f304d0d0621280c308390c7e0058528863b09f422e43138cee0a4a186c04114f50b5ec068c671902114c64a429185ae0a441458b5685233f941488f8c86170c2cc86831e86173c14783827f1dfd0b5e1868f0e859b2b3418e8b06850f0d9c0e5804a82970eec2c3814a80a34194028917680fb01f40228e51050e012c01482cc82730b5c185828102723caa185ce6b1d050b5e724820504160a0474842859b4e0b5c1408284846b08d4185912905124542185c235051e0a0489b42d7a1d63a8c10190ac859b0a1c16b9010850f038413a42859c923cd211acf7f1e9e0a0c7af407d80fa0836025814f04e904be8fe8f8480fb04bc03e804502ee47f499c8f8483b3076411a412f85ae004203ec2d7009601f40978377177904be022933918b501f630d812f00fa012c16b820d2cba1e6c1b3817913860964b5b8fd480fb04bc14391ff05ae0114025828504ea1dd43b68d6d04b207dc166800500fa0c4c185851c862764146c18d5705023602142c12f0f8e09d2097c28705ae012c1b082750eea1db41068285062635b4025812f06823c8a189c04b06c208348ff8e2315da0c4c91f4285a3fe35f46bf923e841b0a14711820d0692084c28f8e92869343ac13f90f8841b08346c54285949a0a121a0c28113f50c4e6be8d8d1a710c2eb6f84c8850f23d40228b6903ed06fe4af81bf143e156c75782871cdd0b5e43f86470096053c3b984f5008a0b5c13c9795000e56847c242d78c8e012c0a7877303e2395415c80e48587005497f40338066))) (q (ReplayFast.packedGroup 6 0x9d409c9807000a011497d80252b521dcc8fd81f7050904e60ae8621027a011497d80252b5216ac8fd813882d302d464b415db00e0014710813d008a4becad4802502d208440ae4169987e00920aecea50502395a0a9ce8f040a3b320a8ce67202208447e7414f9a7e36946e0413d827a05263b98274827b601c00281f7008a4bec6d3413b80fa09ca03fc5b300fd04be225918e80e70aec0548072825b02d460b411b84fa0bcc1664111a3e20342083c2590021039e9d2933881c30c047f340218082008464540df8a7e1d0206ac67b0082035206bc04105ad0356bae845518e1033e0258d6d0051033601a8943031900960228015016a0834012409b87a62c5c31082688027456485f820521fd001e05a82730016004c3a8800712de012c7c980e1048e013e006900b2219004e003800f12de001c009804f02a205342e5800d015e02940384013800e002c4b7801301c1013e04c8677009e020605380b300e1013e04e816f05560f44b00804300e202dc18f4013856a088403c832b12ea012a005c007016a046c005801308ca02841ed82b32c164cb426783a5035a19c4040860f0c2a04ec28581532412108402580bf1289004e00580070ce9002e005896f000e00bc02080b51936004c08d91788027193432a826b1901003e2d392228017003c005804f01360114728400b827a002a007c13d001e002e29c800a801f001c007801302ba013c1b9804b029e02d418e404f827a002a009c259015202dc90080130842107c2d383dd0c85003e0b7815d027a0714040800f022210ac2288035019a0964009800a801f05741948159001e00ec01a82f70199003e0ae81c50102054c007851b0a32142c0b7804f04b210c40668413019e0be40c640cf827a16ac9d2800b820e002a027c04b2402004c0c482750b4e0d044a2400f8a32142c097800f00c64804b6585a70839003e28c850b01aa033c12c91e324021072003c04b000e11f4007863d009e035c06f80d081af003c06b930d08fa18f4003804f01ce0434aa3838101060a64ad3949500a9035e23e800f0c7a001c02780e7021a05bc1e0842b01ae02e429c9039083a00e41ee812d0f026124022818d0ace168433c8350825b013c0b792fb085e178c0cb8350821b14e4900818903ea00e4baa404f8a7218f423e825d2402108401c978703ea1e02007c47d001e0974900804f021a40d48f18828821b003c12f800706220974900847d301e1e1c35480cf0792057c02080b51606319c02f8356809f003c12e920108fa05bc088810d063e44ac3c39659007e01147a5400f800e11f40b7800f02ba071406980d5009e035e23e800701ce05bc06b8153240244ac414400f816a010423e800706220524007965d025a597405a8041039216fc85480d501a2057c0418c9b060a559a096cc990392057c2df90a901a90206045812d0101013e027845081af11f4069808b01ad05260038149011609d40fb8388829311f400380d12d9a1ada073c03b006a034206bc1c50a8d003e0b7800701ae022c0468427001e07dc1888388801f035c007816f011a109c045866103f60c444a2400f811a022c003847d02de152c2d3841b2256102c073866504aa09c41bb84910276147400781490a8d039e0b7912b085611f4073816908061ada0b4c00708fa05bc09d800f00c6016ca65854681cf11f40ea86b681af001c23e80d101ae21fc06fd80f240201a490440d788fa001c069815d0622034401a80712256074c18881c8800f026406f804b0252001c29c80d702ba0c44059841b0595035e04c80df009604a4003841b0b4e11f4073825d01ae00d40c680450595039e00380df082a106c2d3853508fa061cb65804501ae3f6c35480e681bf001c29c827501be029c059980f00e248049048b631125037e003847d01be105c900920904ba601206fc47d000e14e40258275084202a435a8b630c0901e602080b51931001e03c80df000e44ac23e9201031210842d080a90d71037e03c8099013a11f40b7801d08a2010c01a84212cb2011406f825f0d5202cc9bf80e780820f2405a91631fda3ef463340df88fa01e40b7809d08a2026400e804300961084b2c8045013204a416540798132027423e816f01be01e400e8043063d01e606f825d08fa039c35985a100f2001c0c64079813a026406f818102de0074095854b092601e412e804b008a01c4053860481cf05f406f825d0142026404e847d02de05a40c28045030606045b1801d00e202940cb867906aa0de41bb986d04de039c36441978bc65eaa0c2c0df04ba0eb20bec0df0d2d05a604c809d0c2e185409d40df84ba026404e816f0c7a037c2fa8169030200740c2873882d3026402581290c7a11f40b440df8132012c094863d04ba11f406f8169ac26568401a816881bf037c0be8419014e56dcac684f082fb0264022804b0252065a073c2a7053a039a06fc099009604a42d3809d08fa037c09d840b02fa00d40c68045032f09741654185854e45cc073417d813a037c04c804b0c6a07ec23e825d0c7a05f409d840b02d105f604c804b0c6a07ec23e825d0c7a106c0b4c0d702ba0c44165413b8a9641fc097c16f003a11440b440df84ba18d42d3816f0a2e037c99695b70bee2b841d183770cf262f206fc47d02fa145c12e816f01be1a6cb6685e30afa04bc215808b0132) (q (ReplayFast.packedGroup 6 0x4413a40f7816a064206ec041191d00fe8de80f704820844101917721c2009409c91a502a600fc70580dc82a708448bb8045048204e48d28025040643840c6856b31e244e4141915281ef46f412081531d7e011401281391d9e03dc0c6856b31e23a941418eb081ef009401f8e0b01ed06560208c7881eb01fc5ec801519221bdcba080f501f63da20c9c3331949047609c811c831337946db820f1b2505f6229900482e705bc0b9820882c701042814161867a064a0a3c7170d3104de5808afb16122bf4b7381ae822f13bc39b976706f9043601d810c820302d458140dda2720a247c040cf8772227c3d9882a819b02fc2b04095890a1ae203fc32909da033497b8095087601fc3898015019e057cba691e90a12533439f87e7128a012a067c4ed019a4bdc04a843b00fe52840678713002a0374080846f0ab2141c28494cd0cda19ac1be8347034645cc08b811da5f601c208bc1a30fca35b45b180d10882133c340410181ba0c5427680cd25ee025421d807f2942033c00a8549023a142428987430eb2045c8f48559322e0df4060813700e204040f781472c2205020a3c1610619047602084ed019a4bdc04a843b00fe52843658015299a0af40da86fb023a0c345418a7d05421aec0b083d3089e03c426e95a309023ddc04182a702f9047606e831509da4bdca5086cb028e0474163836e828f03340a380d8823b010406e831511121f6c47e885530d103760678400812b13b497b80cd0e2600543a8853701ba533ca5e976a80ff13b497b80cd00fe10ec95180cb2e3501fe00a86f1019a01fc9a88163018a047404a8260823b1c4c03f84ed25ee156428494cd26a202fc0628163019a005439f85bb0716012c14986770b5259f402085031eca0474715407f819a1c4c27680150186032c240846f23d21424a6682bd036a1cfc2dd807f07160a4a09dc855086d03ce30c860f0411033e06684ed002a05bc0b981b7019e4724cde843b0526082405f95d6819f06dc0b9816f019a13b400a99bd019e09dc10482a50875033e00a84ed019a06dccde80cf0082261c07983df02e605bc004856f25ee10ec1cb85930526264c31384590706030c8c640f3808226a2067c5770e26096437440cd819a13b40cd8394819b00543ff81c880b70cf40c44029819a02fc066804b01e6378c02d8028819b033490480f3019e1444282842506de033490484a281e703cc6e740fd83be0982079c025057208f46e28d67051e37a2067cdcf019e03cc11e80cd24120a52079c0cf0572373a067c493019e03cc066920901fa14141768513019e1dfc8b940fd819e011487140f3807e0a6c07e40cf9bc6033c07981d1240e367c6e7802500964a64151820b047d03ce24980f3007e04ec02280fc827704ec07984c3098a0b4c2888505019a482406784251b2e36e46de95a9056e350c6e48dcd1a660fe41418c2117760ee40ca8dca827703cc2888505019a48240678425047607748ca96cd034103ce06780f30476077409d85ab2d9503ce06785110a0a03349048425098613141698805008a0094cbf81fd01e635720fec2dd03fa03cc06692091ac2358c69883f9077230820fec0f31a6d033e830803b019a48240678dd7300e08aa02dc03b02de481c03a81fd296615a4805805a819f02fc067422b819a482417697a5100904ee28280cd24121444212813a819b033410fcdcf008a4c320dcc2eb1839068626184b70e7a37246e68dbd1b96350c6cb83f90e5206e458c41958b420652066c22b019904ee14a836f1bc6350c1fc8dc8819b130c25b8231046a424c09d803500965524ad080cd029e00940d08054829f053c12682431a6e0a3c6a5413b9b9e12dc26083cb043e23742fb813a849b053c6b2828f1bc1090e3108211029e356c1478db2847f34dc6a582891a7908d626084b7046a65fc1e54235898212dc0c580c9078908c626084b704620f2c2d095208463130425b818b20d5087e23b821e845701146e7421f898212dc1e396cd0789085e0028128841b00a4bc4405b898a1304249805a840b10f472041ff8b4652f20fbc0511ada64ba03bc0150a6e01da0fac59b0d6d07ae8ff861b247d075609480052b4107361b48888839301040e480250b6d07260e4825f009600940e68e51128a584c16541cd84be012c01288a904be0094104817d018201d4b0f41c9804a3fca0e2d59b27be0ffa0ccc2df0a2e19a4238987f047e10e40cc41c189064aca0d9d4cf282216ec335837a834707e410441278212049a0cfc4530df901fe0b9807e83370aa40db412388a6048a029c69f00a506660cf8456832b0e1c0ca41978596012a097c383025d064e04b83f08313064c0a1417d9ce2012a00bc17d002e14d4a37817d008223ac14c86cd0e8a012c0c48a852e9a32140cd8333102e5a620c4c8eb02fa070402a417d808205f429a88eb032e0624a378ca4832f05f429a829928de070a0c4c8eb0d05061e6378c6d18d64b0c63241858082318a0bfc04118d5016e02d801c82fb0a6429a937924fa12f4a37937f002a012c02088eb00aa05f49cd8a87286e2f6407889a90a5a12fc46f8faf036608ac365831525a630743ce817f04da0ec43d185c5325d05f6475804100aa14d49bf946f23d60a643668c85150a14cc078809709c9057628398548237046c25c413d888a110c25d954a8273) (ReplayFast.packedGroup 6 0x3ee00180ef00822c243a280fb002e14d423d88230abe057c4b58a2a81f7000c0208b0901de2bf407d813726a2000c0208b0116121d14b73833b2e9a2bfc2448533048a216c70a4137800601045808b0901de1d143c2854102be28ac11a81cc81f7000c0778041090211bc2428afb15fe637c41140ef80060bb4077804116160bc4411807f160e0c1c301800315f62bf422c807f160e2c048f683831612080415c86cb23160ef42378afe81df000c1ea8041161603bc16082f115f60bb457e91eb15fe112c03f8137009503be001804105e22bec1768afd161647ac57f844b00fe2c1c5728485159a03bc07d8f5a85e3000c02082f107de2c22178c00300822c2c03f8b0727362c02176d1c9000601045858003008201fc5838017060e180c10742758d4e0b6a12fc27504be0edc1484079800601e211ec00304790b6e14a8045076e052216bc69f10fe082a13fc00305b509f60e480fb01de09fa130c9530cca19841be41f5800609820dbc003016a0faa0bac0bf04f9054e05f80e28153054c82380a882df000c020986681af000c06b401980060d2a004c00302ea002400c816f036e07d4376835c838b000c64582d70c4203c40e28087810e012a172c34700070ca400142df83de02760e9809d0361073e43f82c4801f003c0e7406d801e01b216dc00f22490816007820485af003cb8c4173801e05ca16ac00f2d010b4e00787f485a3003c3f4419d801e0672167c00f0de9004e0078012859b003c189401b801e006a131c00f04c50b2e007872480b3003c02c42c7801e0f0a162c00f05950b0e007843e80e3003c03842bd801e13ca15dc00f30d90ae60078dfc856f003cb4241a3801e068a159c00f2aed065e00781968557003c73e42a9801e4062153c00f1b0d0a960078d448547003c6a1429f801e3ada14dc00f20bd0a660078eb2852f003c7774295801e458a149c00f21810a460079100851f003c3c0428d801e1dfa145c00f22d10a260078eba850f003c77a4285801e3612141c00f204d0a06007905a8413003c104427f801e3daa13ec00f1ae109e6007910484ef003c89f4275801e440a139c00f1d6909c60078e6084df003c76f4269801e3e7a133c00f1f8d097e0078e1684b7003c7784259801e3b7212bc00f1dd909560078e4084a7003c8644251801e42fa126c00f1dc508fe00790b28423003c75f420f801e45c20fbc00f1ded060e108819a813b083c0cd404f801e451a001c00f047e012c00189451ada0272001c23f009e003c025802d0176000a027c00f03ee39441208d6b0306096c02741f7801e08fc0fb804a8487003c1c4423f90fe08c211ec0b518cd072e0b281ca8477010405a8c80846b3654b594233801e3faa118c139009508ae007897e830306044ac4219801e456a105c00f3319080e007917883ff003c86641fd80822982006c00f001907d602089a483df003c454412b801e04aa0f3c041065604b20f2c00f013a170c4a241d3801e44320dfc517293506d6007908c8363003c83241af801e0b920d0c3b707ea5a74c80419b801e45da0c6c75124f60b0a0c5c6470c9212140fa4181801e573c29b82c3272a07fcbb5414f801e373a0a4c00f22d504e600796508237003c7f64107801e37d2073c00f12890396007877a81c7003c7f940e1801e07da06dc00f325d020600780da80a3003c4ee4045801e38b201fc00f00a100b600785d8804b0274007c04b001e09ca008c0cb0dfd003e0078011008a00b413a400f804a0114007803f010202e491480e0810300fc007802501725a2201fc0e5001f003c0408011008a3a3c75880e7047600d40c58e9d043239fc0e997710e72046a007c08100220114012804b001e3ac401f8e7b051a0a2c13f8ecf1cae37dc07191fc807f00fc007c00f01cb012c0229613002201f605c86fe801f003c008804b00fa0d9c37f400f829200947c2800f01c901f60088c0d00fa3062040c0810106039e008804b036203140e54081810600fe11d803500960114ad0803e80fb00446068719136d00fe008803f223e0e4c74e4077816a00aa008c04b002209cc0838274802309cc43f80111ada04e411940119ada01dc02281b7004a47fc13a80110a1a0204a51873901f601f42f885e7029e0f6203bc275008a07e4a39861b1ca2581c01288f5008a039c0df4015802a21fc03b41538b4602a2095c87f12fd03ce29a855e802b0054b2840a98c26190a04ec03f221902669e385112e51020628588ec80f7110421c83b280e701cc71783bb22f901ce1db838c80db01b4346836280db4594345910280cb5314957920880c707ec33b95bc803b0c642fe400f808a48a2003c04500c605bc0c18181084e0bc4b2e8007001e053400e400f82de09c41e8800f0101018e02580452cba018c03f8065017625fa032c25d0019018e178804501e601cc1a7866f275e4c9c1a4825320f6079c0318065014201b2039c5f50cca49541ac4007809605bc0c08427008a5974003807302de074403683e5059501b6036834502260daa039d65d008a0a7a00ec07300fe152c04e809916c6536405080a902de0604003801d07a20bc4249812b0f2601ea054c0450152079405281968153011412e80a9036a0bc4911829280e705c44f18345293e044c1e8827508660f3cb0085cb02b20284362907b04f20604039804a8023)))) (q (q (ReplayFast.packedGroup 6 0x121423d800706fe026c0c78ca48163000c03380c7012e037422480f30cb20dfc242848308fa02c400d809b0a4e137cc3a811881e7000c03380c7012e037422480f30162121423d837f028a026a079c5272a6204fc25384b12a6a154206ec00302d2000c03380f32dba03740638537025e2a140af945f32120dfc33a83d7003504be001806701e65b7465280c7022b025c0b0827b0a7613fc3ed84af027503ce00180dd00ce031c3a881410a6e4a9c2af9917097a057c00d804f150a0e7c1bf84532fbd037600180f302821b3403380c701ba04bc652874502c22a140af896f0abe045404d412f800605043499287150904560018067018e50d43a48ca503261b8a079c00302820454542815f01e6000c3668c1b02820454542815f01ba026caeb812e822b000c3668c1b022a03720a0c00302d104be0018067018e006c0d2837f009e65ec6524067825e11bc0338148826311bc29a83db2746453425d84410122029ca48841f064a1f5a097c0030162019c0a689671509048e00180691aaa03bc157941480cf000c0a68a8500ce006c06e8331111204843eb83b70245019e001814d150a04bc1bf80670162116c04d813108bd010e02180ad2e61019e00184eb029a2a1406e806725d214d4b98805d0d0d019e001844901ba13ac0a68a85025e0dfc1d0806728ca0f1c2e38381071e026c08280f109ba0b8c465885b10c20fdc8fc88ad292205041139570808713ac1d08067078e010c01e838f07220f8c283853729d65a2c166414d80065d340b4412f800604bc05891eb194a0cf499486cd0e8a005c04d8543039a0372097c12f0ca204c604884ca825f000ca288ca48247176c1714103a2fe006a075c00726f2142492640c78006010464240b180060d4a04dc0030329024e00680e3018e0522027c003002e01fc003801b00aa013c17d8a7a809f000c00b807f05f631e42c9943703920b04127400980061c9a003c003001201040428007009e3072003c003003601640048041010a327c0498c7b000e01fc65197dd117e213cba681310d59024e4b78006810b000c003807f00b20004042837f0a66276c46c98910095021603f807ba736000202cc041000e01fc00d91eb00b2000c02a807b2736321203dc003002e0154031939b18f1018e225848502910166001800723d6005c0208009003631ec356839f089632447be80f1107a026c02f8102809f1a4c003c0410006001c077804f003603dc0bf4007800e0974031805903ee05340714063809e074c1638229044607fc101882f03690166001804f03ce0862027c0070012044c0b883450202016435e8063009e01ea031c71f068a044c31180ef0e3e0d140898093010a06a43df8063032e029405c8158810b024c003817102020214b9e85b931b6068a042c09301de021413c829b037a09da049c085000e05c408085df01265cf405885b90b420d52049c0ef0036383cbcf4085803600240038171020201642e385d501de01ee12e8171293e040403d829d04c501ee16f804a80b3000c0208168809f09b407540078082002403c8077000e000c027805900ee006c07785d300f603dc0da888b2d865b446a8407b81de090403b8113068a21cc2ef831b02b619346ce80cb0a32582c0918184809f01dc042800900f201dc003c007009e01ea042c0ef0496074a03dc0590012000c0cd81fd009607c443f866f047e0b74096834505ea527a003c00900f201dc003819b009f18a4025400780b2002402780070e2601dc0aa82030c2219641358184809f000c0b482b5009e0bac09640598142024400480790e9201dc00d8185033e214494d988f009500260048041030e1c8c02c8181003601dc2e7807b009602140f890dc80f7000c15c9191016a1be202cc75105665f82004c0030ea201040c08169299a061c3268093025e002403b80a100961d44a66866b0cda0dec16582c312ca0164322824703e201ec2d390a5018608aa097c003030a01dc00d82b9036e121c10a812f191506063a8815f0301061ea2f80b500060aec15c80410df20a520c2c003047505fe02f81b51aaa0112087d1ff0485006e020801a820309f41a2857281270214118401b80063194001810f18c208f40c28a792e9a04040af801b18da14cc078817f18de1d14199818731a6024c634417f800612240878c61047a061453c974d02020f4c29f801b18da01fc0bf92f90592216a0c2c003250e319208ac0f10a66554a087c003003631b408781150b0105f630e82e2821f25bc11e401b800608f42a6801b18ca237c365820108b9006e0018c65000608f44c3810f003631aa087c003021e4a1c2c0410f800614b411e945f2e9a25bc634810118c20c0c6378693021e080200dc6ed003504de33a8202821f1b2cc598c0e8207097407741018006061207dc003037103be02080ee81d31f0441f80e932a103be00181010006010407d853701de043c5158103160a12149649579160d040e0018041026e2bf407d853702fa2c1cb8d991708de2c0457d810315fd05f600180ef0082043cac28a2a821f000c020813715fa03ec29b80ef1be2517cba69909160e208c57f8afb060e1c04274844f021d04de00180fb0a6e010400b847b10465c6c583813714565d340af990915fe2bec301830702f904de00180ef008203ec23d971b160e1c0400b95831045) (q (ReplayFast.packedGroup 6 0x306047864701a202be3fe800c811f0e6c028801f01b25314115407581aa07f4227806d80820572028c051015e490c1184051833602bc03a8051018201ac036808f011a0fcc03a80c105b6006a060c05100ea066c00691c909d64a9c0b1405180ea02bc047805105b60b7c00d80ab2b6e374a03ac07508fa023e05782df1d3e039a03ac0af0182041c08d817701f2023c03a820c820f02bc01d8080815f02bc01240d18a6e0032057c2c5022202bc006847b1dc2086a057c12b01a2120c083801b05be482c05740d181a22d8c35b412fb22e0032095c59b0c2647c406886a70c8a046e23d800c822f14e48f0828e820f103c3538475059e006a07ac479020d03861078045037606d206cc21730c5035e1d582cf003e482a066c25b07720a5a05dc0b301c502be13a82ce81570f2410a4043b22e12048e484eb0006010a054c06b003602ec05780c9018a012c0f1811b03960e1411985cf23fe035c0338441035a1c4c25d81b30151029e0208168814701ac05180a500f201ac05180a50e3e508449b80e101b20572052c003009e4ca40f540a380d6028c0529329009d029603580a328420aec05280a704021384bba80cd1105029e03580a3057650840528097292203343eb40a5830e029c0bf40a381461a4c03c40a380d6029419880ab0282005c05140ab814a1c8c1f380ab009e03d402a8565228a03ba055c531029a138405540e18e3e01ac0708189126e0502070c06b002e0aec051c0a30299036629384e1290203369349813009502aebba88811106213c2268097305a3deca60842c8147028c053c54d03cd028e03582bb014a600444185db25f204ba038c00700d601c4020806b31fa031c13e81af013717cc4a9871309de4cdc13086ef022e15c41844071ab6e01a42fb825d009607b402894c480d700bc03b807f039a03640c6939b03e101360208174806f54fc4338113068a22540ad8b630166029c0cb402980820602009d65d002600a201ac04102e100a624293512bae00a435a86af04ba1efcb9e81fa8053575c9ca80170c2604a40c5825d0f7d004eb2e8012804704540f24013818a121443f86b4801f028c01140038096000c01b80e0800711b401a8003006e003c0558070801f00a428380350026006c00b94c508da0134059800f0885013601a80130036005ca62846d0136003e351800e806b00a4283846d009a11041d38034809b013401ac035002600dc236806b03c2077435c40138006005c01494c50a0e00dc23683a109d6529423483c50d4604aa001c01700761b3c01480171d3e141c236844109760334ba6803723d60064001801300950856007801a8007000cb5541cb8006072a0d7c003035d0076001801c81fb000c07e40f5800603d207bc00301ed0086001802082c7000c0b1412d800604b20e1c0030385082e001830c8403000c13240d98006036206ac00301a907fe00196a881ff000c07f41fd80060faa04fc003013d07e6001822082d7000c0b541f180061a720f5c0030d59079e001956483cb000c17741d380063df20bdc00302f5015e0018056839b000c1bf41bd80061c320c8c003032106e60018af68363000c7d341a980062c0a0d2c00311fd068e001899a82cb000c0b2419f8006307a0cac0031839064e0018c7c8313000c6384187800629ea0c2c003182106060018c7682ff000c63a4179800631fa0bac003190505c60018c8882d3000c53e41618006304a0aec003190105660018c9282ab000c60a414f8006322a0a6c0031931052e0018c908283000c63d413f80062f4a09ec003150104ee0018a64825f000c53f40a580062a1a039c003193500a6052846d002e04bc9bc801b241600a405d800e8053005c09793792416006c01480a508da00dc8f58545009607ac16a855f00065d34062834b2d5601ca097c0a508da00dc35c40a58006029400b93792416006c2d0846d259247acba686630c0209740f080d11d3e0d2cb55825f04a2087412b40a588da00dc05286a30abe029c095cb6300e102962368037014a1ad2090c49303d50296059855e806f11b401b869b013604f4056846d006e1a6c233801b002e5fb416d403788da005c01b929f00365fb4007409b8ac2157c25d8fb4806f029423680370b4e012c04d813d015e1ada04dc69f03dd00de00b956d006e026c062887f032d047e19e812081bb1c0436a852b0e8a1d7ca22409b88da026c00d40a588da029405c856102ba157a028c0510c6a106400f81f90589014600f80250822007c0f286b4803f054c028801f0a1e1454285812e80a3106431a869f03f2014490081d1041501460fc822a803f007c028812b003e103c06e8051241217dc08f81d105ad047e35b965d0589007e08f930d003e0144206821f03b604be0f5802c803f014408f85ad01ba19ec01281d103be402c10881b5008a083c0cd8149003e052a08fc051007d037623e80dd24020144077811f03b600fc0a78406823f07240bc81b081bb4804028822b00a221fc4124051882e106406e811f025e480409d80bf23c2014209dd1e1041104be20c8417023e037412e91e101cd03ce131806681bb106406e821f01c1037620c8409082e14740ed930d02ea0622063c00307d102c600180b51935026e8069009076a400a033c04100cd010e02191ca80cf000c03380c701ba02c454281690902) (ReplayFast.packedGroup 6 0x64417480670086533c38e90830cd619b41bd82cb1f5202cc06580512129014e01c804902160cdc010804102fe5ecc03681e715b6019c3ec9487269a006c2739325027e014c01198f7029d014e02081c480870084020817f009200e456d80430fad008601c8049066e0f9c7d780208093080401c804902ca01040d2804b0cf6091c133800500d20774054404981de234407882a080874a6cae68022807700e401d816b04026584202403b8072545c19b8041281601ca01cc039004b009402540398082008c01c812d02be5d340b080430076573c0c24043808200e4096974d02c2057c01192af01da061201dc04100360214c6f819e807300ec0dc80150046010444487df11d21c3c0cf807f007100ee01180670372005402088890fae176c97c81548073502c0fc4031811e00ba012c031004a02e4002402580a6004401280390022039a01cc03b00c2022c021403180621bfc01880590072004474f8080807359c401c80110062016404e808b022e56a424740398062004401c809d00b2022c0b980bd021a10c437f81db0076048201cc05900220234018808b0072018c08b403980b200c4008803b04120474986828f009200e2031d549010100c602c8031011602ba018c059000a00c499f813880b300440a8801110fe6102029c011039d010e8f0828c8077004401d853900a65314021805900c601d400d8079076a0a640c1829080f309e40c1829e80eb14e4021803b00b20014283853700c6054405684492e5201d435c806a80c700ec29c806180a6001474f807c80b3014cb6680048077014c3b88539008600ec00882c51dc200f4033806100220b1422481108077014c2d387710a72010c29b850700761b3c02c803d00ce0014030d6cd04c50166224806b297a110c03a4051ae520142029c01105bd014600d816f08b207f2021c14900860324002404380860144041802480a3052402180830a721dc400280510f0e169cb6682c52d963b84a5180f280a3032410d4049817a0012021c211000a02f40a4402380f2008c0f5974d03ca010c0e1874b00a225ac0f8402380a207c402181c30082008c0c78140804701440f880430386195402488a50045014600181eb00a2010400b814100c6006a028c16d0093010402181c300ce1c0405a814d009200bc00181eb00a214ec0f240518082010c0e180b5029a0124017800303d6005c0a0815f029603c46f5801b3212014418a833925ae0652028c0430386010405a814d009200bc00b81410296000c17081ea8093010c33d8041016a053403381c30cae56140f2815f2e9a6112021c04300f1011e05180668087010402180470282001c0f281d3008205f40a540478086001c0f28041020a013c0f8801b029604c4a7d81ea80874724028848109d601fc03380410282010cba6869303d606540a5853f089e1964381810909d21224091804700920e041ce82e32bba176c2e388c11025010e020814103ca0144aeb8043028a07aa028c07f00ce010403580a3002e63f40a080fb03ca052c0438132809314fc19084b4808f0f241e385c7073a2112022c0590cd206fc0b3403f89ba0494a1c403d809600f401f86ed00220b7c97d8024807b00fc376804b007a004416f81d5058900f6025803d002207ba01fc0e50096004416f803d058a21fc072403dac26551c8f1402d802209f413081c0804f09f404d8006803f1e4400d4015808204ea008c04b000a03140714005800a054c0284005802200fc0138259007a0a0c0f48011000a009c016801f0156166c14282a7002a0764028402d802200f4016804700a1009e013803d90fe007a013c01500a200f40168045007e00441028207000a0a4c2cc802700a2068415b804781963ffa01fc01f00a247c4016801101663ffa016c051005a09540598270805b01440168045000a0a6400f801500a202ac13983b70036166c04882a3054a07d40ec85f90556014c11b8288803f005402280050022009c028819b003e00fc05589bb057e0edc41087b5016e01241698047007a0182024d23903ea0aac0d3804900c102de0cd82bf10421ed41db8213016e0b4c91c81f50552069c41540b78b2200f40d0403f80220304028402d819609c200fc29904260a0200ac011007e001400f80508023001402880150022007e35586a90155004602880450022005400f80fd000a0144055802d016e0332016c5a7003602dc23b826f2b5e1e24126822f050d007e00a85a700220014028801f017602ac065802d003611dc3c48269046e08b412940bb81fa014200fc87f002b007c00a800c807b069c0fa4015800a0054055803d00cb120400d403d802a00b600280ab00a2032c07a401f800a005405580510d4a066c008804501c2035c14a820f042206d410180cf05590056016801100a216840ef8157036a080c11b80bb03ed00460289207002a004402880052a1a02aa00ac05103a200140fa950d0d5602aa002c00500a2005400f825d2402019401e933f01b50196028801504ba4804002803e802b0014028806b002a00f406180bf001a0194068859f16ca102412440d183360af42e1819d0d120b4200ac005007e00140cd801502c600348e492088183032c1c24015802a0032047c04102f500162d2808f07320014057c1290461023e04780af081e191c068812e815f023c0608415015d))) (q (ReplayFast.packedGroup 6 0x2f0c470837102f1001e00580090002010400b8175001a001c0108034801b4724004400bae9a00260128041000a000405a806d0016003400780b100ce008c03b865723aa1d1400488e0801f044c007400d8082002c03b8001016a01b40068011004202c2008c46b000d003e00383450c1900360058077001e000405a806d290e012c434800c801f001438b800b00ee000405a806d022603bc05080990036001c00685d30cae083c40082028017008c00080b500da0014022831d039200740059269271a4a6c074400b816a00040368005008a007402080b111c22f0c32680a10afa00440874009a536010405a814f00ce01bc0114001801201ac00584550002024a005c00b00ce0004020800900d619642148005026e00dc0f3813c801700240358659085204dc004800b000a152c214800709de009a005c00104fd00260008009016a09fc002804103460404033800b00464e6c0a7400b8cf601043ae803d008d002605a8001008201cc0048001008201cc00880250046012c3a2800b038e233a004c01f0279000600080150036112c1cf800f004a004c014802300ce0f4c2428011005a024404b800902be034c04181ab00a90026214804102d6015c0048701295100b6000844b001e0094009802300ce010408c81f310a2176c77c8158802b00040078025002600a4a5d80230a9a0c740e4806707ce057c2b2805501de1b540168009002900b60b582fd276900a60118067085200bc0188675089e199c032919a802700143498012804f044c38f953f249a1424289851b2479004e0128023001e019c00080410026006c027866700d5004e0128023001e019c00083d30a62001401399170026142407f97cb028619343a480de804f0094011800f00ce025c009d39b0541003e000800f089e004c240801b0cb2537c29883d310a22124024401380fe003c32c84290cf619d4000844f0515003e002871700fe13b40008041005e66cc5c2801b2af61cfc36585c7077a0a840ac809700b50006000800f002600bc214804102f619d423d91c92336114c00d401380fe019c0128023001e01ea000c00f000a00a400080230a6e004ca10820b322e040a000c00f00520104000806700fe064c010c869009500069cd800f0e460002009c00f005219642148136801f005c012802300221214002804106de003c04a86b70c421934009804f032603740a380668027005c1b7802500460014c8c820b012e52443eb85db170a004a007c01706de009401185c7001e6464105809729221f5c2f985db00274be4033400f802e0dbc0128023000a010400d804f0326003c0338ba1336603bc105805f023d00360208007016100263a28012800b009c006800500120104035807128be067c0108022804f002400280b5001a01040968077018e02c40128023004e019c973814e804f001c01d80268013004c002804100121e14008812d06721d14a6488e12536012c005c5332b721d940db862100160272004c00d0f0a00bc00280090057517c0114009808200240068785005e000c0b08339002e06243a294c911c24a6cadc804a804366cc03392e700a900260068785005e001405a800903f2517c01187453366019c02a80158112248a004c009002700940114009801a1e140178005016a1d1419c865f0e161e344719353118603bc47085db008200242fa99b3029e122426e80f105c652ac1c0839d00260e7c0db801b08ea148a009c65f186256dc00d400980ce0154175832c800b00340208005001201fc276802f002e000ca1985370046004c00a816b00ae082c05382a106561d1419382d909121374a5580ef044a006a009c0410026067c0b0801f8cbe0452009c041066e4d24c7b81588013001400680090046003402080130056068c0fc813d26924a9456d807303921f6404f934d0352026c093801a8027008c0069367110a4d3403580130372502a009c4e30a66010400a81a5275a477c0b581c90332027c01680a7003e03ba004c03d00d5001601280670012079c00a820126ce22149a6848d00ba0012004c02300ce002400a92e7054100260338009001a01ac0098005800a012a009c0110172004c0cb400d80420b9401081b9026a0032010c00d323200344b7974d02be00e4020801b000e05ec01080672546008c01984230326467c0ac4033804600e401a840511c24a6c01f4021801a5d344b7801b000e010401c80210b9e22fc40940218e4605ec42792bd080a06c4a6f8170801b00340198039118e492403380b5008252d40a7400d8066019c02885d101de008402180070cf60032028c03300ce204c01c400d80d20032019c033008700e402080b1080a238494d804101620094011803f869a012a019c021016a0104019806d0cb2001c0a7803f089211dc0db804300d217e4028849d073a231442885db1c2a1b2c0eb405187a614b41c082e310c2212c024c2390095010e010804101ee01448a78006807f008405a8041029e03c429680390212001c02181a901ee0b9c024803f00a35b440da403f89de0f341e2805d070200fa024c04101ee22e40da40438042001c01dc5f9229d00ce00384ef0e2602d402080c7014211ac1d094872f72026407b96c3056200cc0a780f11e51008601c8049066e502c010803900920cdc085803b0cf601040d1817f2f6601b402981a9037a) (q (ReplayFast.packedGroup 2 0x7fc10c40018002010403f8067000e000c02680a5273605e2001c007000601aa003c07f00ce0094011867b00f50016000800b0012001c026802b0002002c0028009000e0134075803506660104cd98067115605e2003c0010082002c0048005000e1a4c0b8400780020104005800703121504199874b0cae) (ReplayFast.packedGroup 0 0x4002827e8003000400280190082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40184 : (runProg 6 (evenMask 217) (s40184,get4 s40184 0) p40184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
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
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40184 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3560,(R Z7380 u16 16),(R u1 Z18 1)⟩,⟨Z1096,(R Z4687 u106 106),Z1096,Z1096⟩,⟨Z1967,Z5643,Z1967,Z1967⟩,⟨Z2678,Z6785,Z2678,Z2678⟩⟩,⟨⟨Z244,Z3758,Z7507,Z244⟩,⟨Z1310,Z5272,Z1310,Z1310⟩,⟨(R u72 Z2093 72),Z5769,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2844,Z6959,Z2844,Z2844⟩⟩,⟨⟨Z512,Z4216,(R Z7653 u30 30),Z512⟩,⟨(R u29 Z1477 29),(R Z5376 u106 106),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5844,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u43 Z3005 43),(R Z7175 u16 16),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z923,Z4504,Z7812,Z923⟩,⟨Z1731,(R Z5481 u86 86),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z6306,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3209,(R (R Z7289 u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7411,(R u1 Z37 1)⟩,⟨(R u23 Z1153 23),Z4728,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1992,Z5672,Z1992,Z1992⟩,⟨Z2734,(R Z6843 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u72 Z335 72),Z3803,Z7574,(R u72 Z335 72)⟩,⟨Z1350,Z5290,Z1350,Z1350⟩,⟨(R u43 Z2211 43),Z5785,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2872,Z6984,Z2872,Z2872⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4248,(R (R Z7686 u64 64) u128 128),(R (R u12 Z587 12) u16 16)⟩,⟨Z1578,Z5400,Z1578,Z1578⟩,⟨(R u45 Z2330 45),Z5863,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3045 107),Z7200,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z985 u87 87),Z4574,(R (R Z7848 u64 64) u128 128),(R Z985 u87 87)⟩,⟨(R u107 Z1815 107),(R (R Z5497 u86 86) u106 106),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R (R Z6448 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3317,(R Z7312 u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3654,(R (R Z7433 u64 64) u128 128),(R u65 Z70 65)⟩,⟨Z1201,(R Z5214 u86 86),Z1201,Z1201⟩,⟨Z2044,Z5692,Z2044,Z2044⟩,⟨Z2781,(R Z6892 u30 30),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z394 72),Z3859,(R Z7598 u30 30),(R u72 Z394 72)⟩,⟨Z1385,Z5307,Z1385,Z1385⟩,⟨(R u107 Z2232 107),(R Z5805 u106 106),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u113 Z2928 113),Z7009,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4346 u86 86) u106 106),(R (R Z7737 u30 30) u92 92),(R (R Z747 u13 13) u16 16)⟩,⟨Z1605,(R Z5438 u86 86),Z1605,Z1605⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6064 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3104 u92 92) u128 128),Z7230,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z1002,Z4620,Z1002,Z1002⟩,⟨Z1861,Z5593,Z1861,Z1861⟩,⟨(R u113 Z2616 113),(R Z6554 u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3434,(R (R (R Z7331 u16 16) u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3712,(R Z7457 u30 30),(R Z164 u8 8)⟩,⟨(R (R Z1249 u86 86) u87 87),Z5245,(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨Z2077,Z5753,Z2077,Z2077⟩,⟨Z2815,(R (R Z6923 u16 16) u30 30),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z437 65),Z3882,(R (R Z7629 u64 64) u128 128),(R u65 Z437 65)⟩,⟨Z1418,(R Z5326 u86 86),Z1418,Z1418⟩,⟨(R u43 Z2248 43),(R Z5826 u106 106),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2970,(R Z7097 u92 92),Z2970,Z2970⟩⟩,⟨⟨Z813,Z4452,(R Z7778 u30 30),Z813⟩,⟨Z1653,(R Z5465 u86 86),Z1653,Z1653⟩,⟨(R Z2486 u128 128),Z6206,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7255 u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z1031,Z4668,Z1031,Z1031⟩,⟨(R u109 Z1930 109),Z5621,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2660,Z6694,Z2660,Z2660⟩,⟨Z3489,(R (R Z7358 u16 16) u92 92),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,(R (R (R Z7387 u16 16) u64 64) u128 128),(R u65 Z22 65)⟩,⟨Z1102,(R Z4692 u106 106),Z1102,Z1102⟩,⟨Z1976,Z5648,Z1976,Z1976⟩,⟨(R u49 Z2688 49),Z6794,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3762,(R (R (R Z7530 u64 64) u92 92) u128 128),(R Z270 u8 8)⟩,⟨Z1317,Z5276,Z1317,Z1317⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5773,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2852,Z6963,Z2852,Z2852⟩⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4224,(R Z7657 u30 30),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5380,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨(R u109 Z2316 109),Z5851,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3016 43),(R Z7180 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R Z932 u86 86),Z4556,(R (R Z7817 u64 64) u128 128),(R Z932 u86 86)⟩,⟨Z1755,(R Z5485 u86 86),Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z6318,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R Z3234 u64 64),(R Z7295 u16 16),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3617,Z7415,(R u1 Z42 1)⟩,⟨(R u23 Z1158 23),Z5196,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1996,Z5678,Z1996,Z1996⟩,⟨Z2749,(R Z6851 u30 30),Z2749,Z2749⟩⟩,⟨⟨(R u72 Z382 72),Z3823,(R Z7579 u30 30),(R u72 Z382 72)⟩,⟨(R Z1354 u92 92),Z5295,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2216 43),(R Z5790 u106 106),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2879,(R Z6993 u92 92),Z2879,Z2879⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4288,(R Z7693 u92 92),(R (R u12 Z591 12) u16 16)⟩,⟨Z1582,(R Z5407 u106 106),Z1582,Z1582⟩,⟨(R u45 Z2334 45),Z5867,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3067,(R (R Z7214 u64 64) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z990,Z4582,Z990,Z990⟩,⟨Z1833,(R Z5501 u86 86),Z1833,Z1833⟩,⟨(R u113 Z2556 113),(R Z6457 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,(R (R (R Z7319 u16 16) u64 64) u128 128),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,Z7440,(R u1 Z91 1)⟩,⟨(R u23 Z1206 23),(R Z5218 u86 86),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2049,(R Z5696 u106 106),Z2049,Z2049⟩,⟨(R Z2785 u86 86),Z6905,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u72 Z398 72),Z3864,(R Z7602 u30 30),(R u72 Z398 72)⟩,⟨Z1403,Z5311,Z1403,Z1403⟩,⟨(R u107 Z2236 107),Z5812,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2942,(R (R Z7026 u64 64) u128 128),Z2942,Z2942⟩⟩,⟨⟨Z753,(R Z4354 u86 86),(R Z7744 u92 92),Z753⟩,⟨(R Z1621 u93 93),(R Z5442 u86 86),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6072,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7238 u92 92),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1006,(R Z4627 u106 106),Z1006,Z1006⟩,⟨Z1886,Z5597,Z1886,Z1886⟩,⟨Z2633,(R Z6574 u30 30),Z2633,Z2633⟩,⟨Z3451,(R Z7335 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3718,(R (R Z7467 u64 64) u128 128),(R u72 Z186 72)⟩,⟨(R u29 Z1267 29),Z5250,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2081,Z5757,Z2081,Z2081⟩,⟨Z2821,Z6933,Z2821,Z2821⟩⟩,⟨⟨Z459,Z3886,Z7635,Z459⟩,⟨Z1422,Z5347,Z1422,Z1422⟩,⟨(R u43 (R u12 Z2252 12) 43),Z5831,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2979,(R (R Z7128 u30 30) u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4464,(R Z7784 u30 30),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1672 u92 92),(R Z5469 u86 86),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2507 113),(R Z6236 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7263 u30 30),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z1038,(R Z4675 u106 106),Z1038,Z1038⟩,⟨Z1944,Z5627,Z1944,Z1944⟩,⟨Z2665,(R (R Z6710 u64 64) u128 128),Z2665,Z2665⟩,⟨Z3498,(R (R Z7362 u16 16) u30 30),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3579,(R (R (R Z7394 u16 16) u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1111,Z4702,Z1111,Z1111⟩,⟨Z1982,Z5664,Z1982,Z1982⟩,⟨(R u113 Z2712 113),(R (R Z6805 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z300,Z3767,(R (R Z7545 u64 64) u128 128),Z300⟩,⟨Z1327,Z5281,Z1327,Z1327⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5777 u106 106),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R Z2861 u64 64),Z6971,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4230 u106 106),Z7663,(R u107 Z556 107)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5389,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2322 109),(R Z5855 u106 106),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u107 Z3028 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u23 Z941 23),(R Z4565 u106 106),(R (R Z7826 u64 64) u128 128),(R u23 Z941 23)⟩,⟨Z1773,(R Z5489 u86 86),Z1773,Z1773⟩,⟨(R u49 Z2528 49),(R (R Z6346 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3248,(R Z7299 u16 16),Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,Z7423,(R u65 Z62 65)⟩,⟨(R u23 Z1162 23),Z5203,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2018,Z5683,Z2018,Z2018⟩,⟨Z2757,Z6858,Z2757,Z2757⟩⟩,⟨⟨(R u72 Z386 72),Z3831,(R (R Z7587 u64 64) u128 128),(R u72 Z386 72)⟩,⟨(R Z1359 u92 92),(R Z5299 u106 106),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2223 43),Z5795,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2888 u128 128),(R (R (R Z7000 u64 64) u92 92) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R Z4322 u86 86),(R (R (R Z7704 u30 30) u64 64) u128 128),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 (R u23 Z1586 23) 29),Z5411,(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5962,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3076,(R Z7218 u30 30),Z3076,Z3076⟩⟩,⟨⟨Z994,Z4596,Z994,Z994⟩,⟨Z1841,(R Z5505 u86 86),Z1841,Z1841⟩,⟨(R u49 Z2579 49),Z6484,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3352,(R (R Z7323 u16 16) u30 30),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R Z7445 u92 92),(R u65 Z117 65)⟩,⟨Z1214,Z5235,Z1214,Z1214⟩,⟨Z2054,Z5700,Z2054,Z2054⟩,⟨(R u23 Z2791 23),Z6909,(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u72 Z402 72),Z3874,Z7610,(R u72 Z402 72)⟩,⟨(R Z1409 u92 92),(R Z5317 u86 86),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2240 107),Z5816,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2952,(R Z7043 u92 92),Z2952,Z2952⟩⟩,⟨⟨Z767,(R Z4364 u86 86),(R Z7764 u92 92),Z767⟩,⟨Z1625,(R Z5447 u86 86),Z1625,Z1625⟩,⟨(R Z2457 u16 16),Z6124,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u109 Z3134 109),Z7246,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1016,Z4640,Z1016,Z1016⟩,⟨Z1890,(R Z5611 u106 106),Z1890,Z1890⟩,⟨Z2646,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2646,Z2646⟩,⟨Z3456,(R (R Z7343 u16 16) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3724,(R (R Z7488 u64 64) u128 128),(R u65 Z221 65)⟩,⟨Z1296,Z5254,Z1296,Z1296⟩,⟨(R u72 Z2085 72),Z5761,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R Z2835 u87 87),(R Z6937 u30 30),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4191,(R (R Z7643 u30 30) u92 92),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1426,(R Z5357 u106 106),Z1426,Z1426⟩,⟨(R (R Z2294 u76 76) u106 106),Z5836,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z2990,(R Z7140 u30 30),Z2990,Z2990⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4484,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z5473 u86 86),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2511 113),(R (R Z6260 u16 16) u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3201,Z7272,Z3201,Z3201⟩⟩,⟨⟨(R u29 (R u23 Z1044 23) 29),(R Z4679 u106 106),(R u29 (R u23 Z1044 23) 29),(R u29 (R u23 Z1044 23) 29)⟩,⟨Z1953,Z5634,Z1953,Z1953⟩,⟨Z2669,(R Z6766 u16 16),Z2669,Z2669⟩,⟨Z3533,(R (R Z7368 u16 16) u30 30),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3593,(R Z7402 u30 30),(R u65 Z31 65)⟩,⟨(R u23 Z1149 23),Z4712,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1988,Z5668,Z1988,Z1988⟩,⟨(R u113 Z2720 113),Z6821,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u72 Z328 72),Z3793,Z7567,(R u72 Z328 72)⟩,⟨Z1340,(R Z5286 u106 106),Z1340,Z1340⟩,⟨Z2177,Z5781,Z2177,Z2177⟩,⟨(R Z2866 u64 64),Z6978,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4236,(R (R Z7681 u64 64) u128 128),(R u12 Z567 12)⟩,⟨(R u29 (R u23 Z1574 23) 29),Z5394,(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u109 Z2326 109),(R Z5859 u106 106),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3037 107),(R Z7192 u92 92),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z970,Z4569,(R (R Z7839 u64 64) u128 128),Z970⟩,⟨(R Z1781 u106 106),(R Z5493 u86 86),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u49 Z2532 49),Z6404,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3260 u128 128),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3639,Z7428,(R u65 Z66 65)⟩,⟨(R u23 Z1168 23),(R Z5209 u86 86),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2032,(R Z5687 u106 106),Z2032,Z2032⟩,⟨Z2771,(R (R Z6873 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z390 72),Z3849,(R Z7593 u92 92),(R u72 Z390 72)⟩,⟨Z1367,Z5303,Z1367,Z1367⟩,⟨(R u107 Z2227 107),Z5801,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2892 u128 128),(R Z7005 u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R Z4332 u86 86),(R (R Z7729 u64 64) u128 128),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u23 Z1590 23),(R Z5433 u86 86),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u109 Z2363 109),Z6042,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7226 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z998,Z4604,Z998,Z998⟩,⟨Z1853,Z5588,Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z6498 u30 30),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3378,(R Z7327 u16 16),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3688,(R (R (R Z7452 u64 64) u92 92) u128 128),(R u65 Z130 65)⟩,⟨(R u72 Z1244 72),(R Z5241 u106 106),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2061,Z5704,Z2061,Z2061⟩,⟨(R u23 Z2797 23),(R Z6917 u16 16),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u1 Z408 1),Z3878,Z7620,(R u1 Z408 1)⟩,⟨Z1414,(R Z5322 u86 86),Z1414,Z1414⟩,⟨(R u43 Z2244 43),Z5822,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2960,(R Z7065 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z775,Z4444,(R Z7772 u30 30),Z775⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5451 u86 86),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2482 u128 128),Z6176,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u109 Z3145 109),(R Z7250 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1022,(R Z4652 u106 106),Z1022,Z1022⟩,⟨Z1913,Z5615,Z1913,Z1913⟩,⟨Z2652,(R (R Z6649 u64 64) u128 128),Z2652,Z2652⟩,⟨Z3463,(R (R (R Z7352 u16 16) u64 64) u128 128),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3738,(R (R Z7500 u64 64) u128 128),(R u65 Z232 65)⟩,⟨(R Z1305 u93 93),Z5268,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2089,Z5765,Z2089,Z2089⟩,⟨(R Z2839 u87 87),Z6944,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4204,(R Z7648 u92 92),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1431,Z5361,Z1431,Z1431⟩,⟨(R u45 Z2304 45),(R Z5840 u106 106),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R Z2996 u106 106),Z7149,(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩,⟨⟨Z894,Z4493,(R (R (R Z7795 u30 30) u64 64) u128 128),Z894⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5477 u86 86),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2515 113),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3205 u128 128),Z7280,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R Z4683 u106 106),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1962,(R Z5639 u106 106),Z1962,Z1962⟩,⟨Z2674,(R Z6775 u16 16),Z2674,Z2674⟩,⟨Z3547,(R Z7374 u16 16),Z3547,Z3547⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3561,(R (R (R Z7382 u16 16) u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z1098,(R Z4688 u106 106),Z1098,Z1098⟩,⟨Z1969,Z5644,Z1969,Z1969⟩,⟨Z2679,Z6786,Z2679,Z2679⟩⟩,⟨⟨Z247,Z3759,(R (R Z7511 u64 64) u128 128),Z247⟩,⟨Z1311,Z5273,Z1311,Z1311⟩,⟨(R u72 Z2094 72),Z5770,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2846,Z6960,Z2846,Z2846⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4218,(R Z7654 u30 30),(R u43 (R u12 Z516 12) 43)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5377,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 Z2313 109),Z5845,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u43 Z3009 43),(R Z7176 u16 16),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z924,Z4508,Z7813,Z924⟩,⟨Z1742,(R (R Z5482 u86 86) u106 106),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R Z6310 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R Z3210 u128 128),(R (R Z7291 u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,Z7412,(R u1 Z38 1)⟩,⟨(R u23 Z1154 23),Z4732,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1993,(R Z5674 u106 106),Z1993,Z1993⟩,⟨Z2736,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R Z352 u87 87),Z3810,Z7576,(R Z352 u87 87)⟩,⟨Z1351,Z5291,Z1351,Z1351⟩,⟨(R u43 Z2212 43),Z5786,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2873,Z6988,Z2873,Z2873⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4252,(R (R Z7687 u64 64) u128 128),(R (R u12 Z588 12) u16 16)⟩,⟨Z1579,(R Z5403 u106 106),Z1579,Z1579⟩,⟨(R u45 Z2331 45),Z5864,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3052,(R (R Z7201 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z986,Z4576,(R (R Z7850 u64 64) u128 128),Z986⟩,⟨(R u107 Z1818 107),(R (R Z5498 u86 86) u106 106),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),Z6452,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3318,(R Z7315 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,(R Z7434 u92 92),(R u65 Z71 65)⟩,⟨(R u23 Z1202 23),(R Z5215 u86 86),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2046,(R Z5693 u106 106),Z2046,Z2046⟩,⟨(R Z2782 u86 86),(R Z6901 u16 16),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R u72 Z395 72),Z3860,(R Z7599 u30 30),(R u72 Z395 72)⟩,⟨Z1397,Z5308,Z1397,Z1397⟩,⟨(R u107 Z2233 107),(R Z5806 u106 106),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u113 Z2930 113),Z7012,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4348 u86 86) u106 106),(R (R Z7738 u30 30) u92 92),(R (R Z748 u13 13) u16 16)⟩,⟨Z1608,(R Z5439 u86 86),Z1608,Z1608⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6066 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3105,Z7234,Z3105,Z3105⟩⟩,⟨⟨Z1003,Z4624,Z1003,Z1003⟩,⟨Z1862,Z5594,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R Z6556 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3436,(R Z7332 u16 16),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3713,(R Z7459 u30 30),(R u72 Z173 72)⟩,⟨Z1254,Z5246,Z1254,Z1254⟩,⟨Z2078,Z5754,Z2078,Z2078⟩,⟨Z2816,(R Z6924 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z440 65),Z3883,(R (R Z7631 u64 64) u128 128),(R u65 Z440 65)⟩,⟨(R u12 Z1419 12),Z5340,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z5827 u106 106),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2971,(R Z7098 u30 30),Z2971,Z2971⟩⟩,⟨⟨(R u72 Z823 72),Z4458,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u72 Z823 72)⟩,⟨Z1654,(R Z5466 u86 86),Z1654,Z1654⟩,⟨(R u49 Z2490 49),Z6214,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7256 u64 64) u92 92) u128 128),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z1034,Z4672,Z1034,Z1034⟩,⟨(R u109 Z1931 109),Z5623,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2661,(R (R Z6698 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3491,(R (R Z7359 u16 16) u92 92),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,(R Z7388 u16 16),(R u65 Z23 65)⟩,⟨Z1105,Z4696,Z1105,Z1105⟩,⟨Z1979,Z5650,Z1979,Z1979⟩,⟨(R u49 Z2700 49),(R Z6796 u92 92),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3763,(R Z7536 u30 30),(R u72 Z277 72)⟩,⟨Z1321,Z5278,Z1321,Z1321⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5774 u106 106),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2853,Z6967,Z2853,Z2853⟩⟩,⟨⟨(R u43 Z531 43),Z4226,(R Z7658 u30 30),(R u43 Z531 43)⟩,⟨Z1558,Z5381,Z1558,Z1558⟩,⟨(R u109 Z2317 109),Z5852,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3018 43),(R Z7184 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z933,Z4558,Z7818,Z933⟩,⟨Z1756,(R Z5486 u86 86),Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6320,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3235 u64 64),(R Z7296 u16 16),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,Z7419,(R u1 Z43 1)⟩,⟨(R u23 Z1159 23),Z5198,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2006,Z5679,Z2006,Z2006⟩,⟨Z2750,(R Z6852 u30 30),Z2750,Z2750⟩⟩,⟨⟨(R u72 Z383 72),Z3828,Z7580,(R u72 Z383 72)⟩,⟨(R Z1355 u92 92),Z5296,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2217 43),Z5791,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2882,(R Z6997 u92 92),Z2882,Z2882⟩⟩,⟨⟨(R u109 Z657 109),(R Z4290 u106 106),(R Z7695 u92 92),(R u109 Z657 109)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5408,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 Z2335 45),Z5868,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3073 u64 64),Z7215,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z991,Z4584,Z991,Z991⟩,⟨Z1837,(R Z5502 u86 86),Z1837,Z1837⟩,⟨(R u113 Z2557 113),(R Z6460 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3337,(R Z7320 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3675,Z7442,(R u1 Z92 1)⟩,⟨(R u23 Z1208 23),(R Z5219 u86 86),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2050,(R Z5697 u106 106),Z2050,Z2050⟩,⟨(R Z2786 u86 86),Z6906,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u72 Z399 72),Z3866,(R Z7603 u30 30),(R u72 Z399 72)⟩,⟨Z1404,Z5312,Z1404,Z1404⟩,⟨(R u107 Z2237 107),Z5813,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2946,Z7027,Z2946,Z2946⟩⟩,⟨⟨Z756,(R Z4356 u86 86),(R (R (R Z7747 u64 64) u92 92) u128 128),Z756⟩,⟨(R (R Z1622 u87 87) u93 93),(R Z5444 u86 86),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6094,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7239 u30 30),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1007,(R Z4628 u106 106),Z1007,Z1007⟩,⟨Z1887,Z5608,Z1887,Z1887⟩,⟨Z2639,(R Z6582 u30 30),Z2639,Z2639⟩,⟨Z3452,(R Z7339 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3719,(R (R Z7478 u64 64) u128 128),(R Z191 u76 76)⟩,⟨Z1278,Z5251,Z1278,Z1278⟩,⟨(R u72 Z2082 72),Z5758,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2827,Z6934,Z2827,Z2827⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3906,Z7639,(R u14 (R u12 Z460 12) 14)⟩,⟨(R u12 Z1423 12),Z5349,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u107 Z2273 107),Z5832,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2983,(R Z7131 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4468,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1673 u92 92) u128 128),(R Z5470 u86 86),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6244 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3189,(R (R (R Z7264 u30 30) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨(R Z1040 u92 92),(R Z4676 u106 106),(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1947,Z5628,Z1947,Z1947⟩,⟨Z2666,(R Z6715 u16 16),Z2666,Z2666⟩,⟨Z3527,(R (R Z7364 u16 16) u30 30),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3581,(R (R (R Z7396 u16 16) u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1114,Z4703,Z1114,Z1114⟩,⟨Z1985,Z5665,Z1985,Z1985⟩,⟨(R u113 Z2714 113),(R Z6808 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u23 Z316 23),Z3771,Z7554,(R u23 Z316 23)⟩,⟨(R Z1330 u30 30),Z5282,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5778 u106 106),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2862 u64 64),(R Z6972 u92 92),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4231 u106 106),Z7665,(R u107 Z557 107)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(R Z5391 u106 106),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2323 109),(R Z5856 u106 106),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u107 Z3031 107),Z7189,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u23 Z953 23),(R Z4566 u106 106),(R (R Z7829 u64 64) u128 128),(R u23 Z953 23)⟩,⟨(R Z1778 u106 106),(R Z5490 u86 86),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u49 Z2529 49),(R (R Z6348 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3252,(R Z7302 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3633,(R Z7424 u92 92),(R u65 Z63 65)⟩,⟨(R u23 Z1163 23),Z5205,(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2020,Z5684,Z2020,Z2020⟩,⟨Z2762,Z6859,Z2762,Z2762⟩⟩,⟨⟨(R u72 Z387 72),Z3842,(R (R Z7588 u30 30) u92 92),(R u72 Z387 72)⟩,⟨Z1360,(R Z5300 u106 106),Z1360,Z1360⟩,⟨(R u43 Z2224 43),(R Z5796 u106 106),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2889,(R Z7002 u30 30),Z2889,Z2889⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z4329 u86 86),Z7708,(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u23 Z1587 23) 29),Z5414,(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5994 u30 30),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3077 u64 64),Z7219,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z995,(R Z4598 u106 106),Z995,Z995⟩,⟨Z1847,(R Z5506 u86 86),Z1847,Z1847⟩,⟨(R u113 Z2602 113),Z6486,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3357,(R Z7324 u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3683,(R Z7447 u92 92),(R u65 Z126 65)⟩,⟨Z1216,Z5237,Z1216,Z1216⟩,⟨Z2055,Z5701,Z2055,Z2055⟩,⟨Z2793,Z6913,Z2793,Z2793⟩⟩,⟨⟨(R u72 Z403 72),Z3875,(R (R Z7611 u64 64) u128 128),(R u72 Z403 72)⟩,⟨(R Z1410 u92 92),(R Z5318 u86 86),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2241 107),(R Z5817 u106 106),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2957,(R Z7054 u16 16),Z2957,Z2957⟩⟩,⟨⟨Z772,Z4422,(R (R (R Z7765 u64 64) u92 92) u128 128),Z772⟩,⟨Z1630,(R (R Z5448 u86 86) u106 106),Z1630,Z1630⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6133 u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u109 Z3137 109),(R (R Z7247 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1018,Z4644,Z1018,Z1018⟩,⟨(R u45 Z1892 45),Z5612,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2647,Z6616,Z2647,Z2647⟩,⟨Z3458,(R (R Z7344 u16 16) u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3733,Z7489,(R u65 Z225 65)⟩,⟨(R Z1301 u93 93),Z5255,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2086,(R Z5762 u106 106),Z2086,Z2086⟩,⟨(R Z2836 u87 87),Z6938,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4194 u86 86),(R Z7644 u92 92),(R u12 Z475 12)⟩,⟨(R u12 Z1427 12),Z5358,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2297 45),Z5837,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2993 u106 106),(R Z7141 u30 30),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4488,(R Z7791 u30 30),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1677 u92 92) u128 128),(R Z5474 u86 86),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2512 113),(R Z6261 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3202,(R (R Z7277 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),(R Z4680 u106 106),(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨Z1955,Z5636,Z1955,Z1955⟩,⟨Z2671,(R (R Z6769 u16 16) u92 92),Z2671,Z2671⟩,⟨Z3536,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3594,Z7405,(R u65 Z32 65)⟩,⟨(R u23 Z1150 23),Z4716,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1989,Z5669,Z1989,Z1989⟩,⟨(R u113 Z2725 113),Z6824,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u72 Z330 72),Z3794,(R Z7568 u92 92),(R u72 Z330 72)⟩,⟨Z1341,Z5287,Z1341,Z1341⟩,⟨Z2178,Z5782,Z2178,Z2178⟩,⟨Z2867,Z6980,Z2867,Z2867⟩⟩,⟨⟨(R u12 Z573 12),Z4240,Z7682,(R u12 Z573 12)⟩,⟨(R u29 Z1575 29),Z5396,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 Z2327 109),(R Z5860 u106 106),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3041 107),(R Z7193 u30 30),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z971,Z4570,(R (R Z7841 u64 64) u128 128),Z971⟩,⟨(R Z1782 u106 106),(R (R Z5494 u86 86) u106 106),(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2549 113),(R Z6416 u30 30),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u128 128),(R Z7307 u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3641,Z7429,(R u65 Z67 65)⟩,⟨(R u23 Z1170 23),(R Z5210 u86 86),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z2038,Z5688,Z2038,Z2038⟩,⟨Z2772,(R (R Z6877 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z391 72),Z3854,(R Z7595 u92 92),(R u72 Z391 72)⟩,⟨Z1371,Z5304,Z1371,Z1371⟩,⟨(R u107 Z2228 107),(R Z5802 u106 106),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u49 Z2902 49),(R Z7006 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4334 u86 86),(R (R Z7732 u64 64) u128 128),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1591,(R Z5434 u86 86),Z1591,Z1591⟩,⟨(R (R Z2381 u78 78) u106 106),Z6044,(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7227,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z999,Z4608,Z999,Z999⟩,⟨Z1856,Z5590,Z1856,Z1856⟩,⟨(R u113 Z2612 113),Z6520,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3405,(R Z7328 u16 16),Z3405,Z3405⟩⟩⟩,⟨⟨⟨Z139,Z3707,(R Z7454 u30 30),Z139⟩,⟨Z1245,Z5242,Z1245,Z1245⟩,⟨Z2063,Z5705,Z2063,Z2063⟩,⟨(R u23 Z2802 23),(R Z6919 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,Z7624,(R u1 Z414 1)⟩,⟨Z1415,(R Z5323 u86 86),Z1415,Z1415⟩,⟨(R u43 Z2245 43),(R Z5823 u106 106),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2962,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨Z776,(R Z4446 u106 106),(R (R (R Z7775 u30 30) u64 64) u128 128),Z776⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5452 u86 86),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2483,Z6186,Z2483,Z2483⟩,⟨(R Z3153 u93 93),(R Z7251 u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z1025,Z4656,Z1025,Z1025⟩,⟨(R u109 Z1918 109),Z5616,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2653,(R (R Z6650 u64 64) u128 128),Z2653,Z2653⟩,⟨Z3464,(R (R (R Z7353 u16 16) u30 30) u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3739,(R Z7502 u92 92),(R u65 Z233 65)⟩,⟨(R Z1306 u93 93),Z5269,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u72 Z2090 72),Z5766,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2840,(R (R Z6945 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4206,(R Z7650 u92 92),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u12 Z1432 12),Z5373,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2306 45),(R Z5841 u106 106),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z2997 u106 106),(R (R Z7166 u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨Z904,Z4495,(R (R (R Z7796 u30 30) u64 64) u128 128),Z904⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5478 u86 86),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6300,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3206 u128 128),(R (R Z7282 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R Z4684 u106 106),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1964,(R Z5640 u106 106),Z1964,Z1964⟩,⟨Z2675,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2675,Z2675⟩,⟨Z3553,(R (R (R Z7376 u16 16) u64 64) u128 128),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R Z7383 u16 16),(R u65 Z20 65)⟩,⟨Z1099,(R Z4689 u106 106),Z1099,Z1099⟩,⟨Z1972,Z5645,Z1972,Z1972⟩,⟨Z2680,Z6788,Z2680,Z2680⟩⟩,⟨⟨(R u14 Z255 14),Z3760,(R Z7525 u92 92),(R u14 Z255 14)⟩,⟨Z1315,Z5274,Z1315,Z1315⟩,⟨(R u72 Z2095 72),Z5771,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2847,(R Z6961 u92 92),Z2847,Z2847⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4220,(R Z7655 u30 30),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5378,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 Z2314 109),Z5846,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u43 Z3011 43),(R Z7177 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R Z930 u86 86),Z4512,(R (R Z7814 u64 64) u128 128),(R Z930 u86 86)⟩,⟨Z1746,(R Z5483 u86 86),Z1746,Z1746⟩,⟨Z2522,(R Z6314 u30 30),Z2522,Z2522⟩,⟨Z3211,(R (R Z7292 u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7413 u92 92),(R u1 Z39 1)⟩,⟨(R u23 Z1155 23),(R Z5193 u86 86),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1994,Z5675,Z1994,Z1994⟩,⟨Z2745,(R Z6849 u30 30),Z2745,Z2745⟩⟩,⟨⟨(R u72 Z380 72),Z3811,(R (R Z7577 u64 64) u128 128),(R u72 Z380 72)⟩,⟨Z1352,(R Z5292 u106 106),Z1352,Z1352⟩,⟨(R u43 Z2213 43),Z5787,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2876,(R (R Z6991 u64 64) u128 128),Z2876,Z2876⟩⟩,⟨⟨(R u12 Z589 12),Z4274,(R (R Z7688 u30 30) u92 92),(R u12 Z589 12)⟩,⟨(R u23 Z1580 23),(R Z5404 u106 106),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 Z2332 45),Z5865,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3054,(R Z7205 u92 92),Z3054,Z3054⟩⟩,⟨⟨(R Z988 u87 87),Z4578,(R (R Z7851 u64 64) u128 128),(R Z988 u87 87)⟩,⟨(R u107 Z1827 107),(R Z5499 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2554 113),(R Z6454 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3324,(R Z7316 u16 16),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3666,(R Z7435 u30 30),Z88⟩,⟨(R u23 Z1203 23),(R (R Z5216 u86 86) u106 106),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2047,(R Z5694 u106 106),Z2047,Z2047⟩,⟨(R Z2783 u86 86),Z6902,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u72 Z396 72),Z3861,(R Z7600 u30 30),(R u72 Z396 72)⟩,⟨Z1398,Z5309,Z1398,Z1398⟩,⟨(R u107 Z2234 107),Z5808,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2934 113),Z7014,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4350 u86 86),(R (R Z7739 u30 30) u92 92),(R Z749 u16 16)⟩,⟨Z1617,(R Z5440 u86 86),Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6068 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u45 Z3108 45),Z7236,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1004,(R Z4625 u106 106),Z1004,Z1004⟩,⟨Z1884,Z5595,Z1884,Z1884⟩,⟨Z2626,(R (R (R Z6566 u64 64) u92 92) u128 128),Z2626,Z2626⟩,⟨Z3437,(R (R Z7333 u16 16) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3715,(R (R (R Z7460 u30 30) u64 64) u128 128),(R u72 Z179 72)⟩,⟨(R u29 Z1255 29),Z5248,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u72 Z2079 72),(R Z5755 u106 106),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2818,(R Z6928 u16 16),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z449 65),Z3884,(R (R Z7632 u64 64) u128 128),(R u65 Z449 65)⟩,⟨Z1420,Z5342,Z1420,Z1420⟩,⟨(R u43 Z2250 43),Z5828,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2973,(R Z7109 u30 30),Z2973,Z2973⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4460,(R Z7782 u30 30),(R (R Z826 u76 76) u78 78)⟩,⟨Z1659,(R (R Z5467 u86 86) u106 106),Z1659,Z1659⟩,⟨(R u49 Z2505 49),Z6218,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7261 u30 30),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R Z1036 u92 92),(R Z4673 u106 106),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1939,Z5624,Z1939,Z1939⟩,⟨Z2662,(R (R Z6700 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3495,(R (R Z7360 u16 16) u92 92),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3575,(R (R (R Z7391 u16 16) u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z1107,Z4700,Z1107,Z1107⟩,⟨Z1980,Z5651,Z1980,Z1980⟩,⟨Z2705,Z6798,Z2705,Z2705⟩⟩,⟨⟨(R u72 Z286 72),Z3764,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u72 Z286 72)⟩,⟨Z1322,(R Z5279 u106 106),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5775 u106 106),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2856,Z6969,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z551 107),Z4228,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u107 Z551 107)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5382,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2320 109),(R Z5853 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3019 43),(R Z7185 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R Z934 u86 86),Z4560,Z7819,(R Z934 u86 86)⟩,⟨Z1769,(R Z5487 u86 86),Z1769,Z1769⟩,⟨(R u49 Z2526 49),Z6334,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3236 u64 64),(R (R Z7297 u16 16) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3619,Z7421,(R u1 Z44 1)⟩,⟨(R u23 Z1160 23),Z5199,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2008,(R Z5681 u106 106),Z2008,Z2008⟩,⟨Z2754,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨(R u72 Z384 72),Z3829,Z7584,(R u72 Z384 72)⟩,⟨(R Z1356 u92 92),Z5297,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2219 43),Z5792,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2885,(R Z6998 u92 92),Z2885,Z2885⟩⟩,⟨⟨(R u109 Z659 109),(R Z4318 u86 86),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u109 Z659 109)⟩,⟨(R u29 Z1584 29),Z5409,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5869,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3074 u64 64),Z7216,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z992,Z4588,Z992,Z992⟩,⟨Z1838,(R Z5503 u86 86),Z1838,Z1838⟩,⟨(R u113 Z2558 113),Z6462,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3339,(R Z7321 u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,(R (R Z7443 u64 64) u128 128),(R u65 Z115 65)⟩,⟨(R u23 Z1210 23),(R Z5220 u86 86),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2051,Z5698,Z2051,Z2051⟩,⟨Z2787,(R Z6907 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z400 72),Z3868,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u72 Z400 72)⟩,⟨(R Z1407 u92 92),(R Z5314 u86 86),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2238 107),Z5814,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2947,(R (R Z7033 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z758,(R Z4360 u86 86),(R Z7754 u92 92),Z758⟩,⟨(R Z1623 u87 87),(R Z5445 u86 86),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨Z2435,(R (R Z6098 u64 64) u128 128),Z2435,Z2435⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7240,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1008,Z4632,Z1008,Z1008⟩,⟨Z1888,Z5609,Z1888,Z1888⟩,⟨Z2640,(R Z6594 u30 30),Z2640,Z2640⟩,⟨Z3454,(R Z7340 u16 16),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3721,Z7484,(R u1 Z195 1)⟩,⟨Z1284,(R Z5252 u106 106),Z1284,Z1284⟩,⟨Z2083,Z5759,Z2083,Z2083⟩,⟨Z2830,Z6935,Z2830,Z2830⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),(R Z3950 u106 106),Z7641,(R u14 (R u12 Z470 12) 14)⟩,⟨Z1424,Z5351,Z1424,Z1424⟩,⟨(R u107 Z2274 107),Z5834,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2985,(R Z7137 u30 30),Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4476,(R Z7787 u30 30),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1674 u92 92) u128 128),(R Z5471 u86 86),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2509 113),(R Z6248 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3191,Z7268,Z3191,Z3191⟩⟩,⟨⟨(R Z1041 u92 92),(R Z4677 u106 106),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1949,Z5631,Z1949,Z1949⟩,⟨Z2667,(R Z6722 u30 30),Z2667,Z2667⟩,⟨Z3528,(R (R Z7365 u16 16) u30 30),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3589,(R (R (R Z7397 u16 16) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R Z1117 u30 30),Z4704,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1986,(R Z5666 u106 106),Z1986,Z1986⟩,⟨(R u113 Z2718 113),(R Z6819 u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u23 Z319 23),Z3773,(R (R Z7556 u64 64) u128 128),(R u23 Z319 23)⟩,⟨Z1338,Z5283,Z1338,Z1338⟩,⟨Z2175,Z5779,Z2175,Z2175⟩,⟨Z2863,(R Z6973 u30 30),Z2863,Z2863⟩⟩,⟨⟨(R u107 Z558 107),(R Z4232 u106 106),(R (R Z7666 u64 64) u128 128),(R u107 Z558 107)⟩,⟨Z1572,Z5392,Z1572,Z1572⟩,⟨(R u109 Z2324 109),(R Z5857 u106 106),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u107 Z3033 107),Z7190,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u23 Z954 23),(R Z4567 u106 106),(R (R Z7831 u64 64) u128 128),(R u23 Z954 23)⟩,⟨(R Z1779 u106 106),(R Z5491 u86 86),(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u49 Z2530 49),Z6352,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3255,(R Z7303 u16 16),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7425 u30 30),(R u65 Z64 65)⟩,⟨(R u23 Z1164 23),Z5206,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2021,Z5685,Z2021,Z2021⟩,⟨Z2763,(R (R Z6862 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u72 Z388 72),Z3847,(R Z7589 u92 92),(R u72 Z388 72)⟩,⟨Z1361,(R Z5301 u106 106),Z1361,Z1361⟩,⟨(R u43 Z2225 43),Z5799,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2890 u128 128),(R Z7003 u30 30),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z4330 u86 86),(R (R Z7711 u64 64) u128 128),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1588 29),Z5416,(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 Z2357 109),Z6033,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3078 u64 64),Z7223,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z996,(R Z4599 u106 106),Z996,Z996⟩,⟨Z1849,(R Z5507 u86 86),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R (R Z6490 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3359,(R Z7325 u16 16),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3684,(R Z7449 u92 92),(R u65 Z127 65)⟩,⟨Z1219,Z5239,Z1219,Z1219⟩,⟨Z2057,Z5702,Z2057,Z2057⟩,⟨Z2795,Z6915,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z404 72),Z3876,(R (R Z7617 u64 64) u128 128),(R u72 Z404 72)⟩,⟨(R Z1411 u92 92),(R Z5319 u86 86),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨Z2242,Z5820,Z2242,Z2242⟩,⟨Z2958,(R Z7055 u16 16),Z2958,Z2958⟩⟩,⟨⟨Z773,Z4424,(R (R (R Z7767 u64 64) u92 92) u128 128),Z773⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5449 u86 86),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6160,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u109 Z3139 109),(R (R Z7248 u30 30) u92 92),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1019,Z4648,Z1019,Z1019⟩,⟨(R u45 Z1904 45),Z5613,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2648,(R (R Z6628 u64 64) u128 128),Z2648,Z2648⟩,⟨Z3460,(R Z7345 u16 16),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3735,(R Z7491 u92 92),(R u65 Z226 65)⟩,⟨(R Z1302 u93 93),Z5256,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2087,Z5763,Z2087,Z2087⟩,⟨(R Z2837 u87 87),Z6939,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u14 Z478 14),(R Z4196 u86 86),(R Z7646 u92 92),(R u14 Z478 14)⟩,⟨(R u12 Z1429 12),Z5359,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u45 Z2299 45),(R Z5838 u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2994,(R Z7142 u30 30),Z2994,Z2994⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4490 u106 106),(R Z7792 u30 30),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1678,(R (R Z5475 u86 86) u106 106),Z1678,Z1678⟩,⟨(R u113 Z2513 113),(R Z6269 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3203,Z7278,Z3203,Z3203⟩⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),(R Z4681 u106 106),(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨Z1956,Z5637,Z1956,Z1956⟩,⟨Z2672,(R (R Z6770 u16 16) u30 30),Z2672,Z2672⟩,⟨Z3540,(R Z7371 u16 16),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3595,Z7406,(R u65 Z34 65)⟩,⟨(R u23 Z1151 23),Z4720,(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1990,Z5670,Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R (R Z6828 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u72 Z331 72),Z3795,(R Z7569 u30 30),(R u72 Z331 72)⟩,⟨Z1342,Z5288,Z1342,Z1342⟩,⟨Z2179,Z5783,Z2179,Z2179⟩,⟨Z2869,(R (R Z6981 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u12 Z579 12),Z4244,Z7683,(R u12 Z579 12)⟩,⟨(R u29 Z1576 29),Z5398,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u109 Z2328 109),(R Z5861 u106 106),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u107 Z3042 107),Z7194,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z983 u87 87),Z4571,(R (R Z7845 u64 64) u128 128),(R Z983 u87 87)⟩,⟨Z1784,(R (R Z5495 u86 86) u106 106),Z1784,Z1784⟩,⟨(R u113 Z2550 113),Z6440,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3262 u128 128),(R Z7308 u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3652,Z7430,(R u65 Z68 65)⟩,⟨(R u23 Z1171 23),(R Z5212 u86 86),(R u23 Z1171 23),(R u23 Z1171 23)⟩,⟨Z2041,Z5689,Z2041,Z2041⟩,⟨Z2774,(R (R Z6882 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z392 72),Z3855,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u72 Z392 72)⟩,⟨Z1383,Z5305,Z1383,Z1383⟩,⟨(R u107 Z2229 107),(R Z5803 u106 106),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2904 49),(R Z7007 u30 30),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨Z724,(R Z4336 u86 86),(R (R Z7733 u30 30) u92 92),Z724⟩,⟨(R u23 Z1592 23),(R Z5435 u86 86),(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6058,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3102 u92 92),(R Z7228 u92 92),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1000,Z4612,Z1000,Z1000⟩,⟨Z1858,Z5591,Z1858,Z1858⟩,⟨(R u113 Z2613 113),(R (R Z6534 u30 30) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3432,(R Z7329 u16 16),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,Z3708,(R Z7455 u30 30),Z141⟩,⟨(R u72 Z1246 72),Z5243,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2066,Z5706,Z2066,Z2066⟩,⟨Z2804,(R Z6920 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z429 u13 13),Z3880,(R (R Z7626 u64 64) u128 128),(R Z429 u13 13)⟩,⟨(R u12 Z1416 12),(R Z5324 u86 86),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z5824 u106 106),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2965,(R Z7073 u30 30),Z2965,Z2965⟩⟩,⟨⟨(R u72 Z811 72),(R Z4448 u106 106),(R Z7776 u30 30),(R u72 Z811 72)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5453 u86 86),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2484 u128 128),(R Z6194 u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3158,(R Z7252 u92 92),Z3158,Z3158⟩⟩,⟨⟨Z1027,Z4660,Z1027,Z1027⟩,⟨(R u109 Z1924 109),(R Z5619 u106 106),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2654,(R (R Z6669 u64 64) u128 128),Z2654,Z2654⟩,⟨Z3465,(R (R Z7354 u16 16) u92 92),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3741,(R Z7503 u30 30),(R u65 Z237 65)⟩,⟨Z1307,Z5270,Z1307,Z1307⟩,⟨(R u72 Z2091 72),Z5767,(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2841,(R Z6950 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4208,(R (R (R Z7651 u64 64) u92 92) u128 128),(R (R Z510 u78 78) u106 106)⟩,⟨(R u12 Z1433 12),Z5374,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2307 45),(R Z5842 u106 106),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z2998 u106 106),(R (R Z7169 u64 64) u128 128),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z906,Z4496,Z7798,Z906⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5479 u86 86),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),Z6302,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3207 u128 128),(R (R Z7286 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R Z4685 u106 106),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1965,(R Z5641 u106 106),Z1965,Z1965⟩,⟨Z2676,Z6779,Z2676,Z2676⟩,⟨Z3557,(R Z7377 u16 16),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3570,(R Z7385 u16 16),(R u65 Z21 65)⟩,⟨Z1101,(R Z4691 u106 106),Z1101,Z1101⟩,⟨Z1975,Z5646,Z1975,Z1975⟩,⟨(R u49 Z2687 49),(R (R Z6792 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3761,(R Z7526 u92 92),(R u14 Z267 14)⟩,⟨Z1316,Z5275,Z1316,Z1316⟩,⟨Z2096,Z5772,Z2096,Z2096⟩,⟨Z2850,(R Z6962 u30 30),Z2850,Z2850⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4222,(R Z7656 u30 30),(R u43 (R u12 Z521 12) 43)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5379,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u109 Z2315 109),Z5849,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3015 43),(R (R Z7178 u16 16) u92 92),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R Z931 u86 86),Z4554,(R (R Z7816 u64 64) u128 128),(R Z931 u86 86)⟩,⟨Z1754,(R Z5484 u86 86),Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R Z6316 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R Z3232 u64 64),(R Z7294 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z7414 u30 30),(R u1 Z41 1)⟩,⟨(R u23 Z1156 23),Z5195,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1995,Z5676,Z1995,Z1995⟩,⟨Z2748,(R Z6850 u30 30),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z381 72),Z3817,(R Z7578 u92 92),(R u72 Z381 72)⟩,⟨Z1353,Z5293,Z1353,Z1353⟩,⟨(R u43 Z2214 43),Z5788,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2878,(R (R Z6992 u30 30) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4276,(R Z7691 u92 92),(R (R u12 Z590 12) u16 16)⟩,⟨(R u23 Z1581 23),(R Z5406 u106 106),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5866,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨Z3056,Z7207,Z3056,Z3056⟩⟩,⟨⟨Z989,Z4580,Z989,Z989⟩,⟨(R u107 Z1828 107),(R Z5500 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2555 113),(R Z6456 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3325,(R Z7317 u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,Z7436,(R u1 Z89 1)⟩,⟨(R u23 Z1205 23),(R Z5217 u86 86),(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2048,(R Z5695 u106 106),Z2048,Z2048⟩,⟨(R Z2784 u86 86),Z6904,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R u72 Z397 72),Z3863,(R Z7601 u30 30),(R u72 Z397 72)⟩,⟨Z1399,Z5310,Z1399,Z1399⟩,⟨(R u107 Z2235 107),Z5810,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2937 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z751,(R Z4352 u86 86),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z751⟩,⟨(R (R Z1619 u87 87) u93 93),(R Z5441 u86 86),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6070,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u45 Z3113 45),(R (R Z7237 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1005,(R Z4626 u106 106),Z1005,Z1005⟩,⟨Z1885,Z5596,Z1885,Z1885⟩,⟨Z2628,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2628,Z2628⟩,⟨Z3439,(R (R Z7334 u16 16) u30 30),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3716,Z7464,(R u72 Z180 72)⟩,⟨(R u29 Z1266 29),Z5249,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2080,Z5756,Z2080,Z2080⟩,⟨Z2819,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨Z455,Z3885,(R Z7633 u92 92),Z455⟩,⟨(R u12 Z1421 12),(R Z5346 u106 106),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u43 (R u12 Z2251 12) 43),Z5830,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2976,(R (R Z7117 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4462,(R Z7783 u30 30),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1665,(R Z5468 u86 86),Z1665,Z1665⟩,⟨(R u113 Z2506 113),(R (R Z6230 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3183 u30 30),(R Z7262 u30 30),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z1037 u92 92),(R Z4674 u106 106),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1943,(R Z5626 u106 106),Z1943,Z1943⟩,⟨Z2663,(R (R Z6705 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3496,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3578,(R Z7393 u16 16),(R u65 Z25 65)⟩,⟨Z1108,Z4701,Z1108,Z1108⟩,⟨Z1981,Z5663,Z1981,Z1981⟩,⟨(R u113 Z2708 113),Z6801,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3765,Z7542,(R (R Z298 u78 78) u86 86)⟩,⟨Z1323,Z5280,Z1323,Z1323⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5776 u106 106),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2859,(R (R Z6970 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R u107 Z554 107),(R Z4229 u106 106),Z7660,(R u107 Z554 107)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5385,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2321 109),(R Z5854 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3021,(R Z7186 u16 16),Z3021,Z3021⟩⟩,⟨⟨Z936,Z4564,(R (R Z7822 u64 64) u128 128),Z936⟩,⟨Z1770,(R (R Z5488 u86 86) u106 106),Z1770,Z1770⟩,⟨(R u49 Z2527 49),Z6336,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3237,(R (R Z7298 u16 16) u30 30),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7422 u64 64) u128 128),(R u1 Z45 1)⟩,⟨(R u23 Z1161 23),(R Z5202 u106 106),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2017,Z5682,Z2017,Z2017⟩,⟨Z2756,Z6856,Z2756,Z2756⟩⟩,⟨⟨(R u72 Z385 72),Z3830,Z7586,(R u72 Z385 72)⟩,⟨(R Z1357 u92 92),(R Z5298 u106 106),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2222 43),Z5794,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2887 u128 128),(R Z6999 u92 92),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4320 u86 86),(R Z7701 u30 30),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1585 29),Z5410,(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2337 45),Z5871,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3075 u64 64),(R Z7217 u92 92),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z993,Z4592,Z993,Z993⟩,⟨Z1840,(R Z5504 u86 86),Z1840,Z1840⟩,⟨(R u49 Z2576 49),Z6464,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3351,(R (R Z7322 u16 16) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,(R (R Z7444 u30 30) u92 92),(R u65 Z116 65)⟩,⟨Z1212,(R Z5221 u86 86),Z1212,Z1212⟩,⟨Z2052,Z5699,Z2052,Z2052⟩,⟨Z2790,(R Z6908 u30 30),Z2790,Z2790⟩⟩,⟨⟨(R u72 Z401 72),Z3873,Z7608,(R u72 Z401 72)⟩,⟨(R Z1408 u92 92),(R Z5315 u86 86),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2239 107),Z5815,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2949,(R (R Z7036 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z762,(R Z4362 u86 86),(R (R (R Z7762 u64 64) u92 92) u128 128),Z762⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5446 u86 86),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R Z2456 u64 64),Z6120,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7244,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1009,Z4636,Z1009,Z1009⟩,⟨Z1889,Z5610,Z1889,Z1889⟩,⟨Z2645,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2645,Z2645⟩,⟨Z3455,(R (R (R Z7342 u16 16) u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3722,(R (R Z7485 u64 64) u128 128),(R u1 Z200 1)⟩,⟨Z1290,Z5253,Z1290,Z1290⟩,⟨(R u72 Z2084 72),Z5760,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2834,(R Z6936 u92 92),Z2834,Z2834⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4189,(R (R Z7642 u64 64) u128 128),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u12 Z1425 12),Z5353,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u107 Z2276 107),Z5835,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2987,(R Z7138 u30 30),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4480,(R Z7788 u30 30),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1675 u128 128),(R Z5472 u86 86),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2510 113),(R (R Z6255 u16 16) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3193,(R (R Z7271 u64 64) u128 128),Z3193,Z3193⟩⟩,⟨⟨Z1042,(R Z4678 u106 106),Z1042,Z1042⟩,⟨Z1950,(R Z5632 u106 106),Z1950,Z1950⟩,⟨Z2668,Z6724,Z2668,Z2668⟩,⟨Z3531,(R (R Z7366 u16 16) u30 30),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3591,Z7399,(R u65 Z30 65)⟩,⟨(R Z1119 u30 30),Z4708,(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨Z1987,Z5667,Z1987,Z1987⟩,⟨(R u113 Z2719 113),(R Z6820 u30 30),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3774,Z7558,(R u23 Z320 23)⟩,⟨Z1339,Z5284,Z1339,Z1339⟩,⟨Z2176,Z5780,Z2176,Z2176⟩,⟨(R Z2865 u64 64),Z6974,(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4234,(R (R Z7672 u64 64) u128 128),(R Z559 u76 76)⟩,⟨(R u29 Z1573 29),Z5393,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 Z2325 109),(R Z5858 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u107 Z3035 107),Z7191,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨Z960,(R Z4568 u106 106),Z7834,Z960⟩,⟨Z1780,(R Z5492 u86 86),Z1780,Z1780⟩,⟨(R u49 Z2531 49),(R Z6366 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3258 u128 128),(R Z7305 u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3637,Z7426,(R u65 Z65 65)⟩,⟨(R u23 Z1167 23),Z5207,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2022,Z5686,Z2022,Z2022⟩,⟨Z2768,Z6864,Z2768,Z2768⟩⟩,⟨⟨(R u72 Z389 72),Z3848,(R Z7592 u92 92),(R u72 Z389 72)⟩,⟨Z1362,(R Z5302 u106 106),Z1362,Z1362⟩,⟨(R u107 Z2226 107),Z5800,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z2891 u128 128),(R Z7004 u30 30),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z4331 u86 86),Z7728,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u23 Z1589 23),(R Z5431 u86 86),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u109 Z2358 109),Z6034,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3099 u128 128),Z7225,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z997,(R Z4600 u106 106),Z997,Z997⟩,⟨Z1850,(R Z5508 u86 86),Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R (R Z6492 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3373,(R Z7326 u16 16),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3686,(R Z7451 u92 92),(R u65 Z128 65)⟩,⟨(R Z1227 u8 8),Z5240,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2060,Z5703,Z2060,Z2060⟩,⟨(R u23 Z2796 23),(R (R Z6916 u64 64) u128 128),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u72 Z405 72),Z3877,Z7618,(R u72 Z405 72)⟩,⟨Z1412,(R (R Z5321 u86 86) u106 106),Z1412,Z1412⟩,⟨(R u43 Z2243 43),Z5821,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2959,(R Z7056 u16 16),Z2959,Z2959⟩⟩,⟨⟨Z774,Z4430,(R (R (R Z7768 u64 64) u92 92) u128 128),Z774⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5450 u86 86),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2479,Z6174,Z2479,Z2479⟩,⟨(R u109 Z3143 109),(R Z7249 u92 92),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1021,(R Z4650 u106 106),Z1021,Z1021⟩,⟨(R u45 Z1910 45),Z5614,(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2651,Z6638,Z2651,Z2651⟩,⟨Z3462,(R Z7350 u16 16),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3737,(R Z7492 u30 30),(R u65 Z227 65)⟩,⟨Z1304,Z5257,Z1304,Z1304⟩,⟨(R u72 Z2088 72),Z5764,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R Z2838 u87 87),Z6942,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4202,(R Z7647 u92 92),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1430 12),Z5360,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2300 45),(R Z5839 u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2995 u106 106),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩,⟨⟨Z883,(R Z4492 u106 106),(R (R (R Z7793 u30 30) u64 64) u128 128),Z883⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5476 u86 86),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R Z6281 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3204,Z7279,Z3204,Z3204⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R Z4682 u106 106),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1959,(R Z5638 u106 106),Z1959,Z1959⟩,⟨Z2673,(R Z6774 u16 16),Z2673,Z2673⟩,⟨Z3546,(R Z7373 u16 16),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3596,(R (R Z7410 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R u23 Z1152 23),Z4724,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1991,Z5671,Z1991,Z1991⟩,⟨Z2731,Z6831,Z2731,Z2731⟩⟩,⟨⟨(R u72 Z333 72),Z3799,Z7570,(R u72 Z333 72)⟩,⟨Z1343,Z5289,Z1343,Z1343⟩,⟨(R u43 Z2210 43),Z5784,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2870,(R Z6983 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4246,(R (R Z7684 u64 64) u128 128),(R (R u12 Z586 12) u16 16)⟩,⟨(R u23 Z1577 23),Z5399,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨Z2329,(R Z5862 u106 106),Z2329,Z2329⟩,⟨(R u107 Z3044 107),Z7198,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z984 u87 87),Z4572,(R (R Z7847 u64 64) u128 128),(R Z984 u87 87)⟩,⟨(R u43 Z1789 43),(R (R Z5496 u86 86) u106 106),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),(R (R Z6446 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3263,(R (R Z7311 u16 16) u30 30),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3653,Z7432,(R u65 Z69 65)⟩,⟨(R u23 Z1172 23),(R Z5213 u86 86),(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2043,Z5690,Z2043,Z2043⟩,⟨Z2777,(R Z6891 u92 92),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z393 72),Z3858,(R Z7597 u30 30),(R u72 Z393 72)⟩,⟨Z1384,Z5306,Z1384,Z1384⟩,⟨(R u107 Z2230 107),(R Z5804 u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R Z4344 u86 86),(R (R Z7736 u30 30) u92 92),(R (R Z746 u13 13) u16 16)⟩,⟨Z1604,(R (R Z5437 u86 86) u106 106),Z1604,Z1604⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6062 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7229 u30 30),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z1001,Z4616,Z1001,Z1001⟩,⟨Z1859,(R Z5592 u106 106),Z1859,Z1859⟩,⟨(R u113 Z2614 113),(R Z6545 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3433,(R Z7330 u16 16),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3710,(R Z7456 u30 30),(R u12 Z161 12)⟩,⟨(R u72 Z1247 72),Z5244,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2076,Z5707,Z2076,Z2076⟩,⟨(R u23 Z2807 23),(R (R Z6922 u16 16) u92 92),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,Z7628,(R u65 Z434 65)⟩,⟨Z1417,(R Z5325 u86 86),Z1417,Z1417⟩,⟨(R u43 Z2247 43),(R Z5825 u106 106),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2968,(R Z7086 u30 30),Z2968,Z2968⟩⟩,⟨⟨(R u72 Z812 72),Z4450,(R Z7777 u30 30),(R u72 Z812 72)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5464 u86 86),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R Z2485 u128 128),(R Z6198 u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3179 u64 64),(R Z7253 u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1028,Z4664,Z1028,Z1028⟩,⟨(R u109 Z1925 109),Z5620,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2659,Z6677,Z2659,Z2659⟩,⟨Z3467,(R (R Z7356 u16 16) u92 92),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3756,Z7506,(R u65 Z239 65)⟩,⟨Z1309,(R Z5271 u106 106),Z1309,Z1309⟩,⟨Z2092,(R Z5768 u106 106),Z2092,Z2092⟩,⟨Z2843,(R (R Z6958 u64 64) u128 128),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4214,(R Z7652 u30 30),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨Z1435,Z5375,Z1435,Z1435⟩,⟨(R u45 Z2309 45),Z5843,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2999,(R Z7173 u16 16),Z2999,Z2999⟩⟩,⟨⟨Z907,Z4502,Z7805,Z907⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5480 u86 86),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z6304,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R Z3208 u128 128),Z7288,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z4686 u106 106),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1966,(R Z5642 u106 106),Z1966,Z1966⟩,⟨Z2677,Z6781,Z2677,Z2677⟩,⟨Z3559,(R Z7379 u16 16),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40184 ok40184)

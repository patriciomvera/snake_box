import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s33794 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3293461) (lf 90119) (lf 90119)) (node (lf 3959676955) (lf 954873077803057180) (lf 3959676955) (lf 3959676955)) (node (lf 1630279) (lf 129752305074196) (lf 1630279) (lf 1630279)) (lf 15638241477)) (node (node (lf 84122371432583) (lf 3359063) (lf 84122371432583) (lf 84122371432583)) (node (lf 1035920284480454790) (lf 138551887888456) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130306155323595) (lf 130853024677926) (lf 130306155323595) (lf 130306155323595)) (lf 68727060930605)) (node (node (lf 43432789794827) (lf 10201096216) (lf 43432789794827) (lf 43432789794827)) (node (lf 1400975) (lf 1044957720103157796) (lf 1400975) (lf 1400975)) (lf 134705007206549) (lf 1974505)) (node (node (lf 46731190542357) (lf 17046683683) (lf 46731190542357) (lf 46731190542357)) (node (lf 7986470969) (lf 13959757832) (lf 7986470969) (lf 7986470969)) (lf 2056403) (lf 8523833403))) (node (node (node (lf 7158066364012550996100) (lf 3522847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10551960982613777399822) (lf 10603986974) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12101532535098123534404) (lf 12349341752) (lf 12101532535098123534404) (lf 12101532535098123534404)) (lf 15638257831)) (node (node (lf 7379382255801213173892) (lf 3309923) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342766217) (lf 139652204838996) (lf 11342766217) (lf 11342766217)) (node (lf 8117504253868195217548) (lf 104465550524466) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 130307497500845)) (node (node (lf 13892706443) (lf 10603487262) (lf 13892706443) (lf 13892706443)) (node (lf 1974445) (lf 1044957721445335096) (lf 1974445) (lf 1974445)) (lf 1777875) (lf 68727329169461)) (node (node (lf 954846693886673028) (lf 1134986279256293392) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638576115755) (lf 1062937482385784844) (lf 34638576115755) (lf 34638576115755)) (lf 14832804045) (lf 1711436585663037532))) (node (node (node (lf 10000375941) (lf 3326251) (lf 10000375941) (lf 10000375941)) (node (lf 10805821592) (lf 98967589650476) (lf 10805821592) (lf 10805821592)) (node (lf 128107668971721) (lf 91270471270436) (lf 128107668971721) (lf 128107668971721)) (lf 15638257865)) (node (node (lf 11476885643) (lf 3506545) (lf 11476885643) (lf 11476885643)) (node (lf 1400875) (lf 14161117196) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297806) (lf 13960200254) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 132507192058063)) (node (node (lf 88520417992841) (lf 13087637548) (lf 88520417992841) (lf 88520417992841)) (node (lf 8929061900174174208146) (lf 116012436979780) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 6510288981) (lf 16443416757)) (node (node (lf 711652314142883974) (lf 918817891967795224) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341855) (lf 81373390077966) (lf 8523341855) (lf 8523341855)) (lf 876645) (lf 2089213))) (node (node (node (lf 13355835527) (lf 3457353) (lf 13355835527) (lf 13355835527)) (node (lf 99517413531813) (lf 131953475846196) (lf 99517413531813) (lf 99517413531813)) (node (lf 13758980235) (lf 134151425392676) (lf 13758980235) (lf 13758980235)) (lf 16040960235)) (node (node (lf 112709673787531) (lf 3473789) (lf 112709673787531) (lf 112709673787531)) (node (lf 59926403915789) (lf 116009618112550) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080978823360118928) (lf 134156257230956) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 202317723713640)) (node (node (lf 1204243) (lf 13691543628) (lf 1204243) (lf 1204243)) (node (lf 99517816152213) (lf 7231862342004387381256) (lf 99517816152213) (lf 99517816152213)) (lf 1007699) (lf 2023657)) (node (node (lf 101715631349909) (lf 10603446300) (lf 101715631349909) (lf 101715631349909)) (node (lf 97926681079912863791333380) (lf 747685509006147604) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1990819) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3522841) (lf 1204357) (lf 1204357)) (node (lf 12550627475) (lf 1080980466318344220) (lf 12550627475) (lf 12550627475)) (node (lf 6912794631) (lf 11007164452) (lf 6912794631) (lf 6912794631)) (lf 15906676901)) (node (node (lf 110512261111943) (lf 3490139) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727112241189) (lf 13690994764) (lf 57727112241189) (lf 57727112241189)) (node (lf 130305886871693) (lf 1071971071664439334) (lf 130305886871693) (lf 130305886871693)) (lf 110016382146554406048989228)) (node (node (lf 9961593097067773902854) (lf 107214866432028) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 1958055) (lf 1004407181648838694) (lf 1958055) (lf 1958055)) (lf 9003002018649834406036) (lf 7852679219)) (node (node (lf 46732801187861) (lf 954873085252239432) (lf 46732801187861) (lf 46732801187861)) (node (lf 7986470951) (lf 134149546344456) (lf 7986470951) (lf 7986470951)) (lf 2056347) (lf 16980598971))) (node (node (node (lf 2483101701) (lf 3260709) (lf 2483101701) (lf 2483101701)) (node (lf 105014166282395) (lf 9371900839435329765406) (lf 105014166282395) (lf 105014166282395)) (node (lf 114912455614661) (lf 13154648132) (lf 114912455614661) (lf 114912455614661)) (lf 9076870068535266164902)) (node (node (lf 7379454317793767399556) (lf 3309929) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 138554572243056) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898083468) (lf 129754318340146) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 8855504637150434525356)) (node (node (lf 13892837519) (lf 900827138461597726) (lf 13892837519) (lf 13892837519)) (node (lf 11611218065) (lf 14161576004) (lf 11611218065) (lf 11611218065)) (lf 1777815) (lf 13724936101521842143284)) (node (node (lf 954862087250813060) (lf 98965710602256) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816351084699) (lf 93467883945996) (lf 102816351084699) (lf 102816351084699)) (lf 778319) (lf 16980484317))) (node (node (node (lf 13221666949) (lf 3391803) (lf 13221666949) (lf 13221666949)) (node (lf 303139) (lf 113261241024556) (lf 303139) (lf 303139)) (node (lf 8560262142083443769540) (lf 93469494558756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 15638241481)) (node (node (lf 15944059559947) (lf 3195253) (lf 15944059559947) (lf 15944059559947)) (node (lf 10994736881380117200906) (lf 950367282910494732) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 132505178595533) (lf 13960249412) (lf 132505178595533) (lf 132505178595533)) (lf 140203773485263)) (node (node (lf 114909770817679) (lf 12080930868) (lf 114909770817679) (lf 114909770817679)) (node (lf 31339638579221) (lf 7231754255613330292744) (lf 31339638579221) (lf 31339638579221)) (lf 6510288921) (lf 134705544077493)) (node (node (lf 10330573011789929414664) (lf 94568200896536) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 1098966279539032078) (lf 17114325151) (lf 17114325151)) (lf 1892581) (lf 3162371))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 125906229469349) (lf 112162668904506) (lf 125906229469349) (lf 125906229469349)) (node (lf 8634004080183119200394) (lf 8781695104366632828964) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846282987)) (node (node (lf 112711552868493) (lf 3383707) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234469) (lf 1310803) (lf 11611234469) (lf 11611234469)) (lf 680003) (lf 16175194349)) (node (node (lf 10403094675) (lf 14227767331) (lf 10403094675) (lf 10403094675)) (node (lf 134702591025317) (lf 91268592222216) (lf 134702591025317) (lf 134702591025317)) (lf 1007643) (lf 2007225)) (node (node (lf 119307817394313) (lf 12080021532) (lf 119307817394313) (lf 119307817394313)) (node (lf 125907840344261) (lf 114359947919380) (lf 125907840344261) (lf 125907840344261)) (lf 7315726437) (lf 3178765)))) (node (node (node (node (lf 1204359) (lf 3473693) (lf 1204359) (lf 1204359)) (node (lf 10478164980977407000588) (lf 92369580261406) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15503843527) (lf 828753601639153702) (lf 15503843527) (lf 15503843527)) (lf 9003074085041038983332)) (node (node (lf 92919001325701) (lf 3440993) (lf 92919001325701) (lf 92919001325701)) (node (lf 31338833158153) (lf 116562057658446) (lf 31338833158153) (lf 31338833158153)) (node (lf 130306960662733) (lf 104465013653546) (lf 130306960662733) (lf 130306960662733)) (lf 139104127639725)) (node (node (lf 87420906365063) (lf 116559171977244) (lf 87420906365063) (lf 87420906365063)) (node (lf 11476983951) (lf 122609506533418) (lf 11476983951) (lf 11476983951)) (lf 729159) (lf 16577880243)) (node (node (lf 99516071190675) (lf 1144026468625399884) (lf 99516071190675) (lf 99516071190675)) (node (lf 3825639449) (lf 78074720927756) (lf 3825639449) (lf 3825639449)) (lf 8389402717) (lf 16846315707))) (node (node (node (lf 4630618117) (lf 3211559) (lf 4630618117) (lf 4630618117)) (node (lf 8191075032088930599054) (lf 109962437656616) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 114912455614601) (lf 15973220462) (lf 114912455614601) (lf 114912455614601)) (lf 62129454227497)) (node (node (lf 5033271307) (lf 3162479) (lf 5033271307) (lf 5033271307)) (node (lf 101716168319113) (lf 1004392885984198664) (lf 101716168319113) (lf 101716168319113)) (node (lf 12322920488879339945998) (lf 107764488110136) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 1957999)) (node (node (lf 1224988445433233416) (lf 1134996726899245086) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 7718002739) (lf 15571083368) (lf 7718002739) (lf 7718002739)) (lf 1827015) (lf 139104664576213)) (node (node (lf 188435) (lf 113259361976336) (lf 188435) (lf 188435)) (node (lf 1126004372998078618) (lf 107761535320076) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 2089183) (lf 14093884496544902398014))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 1368227) (lf 138550008840236) (lf 1368227) (lf 1368227)) (node (lf 8560262142083443769480) (lf 936849888569131044) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16175145129)) (node (node (lf 24740957921293) (lf 3252619) (lf 24740957921293) (lf 24740957921293)) (node (lf 129205167038635) (lf 1004396184921784334) (lf 129205167038635) (lf 129205167038635)) (node (lf 132505178595473) (lf 15570960488) (lf 132505178595473) (lf 132505178595473)) (lf 17114718439)) (node (node (lf 10805715085) (lf 12483584058) (lf 10805715085) (lf 10805715085)) (node (lf 64324987412501) (lf 738678308946083848) (lf 64324987412501) (lf 64324987412501)) (lf 14564368537) (lf 1040503)) (node (node (lf 10330573028832560971784) (lf 112160387203096) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 614467) (lf 101164599672846) (lf 614467) (lf 614467)) (lf 1876131) (lf 3285391))) (node (node (node (lf 22541666230281) (lf 3457359) (lf 22541666230281) (lf 22541666230281)) (node (lf 6641602578041397330052) (lf 131953878499386) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 59928551661581) (lf 101166210285606) (lf 59928551661581) (lf 59928551661581)) (lf 9224444023324234301610)) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125925) (lf 14161674400) (lf 130303739125925) (lf 130303739125925)) (lf 1728707) (lf 1974511)) (node (node (lf 7748434236364146507923) (lf 1335392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 93467615510536) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 1810635) (lf 1777849)) (node (node (lf 7969714099905612644488) (lf 13422362652) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 125907571875973) (lf 7231862348601457147924) (lf 125907571875973) (lf 125907571875973)) (lf 7852630117) (lf 3375377)))) (node (node (node (node (lf 1335435) (lf 3408159) (lf 1335435) (lf 1335435)) (node (lf 1279072873654419468) (lf 109961766567966) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1646665) (lf 1062940782262845478) (lf 1646665) (lf 1646665)) (lf 7449927719)) (node (node (lf 110511187435657) (lf 3539297) (lf 110511187435657) (lf 110511187435657)) (node (lf 11342766245) (lf 139651802185806) (lf 11342766245) (lf 11342766245)) (node (lf 121509793800333) (lf 129753781469226) (lf 121509793800333) (lf 121509793800333)) (lf 139104396091597)) (node (node (lf 113810124972175) (lf 138551552344092) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040386703) (lf 14966734898) (lf 16040386703) (lf 16040386703)) (lf 974919) (lf 68727329415253)) (node (node (lf 117108257235077) (lf 684626310076760080) (lf 117108257235077) (lf 117108257235077)) (node (lf 12416622745) (lf 7231790286609372577804) (lf 12416622745) (lf 12416622745)) (lf 6241820701) (lf 14020088513050675347548))) (node (node (node (lf 9463472261) (lf 3162411) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 11275075624) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455598217) (lf 129756332032108) (lf 114912455598217) (lf 114912455598217)) (lf 108807456308923179341512744)) (node (node (lf 11476770955) (lf 3408241) (lf 11476770955) (lf 11476770955)) (node (lf 15637881001) (lf 1004407179635572744) (lf 15637881001) (lf 15637881001)) (node (lf 114912858267791) (lf 130854232637496) (lf 114912858267791) (lf 114912858267791)) (lf 13503584177088541573222)) (node (node (lf 149534722326536) (lf 13087604776) (lf 149534722326536) (lf 149534722326536)) (node (lf 133602810945683) (lf 16376291444) (lf 133602810945683) (lf 133602810945683)) (lf 1630359) (lf 16980549845)) (node (node (lf 10671562903) (lf 138548129792016) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 130851279847436) (lf 1564735) (lf 1564735)) (lf 1585320401457348696) (lf 17114816751))) (node (node (node (lf 10134560903) (lf 3260741) (lf 10134560903) (lf 10134560903)) (node (lf 29140078370853) (lf 112162266251316) (lf 29140078370853) (lf 29140078370853)) (node (lf 7181295691) (lf 13959987236) (lf 7181295691) (lf 7181295691)) (lf 7449976939)) (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 14161182740) (lf 1417261) (lf 1417261)) (node (lf 132505178546321) (lf 129757942218856) (lf 132505178546321) (lf 132505178546321)) (lf 1974385)) (node (node (lf 114909770817673) (lf 1135014320964337722) (lf 114909770817673) (lf 114909770817673)) (node (lf 64324987297813) (lf 1044923083607834632) (lf 64324987297813) (lf 64324987297813)) (lf 761931) (lf 2023655)) (node (node (lf 88520954929289) (lf 131951596797976) (lf 88520954929289) (lf 88520954929289)) (node (lf 1613893) (lf 127552879132686) (lf 1613893) (lf 1613893)) (lf 1990891) (lf 3350935))) (node (node (node (lf 79790579942186610048679940) (lf 3391829) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8412526040113556504708) (lf 113263120072776) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12249124504285601153036) (lf 107763280150566) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 68726792478765)) (node (node (lf 1171471) (lf 9664225296) (lf 1171471) (lf 1171471)) (node (lf 130303739076749) (lf 1004393987374891044) (lf 130303739076749) (lf 130303739076749)) (lf 64327135043605) (lf 16175177937)) (node (node (lf 29139004465171) (lf 16107044931) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228325427) (lf 936849886690082824) (lf 4228325427) (lf 4228325427)) (lf 1827019) (lf 8523849851)) (node (node (lf 7969822190145161560200) (lf 786460) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 7822338331541218279556) (lf 101165002326036) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7852564517) (lf 3522833))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408153) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10671579283) (lf 1135017065582231580) (lf 10671579283) (lf 10671579283)) (node (lf 5302198343) (lf 134150351650836) (lf 5302198343) (lf 5302198343)) (lf 15638241445)) (node (node (lf 110510650499207) (lf 3424599) (lf 110510650499207) (lf 110510650499207)) (node (lf 1384489) (lf 139651399532616) (lf 1384489) (lf 1384489)) (node (lf 114912724082829) (lf 134151559610406) (lf 114912724082829) (lf 114912724082829)) (lf 62129722466349)) (node (node (lf 43432789794823) (lf 13087473688) (lf 43432789794823) (lf 43432789794823)) (node (lf 1958059) (lf 1004403883113906214) (lf 1958059) (lf 1958059)) (lf 134704470204565) (lf 16175145169)) (node (node (lf 46732801155093) (lf 17046986878) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228276263) (lf 127552476479496) (lf 4228276263) (lf 4228276263)) (lf 1728667) (lf 17114833147))) (node (node (node (lf 1089541) (lf 3178789) (lf 1089541) (lf 1089541)) (node (lf 10551960982613777367054) (lf 131951999451166) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12101460469257547055112) (lf 1044936279357980728) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 16040911047)) (node (node (lf 7379454313395251101828) (lf 3342691) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637749927) (lf 16107044960) (lf 15637749927) (lf 15637749927)) (node (lf 8707800064226900869260) (lf 107764085456946) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 139104127393965)) (node (node (lf 10671480967) (lf 10940039198) (lf 10671480967) (lf 10671480967)) (node (lf 1384593) (lf 1071979319209607224) (lf 1384593) (lf 1384593)) (lf 1827033) (lf 13724936101522781798452)) (node (node (lf 954862087250813074) (lf 86871082516496) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11585104751532957909018) (lf 90169349013516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16980353237) (lf 16980599029))) (node (node (node (lf 11074117765) (lf 3391789) (lf 11074117765) (lf 11074117765)) (node (lf 10805821584) (lf 102266124582956) (lf 10805821584) (lf 10805821584)) (node (lf 119311039013001) (lf 936839992964333604) (lf 119311039013001) (lf 119311039013001)) (lf 15638257833)) (node (node (lf 13624500363) (lf 3359091) (lf 13624500363) (lf 13624500363)) (node (lf 10994520700901422022666) (lf 14966423564) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 8781650092566125265038) (lf 127556100358206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16175194343)) (node (node (lf 9731956873) (lf 918841537910636588) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376418857106) (lf 129756533751916) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 5973385289) (lf 139104664461525)) (node (node (lf 1253401) (lf 1080947480969052184) (lf 1253401) (lf 1253401)) (node (lf 12819325087) (lf 10738581518) (lf 12819325087) (lf 12819325087)) (lf 876647) (lf 2089201))) (node (node (node (lf 11208417415) (lf 3539273) (lf 11208417415) (lf 11208417415)) (node (lf 95119098552453) (lf 138550545711156) (lf 95119098552453) (lf 95119098552453)) (node (lf 15772278987) (lf 1044949473765949476) (lf 15772278987) (lf 15772278987)) (lf 16846266603)) (node (node (lf 112711552835723) (lf 3506557) (lf 112711552835723) (lf 112711552835723)) (node (lf 1351139264859291684) (lf 122606687879206) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1080978823360086160) (lf 9003074065242245660740) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 202317723697256)) (node (node (lf 3422724115) (lf 13690830915) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573477) (lf 8560027915313891016712) (lf 134702322573477) (lf 134702322573477)) (lf 679963) (lf 2023609)) (node (node (lf 119307817394325) (lf 11274616860) (lf 119307817394325) (lf 119307817394325)) (node (lf 97926681115941660810297348) (lf 801728704534691860) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1597603) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3375389) (lf 1335429) (lf 1335429)) (node (lf 12550627467) (lf 1135023662652096540) (lf 12550627467) (lf 12550627467)) (node (lf 13893181639) (lf 114360216453156) (lf 13893181639) (lf 13893181639)) (lf 16443547845)) (node (node (lf 84122371432581) (lf 3318163) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833174537) (lf 131955086458956) (lf 31338833174537) (lf 31338833174537)) (node (lf 121510062301381) (lf 8781695105466144456742) (lf 121510062301381) (lf 121510062301381)) (lf 132507057873101)) (node (node (lf 87420906365067) (lf 1335324) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564815) (lf 1044957720237375526) (lf 1564815) (lf 1564815)) (lf 9002984002601856041108) (lf 111830139851395719213236274)) (node (node (lf 83418980732527781374738436) (lf 1135017070347386952) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11437512781245633052694) (lf 8560145008904202862600) (lf 11437512781245633052694) (lf 11437512781245633052694)) (lf 9224371956932425629850) (lf 17114816755))) (node (node (node (lf 4630585349) (lf 3309861) (lf 4630585349) (lf 4630585349)) (node (lf 88521357582479) (lf 94569274638376) (lf 88521357582479) (lf 88521357582479)) (node (lf 128106595147973) (lf 1704096) (lf 128106595147973) (lf 128106595147973)) (lf 1908841)) (node (node (lf 1138699) (lf 3342697) (lf 1138699) (lf 1138699)) (node (lf 12416524453) (lf 139654083887216) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 130853829984306) (lf 1695823) (lf 1695823)) (lf 9298240007368015970476)) (node (node (lf 7600770206283894702214) (lf 918841536971112478) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 131952939434128) (lf 1728720) (lf 131952939434128) (lf 131952939434128)) (lf 1728711) (lf 16980549875)) (node (node (lf 1237015) (lf 102264245534736) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 97865930522636) (lf 138001260109995) (lf 138001260109995)) (lf 1040479) (lf 1139548161054703836))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 319523) (lf 116559775957036) (lf 319523) (lf 319523)) (node (lf 7969930299079227113608) (lf 97867541135396) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15638241449)) (node (node (lf 24740152582155) (lf 3228021) (lf 24740152582155) (lf 24740152582155)) (node (lf 12550774955) (lf 116012436520972) (lf 12550774955) (lf 12550774955)) (node (lf 114912858316945) (lf 127556503011396) (lf 114912858316945) (lf 114912858316945)) (lf 17114718443)) (node (node (lf 14026940559) (lf 12080144436) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864371) (lf 78074452492296) (lf 64325255864371) (lf 64325255864371)) (lf 5973286937) (lf 9298262528114529304756)) (node (node (lf 10330573028832560988180) (lf 98966247473176) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139650796044446) (lf 90169483231246) (lf 139650796044446) (lf 139650796044446)) (lf 1925349) (lf 3195139))) (node (node (node (lf 22541666164743) (lf 3490125) (lf 22541666164743) (lf 22541666164743)) (node (lf 99517413499013) (lf 113262180548666) (lf 99517413499013) (lf 99517413499013)) (node (lf 1679437) (lf 93469628776486) (lf 1679437) (lf 1679437)) (lf 16040943819)) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 11611234445) (lf 1728672) (lf 11611234445) (lf 11611234445)) (lf 942163) (lf 132507192074449)) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 8560036922513145774088) (lf 134702322458773) (lf 134702322458773)) (lf 104576584825608356753915930) (lf 16443580601)) (node (node (lf 119309428072601) (lf 1080962874132037660) (lf 119309428072601) (lf 119309428072601)) (node (lf 112713432342661) (lf 1062937482922655764) (lf 112713432342661) (lf 112713432342661)) (lf 7852597349) (lf 3244301)))) (node (node (node (node (lf 1335431) (lf 3490077) (lf 1335431) (lf 1335431)) (node (lf 1279072873654468628) (lf 94568603549726) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 13893165191) (lf 11141382182) (lf 13893165191) (lf 13893165191)) (lf 7449944167)) (node (node (lf 110511187370117) (lf 3473761) (lf 110511187370117) (lf 110511187370117)) (node (lf 57728185999397) (lf 13825212494) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510062301325) (lf 107763548586026) (lf 121510062301325) (lf 121510062301325)) (lf 130307900154029)) (node (node (lf 9731956871) (lf 116561319460892) (lf 9731956871) (lf 9731956871)) (node (lf 16040583339) (lf 1071979318270083114) (lf 16040583339) (lf 16040583339)) (lf 974937) (lf 16846315699)) (node (node (lf 117108257235091) (lf 116561319559252) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825541145) (lf 8707502790911056789516) (lf 3825541145) (lf 3825541145)) (lf 6510321693) (lf 16846250171))) (node (node (node (lf 2483200005) (lf 3227943) (lf 2483200005) (lf 2483200005)) (node (lf 8191210140627843104918) (lf 112161460944936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 128106595147913) (lf 16375873652) (lf 128106595147913) (lf 128106595147913)) (lf 62129453998121)) (node (node (lf 2885804043) (lf 3285391) (lf 2885804043) (lf 2885804043)) (node (lf 128105521160357) (lf 1004393985495842824) (lf 128105521160357) (lf 128105521160357)) (node (lf 12322920488879339913230) (lf 13960151096) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 69826572574799)) (node (node (lf 1224988445433233416) (lf 1135014319085289502) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 63225878437907) (lf 15839420524) (lf 63225878437907) (lf 63225878437907)) (lf 2023647) (lf 139104664576181)) (node (node (lf 253975) (lf 116557896908816) (lf 253975) (lf 253975)) (node (lf 1126004372998013082) (lf 13959790604) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1826975) (lf 14093884496544365527102))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 1400995) (lf 139649520484396) (lf 1400995) (lf 1400995)) (node (lf 8560262142083443753096) (lf 8560118002699601379364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132506789159081)) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 12550758539) (lf 14161133582) (lf 12550758539) (lf 12550758539)) (node (lf 132505178579145) (lf 15839395948) (lf 132505178579145) (lf 132505178579145)) (lf 16040911055)) (node (node (lf 114909770817677) (lf 13087752250) (lf 114909770817677) (lf 114909770817677)) (node (lf 31339638464533) (lf 747685508200841224) (lf 31339638464533) (lf 31339638464533)) (lf 1777865) (lf 974951)) (node (node (lf 88520954929301) (lf 113259898847256) (lf 88520954929301) (lf 88520954929301)) (node (lf 1614019) (lf 104463134605326) (lf 1614019) (lf 1614019)) (lf 1925351) (lf 3293443))) (node (node (node (lf 40133852274697) (lf 3490127) (lf 40133852274697) (lf 40133852274697)) (node (lf 8412526040113757855906) (lf 138550948364346) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12249124504285601153092) (lf 936849888703348774) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 1941613)) (node (node (lf 918828891648401546) (lf 1597475) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11611185293) (lf 14966980768) (lf 11611185293) (lf 11611185293)) (lf 1990867) (lf 16175177961)) (node (node (lf 1220629) (lf 1597536) (lf 1220629) (lf 1220629)) (node (lf 9002839869819446395028) (lf 97865662087176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2056413) (lf 15638143161)) (node (node (lf 7969822190145161576596) (lf 13690830876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 125908377247941) (lf 91269397528596) (lf 125908377247941) (lf 125908377247941)) (lf 7315693637) (lf 3440913)))) (node (node (node (node (lf 1597579) (lf 3440927) (lf 1597579) (lf 1597579)) (node (lf 1302559) (lf 112160789856286) (lf 1302559) (lf 1302559)) (node (lf 57729259987013) (lf 11409817642) (lf 57729259987013) (lf 57729259987013)) (lf 16040927463)) (node (node (lf 110512261177481) (lf 3162467) (lf 110512261177481) (lf 110512261177481)) (node (lf 101716168335525) (lf 14227865684) (lf 101716168335525) (lf 101716168335525)) (node (lf 130305886822541) (lf 130853293113386) (lf 130305886822541) (lf 130305886822541)) (lf 132507057627309)) (node (node (lf 13892722831) (lf 139651063988252) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176328683662) (lf 12348710968) (lf 1071961176328683662) (lf 1071961176328683662)) (lf 581655) (lf 68727329415221)) (node (node (lf 117110136316053) (lf 83572547584016) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416524441) (lf 738678309214519308) (lf 12416524441) (lf 12416524441)) (lf 8389369933) (lf 1711436586065756268))) (node (node (node (lf 10000343173) (lf 3195179) (lf 10000343173) (lf 10000343173)) (node (lf 88521357598865) (lf 131952670539816) (lf 88521357598865) (lf 88521357598865)) (node (lf 128107668906181) (lf 134154378543220) (lf 128107668906181) (lf 128107668906181)) (lf 13282128667113555558440)) (node (node (lf 13624254603) (lf 3441009) (lf 13624254603) (lf 13624254603)) (node (lf 15637749897) (lf 1044957718224109576) (lf 15637749897) (lf 15637749897)) (node (lf 131405532684431) (lf 134152767569976) (lf 131405532684431) (lf 131405532684431)) (lf 13503521126143666995278)) (node (node (lf 79724190736521) (lf 11543085091) (lf 79724190736521) (lf 79724190736521)) (node (lf 837768498751226002) (lf 16376389748) (lf 837768498751226002) (lf 837768498751226002)) (lf 2023575) (lf 16980549813)) (node (node (lf 10268893319) (lf 139647641436176) (lf 10268893319) (lf 10268893319)) (node (lf 4228341791) (lf 134149814779916) (lf 4228341791) (lf 4228341791)) (lf 193520556818524) (lf 17114816703))) (node (node (node (lf 11208302727) (lf 3293509) (lf 11208302727) (lf 11208302727)) (node (lf 88255274414894044227608610) (lf 113261777895476) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 5302214667) (lf 127554355527716) (lf 5302214667) (lf 5302214667)) (lf 7315742795)) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 14966489108) (lf 24741897609229) (lf 24741897609229)) (node (lf 1080978823360118984) (lf 130857453863016) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 62129856946281)) (node (node (lf 14026940553) (lf 13423108168) (lf 14026940553) (lf 14026940553)) (node (lf 101716973740197) (lf 1062937482117349384) (lf 101716973740197) (lf 101716973740197)) (lf 1007709) (lf 17114783987)) (node (node (lf 101715631349911) (lf 138548666662936) (lf 101715631349911) (lf 101715631349911)) (node (lf 46734412161093) (lf 129751902421006) (lf 46734412161093) (lf 46734412161093)) (lf 1925315) (lf 3514795))) (node (node (node (lf 79791760533807327459983364) (lf 3424597) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144904496058220550) (lf 116561655005256) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 100344827939107644646129676) (lf 13960003622) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 68727060930661)) (node (node (lf 17043571204107) (lf 13087408144) (lf 17043571204107) (lf 17043571204107)) (node (lf 1062944631225090188) (lf 1004403882979688484) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 102762974726248130400632900) (lf 1974509)) (node (node (lf 46731190509587) (lf 16107724912) (lf 46731190509587) (lf 46731190509587)) (node (lf 3825623079) (lf 8560117987306438590472) (lf 3825623079) (lf 3825623079)) (lf 2056415) (lf 8389615731)) (node (node (lf 1269787) (lf 16107044892) (lf 1269787) (lf 1269787)) (node (lf 8412634141899923931268) (lf 107762072190996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6778560549) (lf 3522835))))) (node (node (node (node (node (lf 1106053) (lf 3424537) (lf 1106053) (lf 1106053)) (node (lf 10671579275) (lf 954875276826345500) (lf 10671579275) (lf 10671579275)) (node (lf 6912860231) (lf 747687708834709540) (lf 6912860231) (lf 6912860231)) (lf 16443613413)) (node (node (lf 92919001325703) (lf 3359067) (lf 92919001325703) (lf 92919001325703)) (node (lf 31338833174565) (lf 113263388508236) (lf 31338833174565) (lf 31338833174565)) (node (lf 130305886871749) (lf 1044949473900167206) (lf 130305886871749) (lf 130305886871749)) (lf 68726792429645)) (node (node (lf 9961376916589078724614) (lf 1135014318682636312) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1564839) (lf 14161330214) (lf 1564839) (lf 1564839)) (lf 9003002018649834406084) (lf 1974481)) (node (node (lf 29139004465157) (lf 17046683715) (lf 29139004465157) (lf 29139004465157)) (node (lf 4228276247) (lf 129751499767816) (lf 4228276247) (lf 4228276247)) (lf 2056395) (lf 16980599027))) (node (node (node (lf 872488965) (lf 3195173) (lf 872488965) (lf 872488965)) (node (lf 88521357615255) (lf 138549069316126) (lf 88521357615255) (lf 88521357615255)) (node (lf 12101532535098123534344) (lf 1062950677867495480) (lf 12101532535098123534344) (lf 12101532535098123534344)) (lf 16577781927)) (node (node (lf 7379454317793297612932) (lf 3178857) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 16912449632) (lf 101716168335497) (lf 101716168335497)) (node (lf 8707854109071898132620) (lf 13960101938) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 9298240007368016167116)) (node (node (lf 113810124955783) (lf 10603749406) (lf 113810124955783) (lf 113810124955783)) (node (lf 1974441) (lf 14161526846) (lf 1974441) (lf 1974441)) (lf 1777863) (lf 13724904574675183108148)) (node (node (lf 7822230218758660702340) (lf 92368640737296) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11585104751532957843482) (lf 7231862344203410636812) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16980353229) (lf 16980599021))) (node (node (node (lf 13221601413) (lf 3359031) (lf 13221601413) (lf 13221601413)) (node (lf 88521290481808) (lf 109962706092076) (lf 88521290481808) (lf 88521290481808)) (node (lf 128107132035209) (lf 8560036937906308562980) (lf 128107132035209) (lf 128107132035209)) (lf 128108608430249)) (node (node (lf 7453250302387237781643) (lf 3424627) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 10994736881380184383522) (lf 950363984375562252) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8781650092016033906830) (lf 129755123646526) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 17114734831)) (node (node (lf 114908697059465) (lf 1080971124496269356) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 130856850686062) (lf 1482805) (lf 1482805)) (lf 5973385241) (lf 139104664461493)) (node (node (lf 31337759285257) (lf 86871619387416) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325179) (lf 882793497424855054) (lf 17114325179) (lf 17114325179)) (lf 942183) (lf 2072817))) (node (node (node (lf 13356032135) (lf 3375437) (lf 13356032135) (lf 13356032135)) (node (lf 125905692598437) (lf 139650057355316) (lf 125905692598437) (lf 125905692598437)) (node (lf 13893197963) (lf 1062963872275464228) (lf 13893197963) (lf 13893197963)) (lf 15906726091)) (node (node (lf 95117487743109) (lf 3539325) (lf 95117487743109) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 122606956314666) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 1080978823225868432) (lf 132507192107241)) (node (node (lf 82814444134824463330082835) (lf 13691805772) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 8781388844198808289288) (lf 134702322573461) (lf 134702322573461)) (lf 1007691) (lf 16577798329)) (node (node (lf 101715094446217) (lf 954855485616750620) (lf 101715094446217) (lf 101715094446217)) (node (lf 97926681115943859833552900) (lf 10738630676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 8929278100447367282850) (lf 3293449)))) (node (node (node (node (lf 1597573) (lf 3391773) (lf 1597573) (lf 1597573)) (node (lf 837756402512576650) (lf 1135039055815114780) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15503794375) (lf 1044925284241702948) (lf 15503794375) (lf 15503794375)) (lf 16443547813)) (node (node (lf 92918464454789) (lf 3375457) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999399) (lf 138552156323916) (lf 57728185999399) (lf 57728185999399)) (node (lf 130306155323589) (lf 97867943788586) (lf 130306155323589) (lf 130306155323589)) (lf 132507057873069)) (node (node (lf 9731956875) (lf 1597468) (lf 9731956875) (lf 9731956875)) (node (lf 1958079) (lf 14161362986) (lf 1958079) (lf 1958079)) (lf 9003002017000365523092) (lf 16846332147)) (node (node (lf 83418980840614172431630340) (lf 1080976073842098252) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1515577) (lf 1044949471886901256) (lf 1515577) (lf 1515577)) (lf 6510321749) (lf 17114816747))) (node (node (node (lf 1409392645) (lf 3326245) (lf 1409392645) (lf 1409392645)) (node (lf 105014166282391) (lf 98967321215016) (lf 105014166282391) (lf 105014166282391)) (node (lf 110514274869385) (lf 15570567272) (lf 110514274869385) (lf 110514274869385)) (lf 57731273269289)) (node (node (lf 1006739467) (lf 3178861) (lf 1006739467) (lf 1006739467)) (node (lf 11342749833) (lf 139654889193596) (lf 11342749833) (lf 11342749833)) (node (lf 12322920488879339946054) (lf 134152364916786) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 9298226494919463764140)) (node (node (lf 1187857) (lf 954870333990141982) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1827024) (lf 1466419) (lf 1466419)) (lf 2023635) (lf 16443662549)) (node (node (lf 2080579607) (lf 109960827043856) (lf 2080579607) (lf 2080579607)) (node (lf 855786745484361882) (lf 101164465455116) (lf 855786745484361882) (lf 855786745484361882)) (lf 778271) (lf 2089087))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 352291) (lf 11543511084) (lf 352291) (lf 352291)) (node (lf 8560226109437932765320) (lf 8560090981101837107236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 128108474212521)) (node (node (lf 42333143932939) (lf 3277173) (lf 42333143932939) (lf 42333143932939)) (node (lf 11611234443) (lf 1062965519932293132) (lf 11611234443) (lf 11611234443)) (node (lf 132505178595529) (lf 129755526299716) (lf 132505178595529) (lf 132505178595529)) (lf 16040943823)) (node (node (lf 9731940489) (lf 13087703092) (lf 9731940489) (lf 9731940489)) (node (lf 29140480991253) (lf 720657313366704136) (lf 29140480991253) (lf 29140480991253)) (lf 14564368585) (lf 2023543)) (node (node (lf 84628054252196339615170568) (lf 102264782405656) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1597507) (lf 91268994875406) (lf 1597507) (lf 1597507)) (lf 1990885) (lf 3227907))) (node (node (node (lf 40133852209159) (lf 3359055) (lf 40133852209159) (lf 40133852209159)) (node (lf 125906229502117) (lf 116560715481146) (lf 125906229502117) (lf 125906229502117)) (node (lf 42336231399437) (lf 97867675353126) (lf 42336231399437) (lf 42336231399437)) (lf 16846250155)) (node (node (lf 774698310208405636) (lf 3441023) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15906218155) (lf 1826976) (lf 15906218155) (lf 15906218155)) (lf 679955) (lf 16175194345)) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 828761849185206420) (lf 8707610875103090622472) (lf 828761849185206420) (lf 828761849185206420)) (lf 1827037) (lf 1908953)) (node (node (lf 119309428007049) (lf 12482723868) (lf 119309428007049) (lf 119309428007049)) (node (lf 125908377215173) (lf 1071944682177413140) (lf 125908377215173) (lf 125908377215173)) (lf 7047258181) (lf 3293453)))) (node (node (node (node (lf 1597575) (lf 3522845) (lf 1597575) (lf 1597575)) (node (lf 1279072873654468620) (lf 98966650126366) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 15503777927) (lf 114360350670886) (lf 15503777927) (lf 15503777927)) (lf 7047274535)) (node (node (lf 110512261111941) (lf 3490145) (lf 110512261111941) (lf 110512261111941)) (node (lf 57727112224777) (lf 131955220676686) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323533) (lf 13960036394) (lf 130306155323533) (lf 130306155323533)) (lf 132507057823949)) (node (node (lf 113809185431687) (lf 13087014940) (lf 113809185431687) (lf 113809185431687)) (node (lf 16040419471) (lf 11946057778) (lf 16040419471) (lf 16040419471)) (lf 729111) (lf 9224480056519836713138)) (node (node (lf 117110136283283) (lf 138551552344160) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973658265) (lf 6051198665889813790732) (lf 101716973658265) (lf 101716973658265)) (lf 6241820749) (lf 2072701))) (node (node (node (lf 4630683653) (lf 3309863) (lf 4630683653) (lf 4630683653)) (node (lf 8191210140627843104910) (lf 113260972589096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 119311039013061) (lf 1062957274937262148) (lf 119311039013061) (lf 119311039013061)) (lf 13282160193960349040712)) (node (node (lf 9597722763) (lf 3342703) (lf 9597722763) (lf 9597722763)) (node (lf 128104447385737) (lf 14161084424) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858300615) (lf 127555697705016) (lf 114912858300615) (lf 114912858300615)) (lf 69826438324303)) (node (node (lf 149534722342924) (lf 1144021518340046878) (lf 149534722342924) (lf 149534722342924)) (node (lf 102816485367955) (lf 15839518828) (lf 102816485367955) (lf 102816485367955)) (lf 1826967) (lf 134706483601589)) (node (node (lf 188423) (lf 9664462864) (lf 188423) (lf 188423)) (node (lf 1126002723126591642) (lf 127552744914956) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1585320401457348696) (lf 14093884494345342271550))) (node (node (node (lf 2617368583) (lf 3195205) (lf 2617368583) (lf 2617368583)) (node (lf 1466531) (lf 102266661453876) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 104464611000356) (lf 1663051) (lf 1663051)) (lf 15638012073)) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772115115) (lf 116009215361044) (lf 15772115115) (lf 15772115115)) (node (lf 114912724066449) (lf 15973613678) (lf 114912724066449) (lf 114912724066449)) (lf 17114718415)) (node (node (lf 14026940557) (lf 918841538850160698) (lf 14026940557) (lf 14026940557)) (node (lf 64325255864357) (lf 10738532360) (lf 64325255864357) (lf 64325255864357)) (lf 14564270233) (lf 2023667)) (node (node (lf 84122774184073) (lf 116558433779736) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630403) (lf 107761669537806) (lf 1630403) (lf 1630403)) (lf 1990887) (lf 3318163))) (node (node (node (lf 40134926016521) (lf 3539279) (lf 40134926016521) (lf 40134926016521)) (node (lf 8412490009117514285188) (lf 139650460008506) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12249052438445024641036) (lf 8560118003799113007142) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 68727060930667)) (node (node (lf 918828891447050372) (lf 9663963152) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 15906218149) (lf 127557510103144) (lf 15906218149) (lf 15906218149)) (lf 1728659) (lf 132507057856721)) (node (node (lf 15944596496403) (lf 16107044899) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098977826827436180) (lf 8560090965708674318344) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1810587) (lf 1108019664322756792)) (node (node (lf 7969822186296669536392) (lf 13825064988) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 117111747289221) (lf 93468420816916) (lf 117111747289221) (lf 117111747289221)) (lf 7315693605) (lf 3457297)))) (node (node (node (node (lf 1335443) (lf 3473695) (lf 1335443) (lf 1335443)) (node (lf 10551960965571011592206) (lf 113260301500446) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 40136939708425) (lf 11946688562) (lf 40136939708425) (lf 40136939708425)) (lf 16577798375)) (node (node (lf 110512261243017) (lf 3195235) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919941079177) (lf 131955623329876) (lf 92919941079177) (lf 92919941079177)) (node (lf 130306960629901) (lf 134151828045866) (lf 130306960629901) (lf 130306960629901)) (lf 139104127590605)) (node (node (lf 10671480971) (lf 878296495940796446) (lf 10671480971) (lf 10671480971)) (node (lf 1417385) (lf 14161477688) (lf 1417385) (lf 1417385)) (lf 974871) (lf 68727329300565)) (node (node (lf 117110136283269) (lf 7526956208386795044880) (lf 117110136283269) (lf 117110136283269)) (node (lf 101716906541208) (lf 10738565132) (lf 101716906541208) (lf 101716906541208)) (lf 6241755165) (lf 1711436586065756252))) (node (node (node (lf 11074084997) (lf 3244331) (lf 11074084997) (lf 11074084997)) (node (lf 88521290481808) (lf 138549740404776) (lf 88521290481808) (lf 88521290481808)) (node (lf 119310502109321) (lf 1062977066146562152) (lf 119310502109321) (lf 119310502109321)) (lf 13282160193960348811304)) (node (node (lf 10403045515) (lf 3457393) (lf 10403045515) (lf 10403045515)) (node (lf 128105521160329) (lf 950340894631034892) (lf 128105521160329) (lf 128105521160329)) (node (lf 8781650092566125297862) (lf 1044949475108126776) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192090831)) (node (node (lf 9731956877) (lf 11544059948) (lf 9731956877) (lf 9731956877)) (node (lf 1089973376486105250) (lf 1044951124778221630) (lf 1089973376486105250) (lf 1089973376486105250)) (lf 9076798002143725928598) (lf 16443547861)) (node (node (lf 10671546515) (lf 9298077826646756917264) (lf 10671546515) (lf 10671546515)) (node (lf 8523341883) (lf 1071971069919608844) (lf 8523341883) (lf 8523341883)) (lf 193520556818520) (lf 17114783983))) (node (node (node (lf 13355786375) (lf 3342661) (lf 13355786375) (lf 13355786375)) (node (lf 88255274378863047984037892) (lf 116560312827956) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 129753378816036) (lf 13893214411) (lf 13893214411)) (lf 7315742763)) (node (node (lf 81000834017453136196747268) (lf 3416479) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 59926403964965) (lf 950367283447365652) (lf 59926403964965) (lf 59926403964965)) (node (lf 941365585509941392) (lf 134155988795496) (lf 941365585509941392) (lf 941365585509941392)) (lf 1657386792662171752)) (node (node (lf 14027071633) (lf 13423370312) (lf 14027071633) (lf 14027071633)) (node (lf 101716973740181) (lf 6567779555349635563528) (lf 101716973740181) (lf 101716973740181)) (lf 761883) (lf 17114783975)) (node (node (lf 101715094462601) (lf 139648178307096) (lf 101715094462601) (lf 101715094462601)) (node (lf 55531042054213) (lf 1062963870799069198) (lf 55531042054213) (lf 55531042054213)) (lf 1925283) (lf 3547567))) (node (node (node (lf 79791760605864921497911300) (lf 3490133) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11342766215) (lf 13422559304) (lf 11342766215) (lf 11342766215)) (node (lf 12249124504285601103884) (lf 127554489745446) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 62129722662957)) (node (node (lf 17043571204103) (lf 10200834072) (lf 17043571204103) (lf 17043571204103)) (node (lf 1400999) (lf 14161313828) (lf 1400999) (lf 1400999)) (lf 102762089264516544363790356) (lf 16175177937)) (node (node (lf 15944596496389) (lf 16912769148) (lf 15944596496389) (lf 15944596496389)) (node (lf 7986421811) (lf 104462731952136) (lf 7986421811) (lf 7986421811)) (lf 1826971) (lf 8389615723)) (node (node (lf 2080612379) (lf 16912449564) (lf 2080612379) (lf 2080612379)) (node (lf 8412670170696942895236) (lf 13959856148) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906709733) (lf 3178773))))) (node (node (node (node (node (lf 1138821) (lf 3473689) (lf 1138821) (lf 1138821)) (node (lf 12550660251) (lf 1135019264605519900) (lf 12550660251) (lf 12550660251)) (node (lf 5302181895) (lf 828752502127525924) (lf 5302181895) (lf 5302181895)) (lf 15906676933)) (node (node (lf 110511187370119) (lf 3391835) (lf 110511187370119) (lf 110511187370119)) (node (lf 22542605918217) (lf 116561923440716) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713566560397) (lf 1062963872409681958) (lf 112713566560397) (lf 112713566560397)) (lf 68726792233005)) (node (node (lf 9961593089371192508422) (lf 107212987154460) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1368207) (lf 14966636582) (lf 1368207) (lf 1368207)) (lf 8117540287063797563540) (lf 1990771)) (node (node (lf 46731190509573) (lf 17047249022) (lf 46731190509573) (lf 46731190509573)) (node (lf 7986470963) (lf 130851011411976) (lf 7986470963) (lf 7986470963)) (lf 1663131) (lf 16980599019))) (node (node (node (lf 1409359877) (lf 3227941) (lf 1409359877) (lf 1409359877)) (node (lf 88521357615247) (lf 139648580960286) (lf 88521357615247) (lf 88521357615247)) (node (lf 12101532535098123517960) (lf 12751994942) (lf 12101532535098123517960) (lf 12101532535098123517960)) (lf 15503777959)) (node (node (lf 7379454317793767399558) (lf 3211625) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 17046683744) (lf 128105521160359) (lf 128105521160359)) (node (lf 8707854107422429315212) (lf 127555295051826) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 9298240007368016167084)) (node (node (lf 13892706439) (lf 13087522846) (lf 13892706439) (lf 13892706439)) (node (lf 1974417) (lf 14966833214) (lf 1974417) (lf 1974417)) (lf 2023641) (lf 112434676543674628493180980)) (node (node (lf 954862087049461892) (lf 94567664025616) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11585104749883086422042) (lf 91268860657676) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 794719) (lf 16980549869))) (node (node (node (lf 11074183301) (lf 3359035) (lf 11074183301) (lf 11074183301)) (node (lf 10805772432) (lf 112161729380396) (lf 10805772432) (lf 10805772432)) (node (lf 128107668906121) (lf 8781397866791225835556) (lf 128107668906121) (lf 128107668906121)) (lf 16175145189)) (node (node (lf 1155085) (lf 3178869) (lf 1155085) (lf 1155085)) (node (lf 10994736873683535806474) (lf 1004407179904008204) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858317001) (lf 130854635290686) (lf 114912858317001) (lf 114912858317001)) (lf 16175194319)) (node (node (lf 10805715087) (lf 12080021539) (lf 10805715087) (lf 10805715087)) (node (lf 31339638579237) (lf 76974940848136) (lf 31339638579237) (lf 31339638579237)) (lf 6510288969) (lf 139104664330421)) (node (node (lf 10330428896601853558792) (lf 92369177608216) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200551866527) (lf 114359947870222) (lf 140200551866527) (lf 140200551866527)) (lf 106994141370981130044981282) (lf 17047716080))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 99517145063557) (lf 109963645616186) (lf 99517145063557) (lf 99517145063557)) (node (lf 15772246155) (lf 1071971071530221604) (lf 15772246155) (lf 15772246155)) (lf 15906726059)) (node (node (lf 112709673787525) (lf 3359103) (lf 112709673787525) (lf 112709673787525)) (node (lf 1351139264859242508) (lf 122607895838776) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 696403) (lf 132507192107217)) (node (node (lf 10134659219) (lf 13826023502) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 6567788562548890320904) (lf 101716973625493) (lf 101716973625493)) (lf 614427) (lf 2007273)) (node (node (lf 101715631349897) (lf 11543085084) (lf 101715631349897) (lf 101715631349897)) (node (lf 117111747322053) (lf 855771900063236116) (lf 117111747322053) (lf 117111747322053)) (lf 1876069) (lf 3326217)))) (node (node (node (node (lf 1138823) (lf 3440925) (lf 1138823) (lf 1138823)) (node (lf 1279038238836817932) (lf 1144046255204073500) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13490512007) (lf 1062939682751217700) (lf 13490512007) (lf 13490512007)) (lf 15369543845)) (node (node (lf 110510650499205) (lf 3408225) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727112241161) (lf 139651667968076) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912724033677) (lf 101166478721066) (lf 114912724033677) (lf 114912724033677)) (lf 139104127639757)) (node (node (lf 113809185431691) (lf 109964249595932) (lf 113809185431691) (lf 113809185431691)) (node (lf 1958031) (lf 14966669354) (lf 1958031) (lf 1958031)) (lf 729171) (lf 16443662515)) (node (node (lf 83418980840616371656237060) (lf 1135019269370642508) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639465) (lf 8781695088973470040072) (lf 3825639465) (lf 3825639465)) (lf 6510321741) (lf 17114816699))) (node (node (node (lf 2483134469) (lf 3162407) (lf 2483134469) (lf 2483134469)) (node (lf 105014032031895) (lf 102265856147496) (lf 105014032031895) (lf 105014032031895)) (node (lf 128107132035271) (lf 15839002732) (lf 128107132035271) (lf 128107132035271)) (lf 62129454227529)) (node (node (lf 2885787659) (lf 3244397) (lf 2885787659) (lf 2885787659)) (node (lf 15637749925) (lf 9372081013107238862932) (lf 15637749925) (lf 15637749925)) (node (lf 12322848423038629232654) (lf 104465953177656) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 9298240007367613317292)) (node (node (lf 9346855575561) (lf 1080971123556745246) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959857203) (lf 15570985064) (lf 3959857203) (lf 3959857203)) (lf 1728663) (lf 16443662517)) (node (node (lf 204823) (lf 112159850332176) (lf 204823) (lf 204823)) (node (lf 1126004372998078634) (lf 104463000387596) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1827023) (lf 14093884496544902529118))) (node (node (node (lf 1105927) (lf 3350935) (lf 1105927) (lf 1105927)) (node (lf 1351843) (lf 131952938975276) (lf 1351843) (lf 1351843)) (node (lf 8560262138234951729288) (lf 101166076067876) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16175145161)) (node (node (lf 15944059559941) (lf 3309941) (lf 15944059559941) (lf 15944059559941)) (node (lf 102815948431499) (lf 122606285078542) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858284177) (lf 130855037943876) (lf 114912858284177) (lf 114912858284177)) (lf 140203773452495)) (node (node (lf 114908697043081) (lf 12482723875) (lf 114908697043081) (lf 114908697043081)) (node (lf 64324987412517) (lf 81372987424776) (lf 64324987412517) (lf 64324987412517)) (lf 1777877) (lf 974963)) (node (node (lf 10330573028832560988168) (lf 109961363914776) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 565315) (lf 93468018163726) (lf 565315) (lf 565315)) (lf 1876163) (lf 3252619))) (node (node (node (lf 40134925950983) (lf 3408207) (lf 40134925950983) (lf 40134925950983)) (node (lf 125906229436549) (lf 12483035194) (lf 125906229436549) (lf 125906229436549)) (node (lf 59928551710733) (lf 8560090982201348735014) (lf 59928551710733) (lf 59928551710733)) (lf 15772246187)) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 95119232770189) (lf 116011631378500) (lf 95119232770189) (lf 95119232770189)) (lf 1745107) (lf 16175194321)) (node (node (lf 12013756563) (lf 14228676692) (lf 12013756563) (lf 12013756563)) (node (lf 1098979476296319140) (lf 8781397851398063046664) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 1810643) (lf 1908921)) (node (node (lf 6789122479188201341064) (lf 954865381221548060) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 117111478853765) (lf 90169885884436) (lf 117111478853765) (lf 117111478853765)) (lf 7047258149) (lf 3293455)))) (node (node (node (node (lf 1204363) (lf 3359007) (lf 1204363) (lf 1204363)) (node (lf 10478164980977407000588) (lf 102265185058846) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486430125394151096454) (lf 1044926383753330726) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7449927751)) (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728185999369) (lf 138552290541646) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629957) (lf 127554758180906) (lf 130306960629957) (lf 130306960629957)) (lf 132507057823917)) (node (node (lf 10671497359) (lf 131954482479132) (lf 10671497359) (lf 10671497359)) (node (lf 16040583335) (lf 14161428530) (lf 16040583335) (lf 16040583335)) (lf 680007) (lf 2007157)) (node (node (lf 99516071190661) (lf 1135039060579942512) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622761) (lf 81373255860236) (lf 12416622761) (lf 12416622761)) (lf 8389369941) (lf 68727732084845))) (node (node (node (lf 4630814725) (lf 3326247) (lf 4630814725) (lf 4630814725)) (node (lf 8191210140627843072142) (lf 116559507521576) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 128107132035269) (lf 127557308776552) (lf 128107132035269) (lf 128107132035269)) (lf 13282160193960349040680)) (node (node (lf 10403029131) (lf 3375473) (lf 10403029131) (lf 10403029131)) (node (lf 12416524425) (lf 14966390792) (lf 12416524425) (lf 12416524425)) (node (lf 131405666967751) (lf 129754720993336) (lf 131405666967751) (lf 131405666967751)) (lf 69826438291535)) (node (node (lf 149534722342920) (lf 11275624488) (lf 149534722342920) (lf 149534722342920)) (node (lf 133603213615283) (lf 15973638254) (lf 133603213615283) (lf 133603213615283)) (lf 2023623) (lf 16980549861)) (node (node (lf 10268893331) (lf 131951059927056) (lf 10268893331) (lf 10268893331)) (node (lf 9224227823600260169882) (lf 129751768203276) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1585320401457348696) (lf 17114816759))) (node (node (node (lf 9597689991) (lf 3227973) (lf 9597689991) (lf 9597689991)) (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (node (lf 5302231115) (lf 107763145932836) (lf 5302231115) (lf 5302231115)) (lf 8855486620552901755048)) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 8633913990596238000266) (lf 122606285127700) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178579089) (lf 16376266868) (lf 132505178579089) (lf 132505178579089)) (lf 9372026984762366017742)) (node (node (lf 10805715081) (lf 1080971125435793466) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864341) (lf 114359947821064) (lf 64325255864341) (lf 64325255864341)) (lf 1777817) (lf 2089207)) (node (node (lf 101715094462613) (lf 10201333784) (lf 101715094462613) (lf 101715094462613)) (node (lf 1663171) (lf 13959806990) (lf 1663171) (lf 1663171)) (lf 1892547) (lf 3326211))) (node (node (node (lf 40134926082057) (lf 3375445) (lf 40134926082057) (lf 40134926082057)) (node (lf 8412526037914533249156) (lf 112163608428616) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12249124496039062568972) (lf 104464745218086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 68726792478797)) (node (node (lf 918828891648401540) (lf 10939924496) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 15906218125) (lf 130856850292846) (lf 15906218125) (lf 15906218125)) (lf 1744981) (lf 16175177961)) (node (node (lf 29138736029715) (lf 16107462768) (lf 29138736029715) (lf 29138736029715)) (node (lf 1098979476296204436) (lf 101164197019656) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 1827027) (lf 2056315)) (node (node (lf 7969822190145161576584) (lf 14227767324) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 8412670172896167502018) (lf 97866467393556) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7852564549) (lf 3490065)))) (node (node (node (node (lf 1597587) (lf 3490079) (lf 1597587) (lf 1597587)) (node (lf 10551960982613777399830) (lf 116558836432926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 57729259970569) (lf 114361155977266) (lf 57729259970569) (lf 57729259970569)) (lf 15638257863)) (node (node (lf 6198790635083801870468) (lf 3228003) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416524455) (lf 138552693194836) (lf 12416524455) (lf 12416524455)) (node (lf 8707854109071898132676) (lf 101167015591986) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 139104127590573)) (node (node (lf 113810124955787) (lf 878304192522305566) (lf 113810124955787) (lf 113810124955787)) (node (lf 1417361) (lf 14966784056) (lf 1417361) (lf 1417361)) (lf 103367511432038938879508502) (lf 68727329300533)) (node (node (lf 810731505810817156) (lf 9663905808) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 114359947853836) (lf 1531963) (lf 1531963)) (lf 8389369885) (lf 1711436586065690716))) (node (node (node (lf 13221568645) (lf 3309867) (lf 13221568645) (lf 13221568645)) (node (lf 88521290481808) (lf 139649252048936) (lf 88521290481808) (lf 88521290481808)) (node (lf 128106595131529) (lf 6567788577942053109796) (lf 128106595131529) (lf 128106595131529)) (lf 13282160193960214593576)) (node (node (lf 11476787339) (lf 3482023) (lf 11476787339) (lf 11476787339)) (node (lf 8560118005452542083208) (lf 116009215295500) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 8191291231262545068174) (lf 107764890763326) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194347)) (node (node (lf 114908697059469) (lf 11543273516) (lf 114908697059469) (lf 114908697059469)) (node (lf 1089970077883973778) (lf 1044957721847988286) (lf 1089970077883973778) (lf 1089970077883973778)) (lf 1777753) (lf 16443547829)) (node (node (lf 10671546503) (lf 10200776728) (lf 10671546503) (lf 10671546503)) (node (lf 69823216705567) (lf 720657313769357326) (lf 69823216705567) (lf 69823216705567)) (lf 843877) (lf 9408965512754617893054))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (node (lf 88255274414891845003001860) (lf 12080382004) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15772262603) (lf 130852890460196) (lf 15772262603) (lf 15772262603)) (lf 7449960491)) (node (node (lf 95117487743115) (lf 3441021) (lf 95117487743115) (lf 95117487743115)) (node (lf 59926403964941) (lf 116009483894820) (lf 59926403964941) (lf 59926403964941)) (node (lf 8855378520966094717072) (lf 130857722298476) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 202317723713644)) (node (node (lf 7674566190327676371080) (lf 13690830883) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702591025331) (lf 90169080578056) (lf 134702591025331) (lf 134702591025331)) (lf 680011) (lf 2023669)) (node (node (lf 88520954912905) (lf 7822320290746845429784) (lf 88520954912905) (lf 88520954912905)) (node (lf 46734143692805) (lf 1071971070053826574) (lf 46734143692805) (lf 46734143692805)) (lf 1990851) (lf 3178761))) (node (node (node (lf 79791760605869319544422404) (lf 3539285) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15503532199) (lf 131954818023496) (lf 15503532199) (lf 15503532199)) (node (lf 114912724082885) (lf 129753513033766) (lf 114912724082885) (lf 114912724082885)) (lf 68727060930637)) (node (node (lf 43432789811215) (lf 10939990040) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564843) (lf 14966620196) (lf 1564843) (lf 1564843)) (lf 102762974726248130400632852) (lf 16175145169)) (node (node (lf 29139004497941) (lf 16913031292) (lf 29139004497941) (lf 29139004497941)) (node (lf 4228325415) (lf 107761266884616) (lf 4228325415) (lf 4228325415)) (lf 1728715) (lf 8389615675)) (node (node (lf 3959660571) (lf 17046683676) (lf 3959660571) (lf 3959660571)) (node (lf 8412670172895966150788) (lf 127553281785876) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443580645) (lf 3277077))))))
set_option maxRecDepth 524288 in
private def p33794 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x340272dc19d032a008272cc1ff1c3d395e2d187aa9cab034c1084e5388ba162a728c587094d38ae2d385910ef238aa727c813112e238a680cd01043d39362a881f29c9715cc2ba83b09c9311742724e4782e6084a722c0991a49390e0458081004139063bf887c909323744244e3f807203c271ec8e9108938ee2018e3991d2220428f4e378eb61d742f24e358ad236c2719c5510a1121c645f88709c631a6426b84a499e333c42b382149c5f06040e54e038b5a0f047014e2d88ba12f2715c7b11b7216e267cc5b3078e33e2714c19b0a11389e31086569c4b01cc5c04e2399d20082710c7791b61387e0bf82129c3b01cc70dc1af0391386603981c89c2f180c1394e038ef2380c67945b78a8e16da70ac5a30a11384e2c985b49c23045c1234e0f8b6a06b444c821f104321444104e0d984230cc1aa8c089c17164c2a485b5039638264488e0791a62012702c7590eaa1792701c3af1b61380646e88db0f3d37fe2d983c319f137f62d983c31b1137066e088169bf71e343c585e49bf313cc3c587149bef17f432b480189de20026fac5b10f1e0f1c3df4df3823212fa6f7c4ef1bdd37c6200853c9bdf16842844ded99660d4c62c4deb89de14226f4c3e70a09379e265845d094137962fe86a69bc71dd46f0c62b0dc1377e33f87a09bbb13bc2824ddb912e22526ecc16b0675375e0d781ca9bab07fc1094dd3842637466c988029b1b07f40d68d8d043d02a60df840f0a79029e05380050151373e36a87be9b9b1cb439e8dcb8d961b442f24dc98e5e1cfc2f2480f89ce203a40fccf3065e207c0fc88971095371e3bf879c9b8b169c67a888d11d2205c6794dc38aae07ca6cfc5ab1b3d3706474888c9b3f16e444688e9102e239c6cf4dbf840a36f608582309b770cbc0fc4da38a8a139c6d14db9911a36de47488e69b6b1de467a888d11d2239c6d84db3825e08426d8c5ab0ea20f043d84daf84021dfc2d681b3065e0eec1d1884911ba206410f4dad8816114246fc8dd11b521ee46f887b09fd36ae4478cf490fb21f444b88e30f3936a635580d30cfe2e826d3cd1919e921ee469887a9b4b139c2a084ff1a4633d26d1c4ff0396368643c88dd1005367e10f851d0f61203e27f887b11a6203c1094d9d8f3a16e468ccd1911b519a6277873d0cd217926cdc7170f39366639587370bc9365e44b881e9b2b346c1094d9391ba20326c8c069026d363e3bc879c9b1b084c6c5c81711d2202a6c4c1b919f1097601b825c9b0b16841f38506905f01f441788d50fbd189e31386250a790196128862700c904f62fe86a881ef04f407640c18182162a079c0f3000e03da6bfc5570eae1dd241dc2551b09170632f8d828b7f015412485c104f616fc2e1825b1afe360a2e0c249105e20c446a88d7104620ec12d85c11b05361e02f853c9b0b05ac1b28d3c9b0702cc1634d818aa619543ba4d7f9a86208a42dc88b10b535f642088229af703d4244c489093a162a6bcc40d08a135de0b58d758082067a6b9c6150c7535c617582d69adf103c0104d6d879e13e41f14ce784aa339a6b5c54d0a7935a621d865680cb0194140466b809219aa6b3c6610d4d3596105820900411f263e480029ac708241d847cb8f96000a465c8cb11a222ba464c8c911ae229a1ffc3d309360ffa6b0c3cf0bee13e41f24d5f8a9a1422404c497090a162a3eec1cf0fba2022467c58509491f563ea88ce9abb018429e4d5b87a60ffa6acc0650a79355e30d86569a6f2164466c8b311991f4642c87d1119a1c92451c24f1a6d210646a882e9067093c025860f04ed1f6645686888f9f1f3c41942c5858a197442085c70fb2228a6aac3d500c212ec3118416858b19741624d538cc619942c54d51914a18da6a7c8311a9b235c41d48c780061c943e488d5118d352e1928a2a9a93350c3f44d4787a6012c30783fa9a8b0f4c025860f07f920062a7850a8fab1f544004d4391aa20e2254c5290ee9128e2548571094535062aa84508fdb222c3f64d3f8fd6215e46888569a7b1c3c1a04d3b849e012c3078274904f23444134d398cde030c16b4d378c1a1c3c1a0800904f1227e3e7889f0b8d1abe41c88d511591aae35585cb0d5d34d6126805504f534ce3f88d3191d2205a697cc5b06b22ffa696c0530c2a09ea430c8bf10c1342e2d78d0a958f02e417580ec887710ec215853c958b2b14563853c9a571e4c3c885e49a5333fc11c8453840a0082226c4530a4a1132335c3d30a06182c1ff46698cd619a42c54d278aaa07d2689cd130f8d34962aa81f69a47223c31fc8dd10f118f631f85bf0c79348610280c49a3f21ec469880e9a3b164c10885b71a37203468cc8dd111d345e22b84749a2b11942624d138a7a162c3ac87550f0e1792439c5b10a7a1edc2c547db8fb621ca688c5af0816117426384be9a1f1e24686c2cb0765342e20584c29a131e243d54d0788ba127a682c3150765340e2ab81f69a031ec41d7c81f112e23c20fcc1ff074507be0fc852903dd0eb61d78589075933fe0de8203047133f6347869d0bc933ee348869f0bc933e6103823299ef14dc293809d089d33d62d385410b1a16e2679c1b3043d33c62c7847499df169c2a485bc99db163c675c5a70b6b15242da4ce9816e02ec2c54ce782d60cfa5b0c24904b92d265b0802f00522d225b0cba5004a2d82672c04101dd) (ReplayFast.packedGroup 6 0x154c2da8173031229041cc81f30372284c6c4cdb51db916d64228a51149615042cf85a70b72223c46e880d111a23a44738ee91486362476e41c794962114528859f145629142da8557139229340c080770b4e071a774c59f1ba916d62da8a4a9dcf146c212480f8e42203a45dc1fd1c0522b6370887b9176217a435c8e31073225c435480589ce167c43d45b5948a293441c8a2b00ee06042d3884514a2167c0e3c5b51122234c4028393038d20e65268a450a862114528859f1456272441c8a4f0c663b44447889111ba234c40688db10be22b452181ff0efe084c3cf879d02e6062427c867f0e2e29042138421148e0e6403a840306ee269c5248d3b09963322456c84514a2291452689c91072293c2cf85431da2223c46e889910a21fe444888d310be225444b88c1101a22344748817145618cc2d388ad0e4229041cc87c70b621d5c3c78dcf1d5a284c0fe81b3043e0ee43df86d51492100c10984f90841373e2cf8ed31b9e284c772c1731dc707f410948ad908a29445228a4d139220e4527859f0a863b4444788dd11b6226442887f91122234c42f8895112e230443c880d111a23a44368817145618cc2d384e709fe13ec0b9818907b20f6c5208a47073222b42d887570f1e373c3ce87a10ad215943398215018e128c7568a13048606cc10f84cb077229243df84030d6212b2756c1b904763ab44d34ed98c06195a6e7c78f0b6207bc0f98ed300d206ac509842503fa087c20183b91b9e2922456ca510b3e29142a18a4d1da2223c46e88db1b1e294a41cc9c9149a169c522854309ce2114528859f12761b642dc888d111e23a446e8847110a203446d8ed9148607fc3bf856b04261e743cf821502e6062438b871d0cb602c42378a410d120e64456837111aa0cb441c82c7074d3b6676c8edd8f86294a76cca4d1456211452289c90a8629442cf85a70b72226442887f91122234c42f888f11ba236c44688e911ce1de476c8edf0e2e3624770838d0b4e3b726c4c7790b4e36d43a88a130f6216cc6c44edf8ef23b6e2cf879c9db321145288779149a29142a1859f0b4e16e444c88510ff22244469885f111a23a44738ed90e2e1c8452083991db63b7c770cdb514253b7e2d38a4514563b762d981b90476081c4d380751c5a18ac3ba874d0f620ee411c80f9026d38b62a18425084e100428c840307b61ebc5248a470d6213247164edb87321de42d38ae71b6a1d4450987b11b130ee46c44ed9908a29443bc8a4d0a86167c6cec5a71b3921ee3ce818910f53b5e1cc8a409c27169c7094111821604440104ed58d8a37d2407c59f101d3b4e0dc8cf89da3169c2dc4ecf9a2e2922766cdd3038d3b2e19382469d93237446d879c9d8f16b40d6821e9c2f093c70b4ec582e637aa761c7870f0a1792760c4cb093d3afe2ba85890f553af6469885e9d7723740b9880d1ba93ae644c8dd5102b214440a4eb7837208ec04c81f09d6b07f47434eb391d216ac47387b09d5f169c7578e12908b1f045298a4d108a290c758c5ab0b2616ec757c88d11d2239c7544ead8a8e01d43198425026e1b84200840301f21ac429e8a490afe1312754c7810b560ef47544eab8b261e040ff83bf1b3f367c28a85131a013aa63a887b09d4f1e041de8dba9cff39fc4d34ea58406114a751c457095937ce2d9840b099e37ca714c5511c513a8607380209d3f139c27e45058a0a37a41f686a89d3b01d409c47f390be234c3f94e9b8b32399274cc403084939562ce8e549177234c45d4e9782e638562a78e149d0b093c1b74845908a07f42d68a4d0b263a144e485b51d2e2232742c845149a07f42ab8e851d2f23a440b8e909d2b01a404c8137134d3a4e0c482129d0b164c405888d19ea292c27787391d093a467438e8f8f82294a73dc36f1cf60dc2407c189101d1f4e001888b0fa53a362c981fd1c1f16b47074e298e8e38a2745c1ad039538ce27785a31c653a2610584610b153a162d18e849d0f16b41e08cf29d0b084c0b985089d07179419b87149d03139c0b984fe9cff291c0798b9f81a62e7a73ec88f11ba203410a4e7b808e09d2403c861100d2dbe42887f896cb2e3c5b2828916dd39e6474886c83a300e407641c783a214540e34e778ad2156c1094e1589de38526f4c4ef1bd139d62778d84917b22fc45e4e73948e034c10c4e71835e382a422c7c1108939b61f685049abf13bc2d187471abd21164228a529cd707ec1094e158e723852717c5451c5d38a627785a31c5139a60dc85b3047608c40fb81f3021639a2422ca2b142621141e18e6b07262722735c789040e0ecc2d981b9047202fc2ab83b1071a24f44a08a2b071e290439d8335024600840cb81f5007a0dda6dec393139206e42d9823b1b7a39aa422c3c3040e28ac52685930b5621144e481af0a9239b44d380711cdf073c40288d3112216d2736c1af0b6616ac08b82390a5214bc705817302fe06045208a4b0e763852422c7510f12081c1d8832d145616cc2c985ab0372362411c823b01f2269c0948a490b762234474884510da39bc1c5851b09661acc7364e6f8b2616ac2dd889910a21fe444a88971182399c3e28a4f0d661b82736c7c5149d39ae49e8941071a0e3c0fb81f3148239a60c88e429ccf03e414781369ccb06041094e6389de38a2730c59f02fe387c72fcdd1039539761df8d018b56)) (q (ReplayFast.packedGroup 6 0x2152412c8d7104921a645f88688feb22fc3fa470b91a61c2a28fc8d30a3d1f5e46e87d690cf2374433484391ba210a443c8e9110d1fee47487fa908f23a4423484f909e22d2445c84f11552176427885c8fdf222c3f747e591161f923ffc8b30ffd171e46a85c68f9323543e4488991aa22c2385c8c50e15221e461870a8b8f226c2e348859142171a441c89d0b8d15ae444856a8ff722142b547d7910e15aa28fc8830a3d05963fd816480071f5c00147cd8f9a000a72ec781040239722dbc5a70b6d3ade0d9821f8b5a087a756c35f0e1e3a8e0b6833e9bd315342d08de89cdf06e411947b58b561ed21c4c5a3071139b62aa8eb69bb309546ec4d61806a35822e0c24d0b8134f612a8d3c91470d8c4514d158b5e345213cc24f04f109de127827687ef0f4c1fb43fd87a60ff238ac4f30e2905c627a817084e7093c1394275849e09d2138c24f04e10a0612882808a1b13bc286450789de141a285c4ef0a1511a61eb846887f30f4c1fc43fb87a60fea25fc5af097d105e1ea841685af094c16b44c18b5e130225ec5af0979130e2d784c2898b16bc26247bf8b621efa1a0c25506810d0e12a8342867f095419f433b84aa0cea19ec255067908de2d98236846316cc11842338b6608ca11ac5b3046937e63ad8df89a73094c69c4cff8b6633fa733c62b052a113469d8c0a9b0b00fc04f4cf38aa6193c3ba42398b6608e258dc40d0a79239e10e8567095d220646d8a4908a2113c26a83d91102291a46dc40b099e114244aca471492220633f886d88ae11ca42fc1af103f15242d38e6e902f1174252480d8072027a3fcc4d3099a3b3c52345b989aa112a1c4c4ef0e8639b2162c1c70a9e13bc2dc8389145621140e382c50b72153c277893d068a20343fc875f0ec20e3c6108cbb196a205c5fc850b1a763a0a40bc1df03322ddc1388295189d2036528854f09de06e450981fd071e380c6108a5303a61f0c6c28a4f148e1aac33f8cb68ff30d142dc82c5038e153c277893d14560e3c58f853d00ca31c43fc842f19651fe62a78775196a1cf41448273189d18b62d7840b0a7916e60e3854f09de0e6452087690b72076c0eb8be51866142c1ac8d3b181116e63b1884514a20e6452082c5149a169c0e3854f09de167c2dc8a1303fa207c7018a4314a61e3c2d8853d0802102c52485bb111a223c47488dd102e21b44068cf304260ee40b987bf1b0a1ac47518a468b730b140e3854f09de28ac2d98eed0a7a07840f3823b00ca36144d3832b01e6291c069864f168e2e9c1478bb4858b29340e3854f09de291428482c5071329043a0819b0a1634ec1bb43118c56109a162ca4d148a151c4228a510b3e169c2dc889910a21fe444788dd11b6223447488e7108e142449d893f14560e3c6108b1f071214ec3a687570ebe1d845298cbb196a1de47538e211c561c7c38d862d0f3e290c50983b9058a081c11d8c8f0472269c1888e6718e10e264228a450a122944515838f163e151c2cf85a70b72225444b88c1111a23a44738817071206e450981fd103e33cc7108a430772294c3c787c30f7e293c35886330dc10e26522850916362c7c6108547108a29442cf85a70b7222344748881102e071c2a784ef1456217c29e8a13080201940fe81b319e631c41c4851e9d070d5c1ac8c4e90bf151c2d385b9113221443fc889111a6217c44a88971182223c46e88db0b6608ec756853d134e293c20080750f861094529862b0ef23a0a284c5470b4e071c2a784ef108a29442cf8a2b1dde07840ed87630ed216e4284850b112215b41ec8d3b11a614f442f840100ca108421182951de30a3c6204eef908a29440e3854f09de28ac7768a1303fa1dbc7018c2d14a618cc3e18a4e903f07f43bf83bb103d3bb65768399127a28ac0dc876f0ec630b429e806518260a3c1448b55181200f41384edb83e607dc0c98e429b7f16cc6df4e95886614f2741cd9b0ee920163908804838f292c5158a4d038e2724738c18110f3169c1c98e7089fb3ba452141c7908a294452581c7149a15042d385530b3e24f44a085b9111a23a440b84fd1db605cc0c48a4107321f1c2d887571dda21e438b87750c8219246fd8e951426090c0fe80991a4e06ac297821f07720eec3df8a430d963a0a74ac23b065521e60e38a4d0b4e21145288a4b0a82167c2a985b909fa3b6c0b9818914820e6477687c7113221443fc888f11ba236c43c84e709f60f6474a82430132349c29c815d08953a562d881730b3e24f44a081b903ea024c0438e9501f234a43ce83c70efe290a776c1ef01320caa775cea914853b860f981b91dc13b6e5278a4d0a8229442cf85a70b72225444b88c1111e237443c880d09ce13fc77487170e42290c52087c707321d5c3ba862b0b6b16d45098df50d621b822dac59f1dc513f6526884514a2292c0e385410b3e169c2a985b9111e237446d893d1282193c2da84fd02e6062452083990f86294c3bc8edb0e2e1dd429d852d0a661d340fa8e2b0132024c04383b9077a090c6948a43040e0474010833502e113f632785410b3e169c2a985b9113221443fc888f11ba21e444688e911ce139c49e894109fe13f438b872107b229041cc87750f8614ec29985370e9a294c22784491c56388403480990126021c26983b91426269c6948a471dbb03e406981328b6b071c4228a511496) (ReplayFast.packedGroup 6 0x146c2574da987b2113a3fcca4d1496279c0e38141013a16342a0839b0caa3b44447863f0ff205cc27f8e9f0e2e0f646d24d2d828206e45098a2b8776080475b49c98eaa0cf246ac5670439217e52881410e2e1c8476b8f5e8ff33c5469346ef8cc21aa226ecd93042105060a087c51b51050652889c913ce28ac4d38a4d0a92384c4488e070ff229140398e1b139228ac4d389e7149a164c522807310be34b4525854f1b5205043288e1311322dbc7958f0702fe23545238e7f148215c406984dd0e8204cc3ba86ef01f239ce29b84c48ff327244f38a2b134e2934709888f10ce364c2c987f91ee639ca3fccd2d1496153c6d489e7149a164c7958a2b134e27240b98f0702fe291c73f8a4101a61d043fc83d90a1536a66968a4b1b52168c4e489e71456269c5268e131122223c2a487390a9e23546ee83d91c3a291c6f48a4500e63ca270ec0d31e8136a64e48a2b134e29345288da91ee629140398d2d149616844f38e13111e164c2a4854f1c3a3dac1ec8ddc9ee727244f38a4d1c26223c6968a4b1bd2387638b88df1b26279c526859313923c1c77d4da994a2293c51589a713ce3cac52380f31b5134b64e48a4d0a92279c0c085931456269c709888f0c7e3a7c1ec84ff0e2e22447038d2d1ee638745224f73939205046d280691c353dc62c287aa9e533af47038f289edf01141fd4f6d8d8e12f2689c4d31a253dae5268ed110be22447af8ebd06213da605a80f09ecf29347908775077214ec1194da19b4213fa7b2c3b90f613d8e75e84229ec3154c32a8f5f8eea3d763ab87c69e2b154c29c853b089e3c543ba4f5b8b2e060c39084fe9eb31ce46ee4f578b0a129a7aac03f01413d4e07c82389ea311e443488109e9f195432583fa9e9b03fc4614f4b8022067a7a4c87110393d1e761858a9d031c5c7404f458ef21eba7a1c7750c5610927a0c59d1b26219c108856708e93cfe02080ec9e7b15943d74f3b85a60eca79ccce901e13cde04a83ef08953a1e6988db71c6b38d474346bd8bca118c35e84bc9e6b237c7334f338756162a798c20704713cbe00b819e9e5b1b542604f1187823c446d84f2b9456091a794c54f1c2a1ce40b98ddd03920f6428d84229e4f19cc36f4ec58e2e3b12791c0f91e453c9620584be9e473bac11c4f1f8e9a1d5c78f4f218eea1f0c3a68f1f9c56294a78ac7171e293c7623084a090bf27241c6885e9e37100c2574f19807e0fe2775c3c907863bac5294f17879208e278ac3d909f53c4e22f858a9e2323c46cb82229e1f06b40fe821c9e1b1b1c2604f0b8b263b440fe8f09911a34c410e4db99b723b42783c1811496168446a4e8f8d663a3a782ce9f0c7e3c0e4478ed08fb712b436e87db11813c060de80209dff1de43d84efd8b0e131277dce770f393be633f86de9b4b154c32a8da5089d3bde30583fa9deb159c2574ef38bde2d82691ced11a4613fa777c1bd02e13bb63b48dea9a5b05041cb8a41139215242c681831da238246964edb8fa62212767c60107f5399e2cf8dc69b4336840e44e1f8cfe1b723fec7c90ff9382e025860f04f1377e22b84ac9baf364c44e4dbd8caa11446d2c5370ee936366ee8deb033a0fea6c1c5930e2e1ce46ef8a509ae31dd41ec862b084134b64e4838d1bad34a623985650f3d1fae3f580da9a3b117425f4d1387ce236a46ac54f02e605fc46a8dea96af12042c54a2b8646050246dc65508991fae3e687ea828328ac4e4814113ce2114528859f134e01c446d48e98ece1122473c07711ad23760b98dee828327240a08a45145601dc4f3884514a2167c46dca4d11af0e4c42f48d58e822902469c03b007e141a44ac05d0a7922061f98ddc8283279c4228a510b3e071c4e48141112a136426a8a4f148e1aac526867f19d6223c4498867117a056c44088d18c561b8a440cb5b0a9e28ac61e8881051e10342078281183122560a089e713920c9c0e38a4d108a29442cf8a4f1c26223c4498867117a22545278a5111a2291c355867f187123460a688d4912b153c5158b57112a399c468414193ce2114528859f038e153c4e4814109b2133c26a8a4f1492291c52684570cfe33ac4478d9310ce237c23983d90f3e1e8473b871702e6142a0a0c3270281207e3a887ae8283234c03481410106023c4f3884514a2167c0e3854f1456272449e8941149a09043e383c9116206ac1128dbd103d23562d083e71bd2128c250860508be1a9a469ca4f13ce2114528859f038e153c4e48a4d1c26223c4498867117a225431588d18ece37a4523867f0dc5225622688db07b20f9c44a48c590e6344a334c72d0cd1230e2d488e6917f154476d450589de141245ac5a71c1522ce2d68d8c916316cc69448ab8b4e3472450c58d1b4922762cf8e1e84bb17ec12e40a98b6602a244dc2531ae1225e1258d8290a30a3c69642218b5a08822dec5a70b7909ee125827a858f093416342c3849a0b0a164c24d05910f861e783e087c70f3c1f143e5879e0f9212dc24904b512be2d484ae89ff139c27f44fb89ce13ea2ddc5a70b751ec62d587b0843b16b410e42238b5a088a3d9c5ab0f651ebe2d587ae896716a425944ad8b5212b2258c5a90961097e124825e82cb21440b2484d90a221322b5c8970ad51fde44b87f69027225c40947cd91a21f323f1c8d10fc5220e46b88828f97235c3e5485591ae))) (q (q (ReplayFast.packedGroup 6 0x52471485510b461ce46ee83f304f229344f3859310be29142db88911d7a223c6c9888d1b6e151c1ec8845073605cc27781df03a63b8c50985b3149e18ac3b08df10841293e49e8941057e3bac13e83071161217e0a081c70aa205242d187391bba0f6427e89e7108a0e6c526859302e619541f3809d0eea291c29d85371a4a11440ae85bb134e140670e888e89fb071c70a814888cf364c46f8efa858b159423c4149949a29442c88141038e24f44a087c70eae05240b989e7058a119c52285b7111e364c2808ee314263b4c27e45018282279c0b981d304263ba40fd81fd1486284c3c783c71bea341411c4467873606640c985b10aa213bc32a809d1ec21cb439e85030a02236c2278539081e103469280211bf617940ae8467048608142c541498f8e293452885910282071c2a8893d1282279c162839b1e1a3d3452285470b6e22346988e790292217c0f781f3134e02440d58539037206dc50980211e16341c07c8a490daa34520a4ca4f149a29442c889e71e9a29142db8893117a224475e888f11be219c2a38141058a0e6c0e385511ee6291c33f8d831bd6142c7af857107b218ac23e847308421b74069845708021ac44d38a49098a052425e4f73949a29442c889e71e9a29142db888f11be050416287c70eae16c40e3855109de24f44a085a11bde1c5c7338a430646090c0dc8df5040e14f431186689e9b0504162839b149a293c5288591038e154473a8f61148e360c4718f239bb616ea786c08503763ca2770c4570ff53b763aa87149d93149c29d81f095eb14ec0f94ae18b0e129256fc60b07f916d62018dde88372b7c570828915e9071e2da8a4d0836071c3e28a50949716342a083db1e09071e0b98a4b0b1a15040e38d229d230ff430384a4838f05042ab8a4b0e2e1c84520839913ce071c3288cf50eea223c29d8d930c7e292c2c681730a8213fc38b8141127a250439089e71482071c7748191032e194452187751e423c541dc8a13040e3a3e11c8d51823a048c010441b88361f142da441b883616d46a88a4c9c5b03e46c4c4c908ba3c326a8ca4b14a205042ab8d89142606e40f989e70736071a683c4031e9924fe7108a12883716d43e2841a927705040dc84550b0e3c8c25747f99eae1eaa3ecc4c91a0d106e20d8a508cb7171c3ec45098cb61fea20dca4d0ff229142da8e8f134e292c67a889916de224475e888f0c7e22346db858d0a82050449e89410a12373c141865113ce090c0dc8f2900d2021404887c314a6106c7488eeb148e3b74458441b8b6633d44488ebd111a36dc36c85a70ef238b43bc83dd07be05040dc855719ea22645b7888d1b6e223c2c6854109ce169c49f893d1276250420d8eeb116203e409980c91d921c5c3ba874d1c721ebc0da81b10c261f246a84e918282155c27d84230e2e100428c84030eea29243ab84c908ba12f452986b11e89373e6e781408a1314240a04e8f949633d44468d31028208ec4f38a131b123e045284e6b84fa019a6e7c2c513cd34b66e08ed090bf0e6c04b81ee8b6b05042ab885f0b6a29343fc8a451496163449e89410b6e223c6c98d2d02e6279c0e3839b1dc6284c0dc81f7010a00ec7be8129046208140b480209a5b292c2c685b7111a34c40a085571a5a284c0dc81f30a130e6c28489e69a5b3a440fe89e690bf2934525858d0ff2291452885b7111e364c2da81410aae217c50981b913ce071c1cd81f302e63ba45218ed30f8d217e52687f9148a16d45288a4b0b1a16dc446888f0c7e15044488ebd1cd6269c0a085571b2634c42d38f1513ce071c1cd8d2d02e613fc774885f148618ac6e787c69a5b07f42a08f150282155c0f98ee1035634b45298eb71e16290c3c783b901fe1efc36a8a489cd7279c19181c68b6b292c3fc8a4d0a821634768888f0c7e3dcc0b98e9f0282074c0ef89e7112622f46c9888d1b6e16d47718a1304763a3c0b98eeb025239ac11c4e8f948a293c2718a4917023a3c20f86e08b6b292c526858d149e1504768888f0c7e3dcc0b984ff0282078c4f38893117a364c528885f1dd218ac52187c70eae16d27b9c14113ce071c7c180970486021404881d91ee6293452585410b1a3b444468db7127a25047bf8f7d949a1fe45228a4f149615042c68ed1111a36dc73c893d128229242018e8f096603e47be4f839ee6279c0e38a4d149605047c1812d048606e47944f838a821634768888d1a6205044d3823b14263e060fe8e909ef3149429c81f49ee7279c0e38a4d149615042c68ed1111a36dc0a0893d12823dcc03481d9012e024404282431ef229247bfc1291efb3bac4584f7b8ea23bfa7bcc1410aae29345278a5113ce1fe45228a4b0a82163476888911d7a223c46f888d1b6e39e449e894108061094315885f1cce290c7bc8a530ef2207e359881e9ef31d5c1e38df511621ac407c84b29ee7279c0e381411e523dcc7bbc1b91eeb04b41214f7393ce071c0a08a51149629342a089a70476284c0fe880f14820e54527858d1da2224c45e888d1a6224f44a085571e2a3ca40d5821f077236d41dd8a5314861e3c3df86b10da21b2c6e48de11ebd3dae32585e49e5711742624f298aae0e6c0fa4f1f8c1e356a61bc5550a7206e422884d90485305661b8c150512302a78ac7571e3e0f045294f078a7607da76bc871112539fe0dc81f69c37) (ReplayFast.packedGroup 6 0x2d8e5b58c53188a0a2c5b14b6b96f60a141488b6a96f72dec1438c74a05322f44494c6f8b4616946ad4019801600640764b7596b2305c1438c0c96cf2dd414a828916cd2dd6637828716e9409e01d80a4a04b312c64682db1755408e62c82db176540861bb900b82d60d0a5d4d02120162ea416e8ba2a0170b7c8055021976e317416d8c98a03f0b7c669501d998a324416f8baea0371254270501983be027a80bc03d202b182413a4b99806600dc0178b98a027330c1d08c96a0232dbc44c500f81a604e2806c60d04e5402e1708c48a013010c138500799d23cfa802c2ad04e1397e0d785491cbd400e00b81a6a00333a47e880ec9fff37740d34ffd8c1209ca10cc041034d085e2ce80d9042d083e107855d04313fee2588ff98ab23b427fbc58f1da13fd6092811f00413fce0228ff1816a03ba7f7c7171bd133c644788671b26164c678400380060f8a7f6c0470096141a7f5ce351da13e567ca888e9fd316447684fe787723ada26ec4dd10313f962b284ac9fc70f642134fdf9bba3f7c6f54fe19bd637740b58fdf8092067a7eec5730aea0eca1d7c3c1075e3ad27edc27f0c513f666cb8eb49faf138c73a84e09fab130c26085390b0e08e273ac54d1ce93f4e2a684509fa30104022850682233f040888fcf9f8208dc11a81bf08a53f36086811300413e460218f909f97173419e4f0390ce3c0a7e4c585093d3f1e10382349f8b14a429c844e822b104c08a84be9f8730745f2834d181137066e08cea9c571d447154fc1840606f41194fbf8e4222827dec58d1a453bbe1018eee9f7706b47754fb98c7201f43f288a89f6f223c7094e5f82fe164c72f4fb58406162a72fce5f1cb13ece01c80ee9f63115c2584faf84120cfa780c1bf1e013a9e753884911d63aa27d6c117046d38ee2d48e3a9d8f07f47634fab8cfe3e9a7d4c0d30b3a08527d3c77f0f3d368e0c18da29f4b17643544ca1865e0eec6504fa38ad6238a43ec87d09fd3d6e3c687be9c8315142cb87211c823d6a7d0c6870f3d3e7e0238f9d8c1a09e27cdc0491ab53e666dc87b488831104217853c9f2f187c30e853c9f2b219c23c4b3b967630ca7c9c7511d673acc7684f918c120be413c4f8f87b63a7a7c6cddb1da1368e2cb8da2858702cc1614b3b983a0d3c6044b1996762bfc1a78b189f170b2c1da4f8985a217927c3c1ff0b3e0852771c5931dc539861c88e609dd705fc45a46af8cba17c434486af058d1f660bf8eea8d331a643ec4dd39ba60722759ceb3111936ae409884a8353364c6d541a3835200240d148ab81a622aa7c2c18111693e0e6988eb49f0304a46884f7f9dae12ca7bec5530c9e11226d1c1af0e42368a77dc1af116936ce2cc8efb19e9368673388df103121de0d681fd0a8a06042cc8da109fe21dc43f8d31102a36cc10e400390ba000a7b9c04301d902fe05f80209ecf11747b0c12909893d363bc88049b2b06042cc8d949e433ba478acd1b1c253bee4478d931dc536566ca8e129b470e446d14eeb8722072a772ccf51c6b3a1c4464e1b80b620326f8c3d70b15373e03a81369b3f22645b78136875f0ebc3da4d839a5a28aa6a5c45d094d349629d82389a2733d4683c3bb040222346988eb6986f23b471a4bc784020efc3c08d9e8c9b010c13c46458c8a19342f24a538f1e0ec2528c6d50f7d235607f88d50961293e16a83b2949b03fc0994a4581fe0872521c621000a0a02367c07111ad1b2636786c90bc9290630383fa942707f410f49e7882e14f24a0c1b31cb924f63bf87fa909b081408e8230908b1d4428f88ec8d8b202c6988e790ca7386c10e43a389f2109a0e3c1b3043905261d1884d11c905060a487c5108a05240a081c70aa2293449e894114a216446e78653148a151c4f38a41149e02440428ed1111a223c6988db71b26237c36281f302e6064c7748021148630ac1058e771dc61bfc3ce8a130e2e3d9a527ca4d108a29446e78141038e194c4f38a41148a151c2c8855103de07dc0b981b9142629267718a479a363b42329cdcf108a05240a081c70aa2194c04e8a4103de349429c853b089e140c3ba4a418736050242fc0ff178d211642f89e7108a0a0c6a58148927f02d4076485f90be2942362c141035614ec0dc893f1426294c0fe821f07720eec52186c512771e3c3df485f949a164442f8a450a8e3b4444788df111a36dc73c8dcf029205040e3855109de24f44a0839b0ca21f0c5298779127e366c3ba8f210a661d6478a83b914263aa45218207047203e40948a49080612bc49d8457148e16846ee858b07e634aa49fc141037224fa42fcdcf028202740a48653149a16440e38d1313ce30dc5238f2902e6217c4d3cd93118b223c2dd485f82823b8c10c8a1301a608ec4d344fd881612f20a4ca4d0282071c27e89e70b260524422819902e638a452085a30aa213bc49e894107361ce43e08ddd14a60f6442f8a450b6e223444788471b26219c4628a471e9e1dd429d85331d4e290c3c48ee31426081c2c5845508ea034c4d3823b1b7e22fa462ca4d0282071c27e89e70b26217c52285b711223af42a385510292168c39c8ddd07b221141cd8199032613bc49e894107e6341c5098a4f1189341e52684fd13ce164c42f8a450b6e223c6c98ee4918b16cc0dc81f700d2021421180210802081423088c4949f05040e384fd0332)) (q (ReplayFast.packedGroup 6 0x1412865c41f027143263cf82c58ab60b12863ccc519320e8465450c587aa13c429e40e581be039401050c386120c143df50c1866a05c60db8170a17f148429781f295eb149c57a50bd8376019a089c1131cd7103c73549138072028a2cac4e70b2a1f5a488c9111226008249ec201127942ee1bb836d0e1e0d0a85cc1211a2924c64988933004142de1e18fc6a16b046c792c4cf1e491d6e3ad833ea163046c36a84c2a15f1acc36f4f8f8b2a3e3a849c5931fd53eae2cd8faa8fb306bc3ec4f1183663c4257bc66715ed41060ad9092a03300ec80c4f3786ae4102276c54d1e6d05962768164910f13ac443470b89d61c2a811c5b120451e8630587a09c370a8470d411f88ca047a802c03d20090976124825c9e0b15042c68f049f3f0dac7cf43898a9a0e227f2c3371bf11ece3598fe50f6536ce0c48db2a11716dc4499089917a1b8a6b5c4ef1ad5420e20184ac882f01742168416a103203c2b48804a0f7081c2d987890b4a162a828c7510f6140ae11d81b903ee36fc721502389e20f542ab90158eae14f27c6c7812055311e29d8774971f32dc670835518b921f6390887c928b3e344714943928619fc343894492872634340894296cb2e3c5b2828f052a311a72cc4d51cb1322e0ea853c98d30ab413a4b8f971e322c1438c689efb136472c451da04632521dfc3bf0f62147410f4f6b84ae2ea273ec869112539661e983d5013215542254e3587a60f547be4b278b1a39f467a4b23855e39ea589c2af214d2c462a785069607384c68d8e5895f703641074af785da1aa2573ccab19720d1c62f4ae592ca0f6c4b7489b8172226a571c26106dd21ee74c887b0dc5043e0878465097d1e8628183fc8c87190c7b5479b8f36156c3d04ad18d021b7a0e3c0ff038d2b3e4468d31038d2aee2d9823e8d8738d42dd46bf8ab615a4707456d947e0f0450843ff808a181c1ff45338d861afc2f2435f8b6216cc1af85330ada2aec1e5456d8a660d7c8288aec8a672bb456785b106be422c3e38b030ada0cac185815120f614cc1b74acfa1160d7c17f814115fe1bec80a456d864642221afcb2721720d7c1808b0e86bf16c42d7835f153216cc51390b90ada26ec8248ae48adb15b48578ace8adb0d7c85890b686bf42e41dc857d0af60d7c184830705fa0ecc5688b1315ee42d43828b1086bf0ee42d7857d0af616cc1e08a1d20da0ec41d9833506060c04169835f0ada27145718323064e284451183930d662c8a571c5b3048a2b8a2b6c5b3124e248c84581410a6214d42b6819706c2008403380851c86284419580ed15f641c22b6c5350a4607d483381f286bf15b4291835d06be37ac1cc85b30482420a572d08106022b92571cae706fe2b8a80dc5af203542e62be857b07720b041d9906ca16f16bc2d885b3144e2a6407f89baa16b16bc2d983bf143a1acc5114af78b5e16c42d98a75142e29ac07f89ab064e2bdc53850b3855e09d2858caed215f0574596509d86c20ec2838d09d1585413612a82530769405658782dd16692c2e33885e490a3092c4284b01956e2bfc1438b0695f335f412f4abb8afa15ec1ad8ab3a13e0ec2558cab315f22c041478ab095672c2c559828915752c2e14382951615386e0a68e1a9643053c0764b03a0e2413257dc6f7202a2bec5818b01050a2c2a581c28d05262be257dcb0316420a2457d50ad80864052855c5411fd542a60a88242a14f180c837c04304e941462be857b2092055c828836120dd429632887c6a147180c85150518a6a16cc2919050a1470ad4850c03d04e941be837909f85fe0ed284ecaff05c22cd2299d04902ba055c2d9824104aa15ec29885330a6a15b429181f506ca05ac0cb87ab0df61dd418280670bfa15f42bc85310a460bfc19180c50042175c1e9844b0cad426e41587e500f1426603e87e51055425e2e986a8a12b15ec2b687ab0a6616c429187c70e021dd2849c2bb0e060caa848c5b10e0a1f1a847c5b10df61f1a846c6f70655422e18f9089a0922bb2843c445014541ee1cc907aa10b188414050838b66278450f89c503022b5a840c0ff159d41b62d885b320d341b48348a26a0ff016c140507d8cba0b1a83dc5b3048141e6097805100f125063a88940a0ef04b411f50758832136a5a2cd7d20b92bde3598af702ba2d12839c54714f541c62d887a70f8d3e2e2be857b0b6216cc7c583caa0df16c42d983caa0db0f041de8a16a0d7014c82d5069877629d2833c5b302ae090a826c57b0b6215b482687c6a0cb111427150638cbe0b1a830c6130c71417e09680eea0bb015482dc61904f5416636c9026a0af1a4c2f2505580aa185413d505383fa164c108505183ea0902827c88d19e9413639d87aaa09739f42dd50498b66090a823c27b208b18e4821c88b106d41061a98c60a07f00a45b0503d8872351a81dc07d10ba1f9a81cc70f067d3fc601c813b1fe1409e33086a49eb301640ea90268d83153c2d18f58897b1b0420884bca06f168422e84c90d2a0fcc24f411f823e34827a3c5a51e8d40d621f8601007e0ff2819c169017a0082818c5471fd140be2a385bca05b273c6f489d0a0571acc81587af0a2614647688ed7095940ae47788f110e2376c25685111da13ace2a8808b033207c263ac5471d65314e3258774988b1dd40fa8b7b807e180421f83fa96d7199c30482f10d51) (q (ReplayFast.packedGroup 6 0x34146fa4e638aa2398a336c66d05ad472e6568c61068e32ea579caf115e6162a5f8ce791b6e472a5d2c369186d2e5605680da853b016c14e80a491672e644598b95006a2e92459c02d00622fc23fec17f1165062e3fe818aa3c3163c2dd4559916e230473c8ddb0b7616f42ac851109593b862d4858f1dc1477e0b4819ea39712cc25885191e792086438888d239620828eec41f07c1476e0c48b96a3b30e64734ce69040640aa8ebc5931da147560938ef4a2fb19243208dfa9ff729d43598a7090e339e4698917c903b20747fd88710a2212ca410c5bb0b7a156441051d38b2216ea110c223111a08828e8c88f11be473e2c8918a91031cf42a788809cd7022473541138136044a8c7c541231d3e3e2a18f8ea00313bc8004e61835e3982334c6691bd1473622f8670a1af164486b8fe8a3871ce46f451a98caa113a876c3630e971c3c3a543bf840236dc6988781077d3d260d991a8844303fc8e185bd0aba156428882211e9243b2410c5151041472e2ae85ba904303fc41084b0a3931d5c8de51c78daa46f246ac0ff238616ec1dc888d0f7e34c473c86b111a9471681a803f07fa182c3ba51c38b76088c44651c18c8210342244ff98da61312461c0ff0a8e16dc201888d1ff239e446151bf8d6246f61e2893aa37718cc84551b9882242e28dbc88d0b75382670481c8a36b1de43cf51b38e2e363a8d8c4f509e60cfa3d9c7b50a321eca8d7c2d3018946b60348da4a357344418784fc9deb117486e4d0180e23bd235fc549035a0f043a88feb0d7e157468051a98ea234028d3c54f1bdd3c8e79188f09deb0e4c0e748858e321c7444242239cf234c407f82230442146c77a50b1899e42c28c3c395230d043e267810ea253010c89451a58d0e11e28d1c461018937c62788df0a343129c251845d09c5467e2c88d8ea19b0954866519d937238a44d9519b810e349a8ccc11b0996117426051978d461eaa8cac4a3094a140c7b851938efe46462c88fe91a321e7a3ffc7ff10b1463e2c684faa31b13d42798342a3171dfc8c4c6810f3d09f613e90bca30f0274693503780d207d225ec4ef0b5e117426484bd206d394e2d78e52a30b0fd428351838d62100479550d9824243628c0c53700cd45fe42a88a6a2fb03fc46ac8d50a3612ca8bdc6d509f9448e03a842489fb117426384fc9ff320746988871111a3fe42575037a06e448a329c45701fe194a8bcc21d11aa157473c888d19d53fee40e8d3110e222347fd4e318b4a38c27b1cf630b6d2e365c68c63050e3212711c52f0376388a8bbc1fd1d6d45d68498a8ea2e7424c4f84a498b2629228b8cdb315393c1e2938f069e77359479d8020a2df1acc4fa44ff830213fa8b6cce901e945ae6f5850d0a9a351a8b4c4071db5459e3038d5aa2cb0b7460d5163805217d412f5161808e069a3d0c0490f41213e4278836a2bf05cc6ea4ef78a0e3bdc6f5515d880640bc4468e791bbd456e023827094a30ee4528515999fa1eaa860c191218101362aa81990099455e7238deaa163102c858515584aa094c1d64e578e8e395a430c8611125454e0b98ee8a2a3223c6c98ee2a29f0b4c18d514d8c0e18146ee480782e63b8a0e6c1cd100e3a6243ac0410341208643a88210439452e2cf8687227e393e727879e9a3b132c68e51498e2e142a707c3bb1c1d3c5678a8f86a28f174c35345dd8bba1a9a8a2c833094d21f62cb887c9b0f13541f384a080c301846c34e0f8b22383a8a1c6fb0d554506014825e9407282c50183db140d430610490c09d233a44250513f8b3a036410a4d339a66088289ec4d7094544ee1e2912ca2731d241f9850c9fa3034410a404d87de234c7e88fed0099432633f859f01a60854408881510d22394864513787ce15346b78083089544d61f3844c9ec73d8c448513388be0b5433844b7896e14f2898c46f042934a62cd8d28a25f393c10a46c581fe115c36282149b5310046d44f5181a63d447d4512d85963f7243fcb6f10fd44ae22b84aea2530bbc8704f3985b23ce2893c59b1f4144963a287330bc919be341814088d319bc23451239a56162a890c6b1127511ee435847a9adf0f546b7511f8c0e17f4224511d8d0611e2699cd330269446e1ec847290fb060c43e51198ef21dfc53a459588ae165288bc85100a620ba88ac7450e66372a889c7430d3e1eaa888c4cf1a15443e04d84508a2f115c73c87fb0a2e377a886c077039d442e0218c36a213313c64f834d17f105260a48dc6a20f15fc26251058c4e0a02877c5c921dd0c5e18b84c49e3f012c78f510386ce44060238276a1ff181457b50fd8d061b8a87dc04721c543e61308376a04340841b750f782d60d0287ac5d10bba1aa27d2c5cd1f4911f633382d688ef11dc2ac847ca11342244704ecf886e3b3a879c16b06ba0cfa878c60904ed43be2e986a4a1db03fc2574c2580ae027a5f5cbeb184943ae30682f320dd2fae5f581c516b543a617a86aa8a47148c2c550e78b9a1764352493d8b5a24f2872c40f08a1438e3048278a1c302e407850df859e0eca61bc60d04ed206e40d8c36a1bb104c26250db8b5e102c6b550d9824e008286bcd191b8d435620686288d1b1a342f250d38d0e035423c4f9b8c0e3e6a087c40b021d434615090cf80b6028a813c4c1098a102c2724f5ba04e3d6c35250cd849e0db2282c7ab0a9a) (ReplayFast.packedGroup 6 0x41122e2c67322ca3024414804318360b6413890a721d630b431e85c517c91c8e382832a8b8b30cc1a282d90e4600d42f98d6d0e521f4442d86810b8a22a431a463da1d630cc16c8043214e30b4138834506ce0d846108c1d0c7a1c8e20c841f25522d5231ec7090be60b643918b55029a216431e86d9065518f631e8635051a184c60983091861216638485f3079e197412688a50b8e0de43098c27061a30c2391c5f300560a5c42c83e10d0e1a0c39188c90c79216642c885b119a22a439186810c7935b601a8d6ca553053490a80ec831f358401a84f9031d494602c81dd013d411e144861500aa411a31bc0550c6d389e1518e2690bb10642478f6e81ef02d407b47e790ba1f9c03f4829a5522e722fcc5f9083e0a547118829105a233444587230b8a18ea8a1d165185d04f637b813ca087185431b499993824aa44cc82d90c122d54634c03d18d1363601f8a40933326644e0cc1b05b630224ccc2d9255218244cc8047208526666c68f1f18524aa403482d917ca27048a18c2103de26628a1c36905563ff2821d0fb04ea0d841b38299183a30841bd8c12940b410c31d49c1940a30ca4ccc1c51331267642088509333267406a80d9133126764ce80d1138136366c6860d05b21d0439c827325520c943554d8d80d20b649548d8d1c2a450a6c6c54f0c1213bc127804721f609d41af8367055e1dd437d85370d561aa43d485db0cc219946c68d5308a2138492884c4a55330bc16f8c1a940b13e44d980d101aa28123ffc2d901e5063e3ff818ea54f1064050529b812e4a6a952cd51116142963a0839721494a8e69d850aa097164c0ff80d120954a86123824303723cc294fcf010a794a6e2ab929aa53b100c25950d388ae434a914d22919e94a6e1cd81f69f43167c7d04f3d9e7a420a938c0d124e13a7e0c08e9ea533164c6ea486b90d61e7a94bd13f0ad2449a94ac2070b154a4e0b992909e670ea479944ff8b3213fa526c0d30ca61fc452652918e82469a947c1fd1f514a362858173041d4a2e2cc818104214a263ab8d80a50f16740698d16a50b162411852838302164c2a48eb91da14a0672d8deaa4ff168c2c545018a02478293ec557073207d293dc1b907863cc293cc73b2479392672484c4a3b3155c8ec5277812207d2731c7411cc549d61d683b3041240e2939cf970cad49c68fc85ba8d8b07f406986c4a4df01cc09c526d8e2e467a89bc117216d18b62a9862c9b0f49ac2c3857509aa39d46c3804d02d2477c07091371cb549ae2c3857509aa0fac07384a08ff3169435187f8a4d3154c22851018c1a4402933c3611bb147762f691dc912f081c3c783c70765000630c865f0001170e4208d431a6a170c44b52658572195a5c6d26518860a3c5c6526584ae0a545c6463784f6410c31b4b4980562d22931c3c902521efc2c28589098a14e411c50a5a14a1dd2930c1b7032248aa92fd023130d030669c866701820b5a92ec54924b7384c4488e070fb1496609781c8a4af13846f484e281bb197405780dd1a920b1a92ac25504a60eda210c4730db61082929c1b90461494609390329a7f34fc06e5147837622528a0c5c9228d388e2fc91408c3b06dc711443b8c3a3e5c21d924f8a9e0ff2926ccd519a21b6c669524b836e0d0a924c2050461491e07985a519d149160048342a487304c1458b5499770a441458c4097f332ec5fc5241a4820d2c1aa8c4aa483313c1a78c9e99773a0c65d523f855e385a86fc0211aca437a749c5991d253b4e11d8ed2a47b16943518d089dbb1794695872f066e3b728bfd17f0c7507ae0f581db0a7948ee0f2803b056e050c61252399cf236dc6ef92378a321eba735c1bb1cd546262cf91889a3334647fb4f2182fe3c8291ac59f0ff948ce3bf81f8a45f081c91752319e261792917c3c31a1d05263bf832f029148b61cd8d80a4570e646e1522997e22232692cd250f7d489e2a487d88d2b1a542f24f638a8e100c7b14ef791a63bda912c0e301d60082708c2331c2208e2585c4f109e615fc2c08b0aa4472f94619835718411ca62fb8728a2fb45f43df4d3785b21aa2394c4f91ada34dc39447d189f21f446b652218a52018a90fcc270742306a90ec5d30cad486e310806380ca0a04031853c968b2d1412f521981da485e05b8230a42b003c00380a2a427484c5f78c6106a2312a909d21317ee0d3c601521386b20d346565211801e001c04f520f806a339a906d20d006600dc5fd520d97de00d462b41ed83da111c053520b8bf20d64019825e820f02cc2e081070fde20fa904c28504bd000613d8001058d3c762c482388fab15546b78021010e112a393c2030461194e73c8d3103fa194a026c0990aaa16841f38e7509aa013422581931ade038478e418d82c613e4384818d0faa1c9a673c18d0ffe0f92078c01b001a03c21b2c36519cd481e01b882510aa097434183e0a40b118c2625203911a48063598bf09e1307f478485ba959f164c0fe8acf0b7547fe0fe8dc4a3fb166c7cac4570cfe3e542dd51fba3c247e68088134a3ef346c7745169880a45a28fac1f703e6015c01d9032a3e700f48f8c60304ed47be27a84ef034d47b6387833c948f166c0698a471f0d44061b59100a3d70144012812f00f947a62f6885107c2215441851e7856e47960f3809e9dcf145477351e380ea2e02682c2070f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x253471c845b07320e140d881b503963c147b1822382e640da0e5c3dd07be1f4c76d88850e1502860508902838f07f40e340a1839615244b389151da2003472c8b03002a02848e58223120e1b6427189111186389448749119c4a2622461c1af1122381c0c088c2920f152448a8ed11122381c44685a9001a007c00d8015035e241c488890f122e139c2018ed51c721d4448d4907a35206bc461ce1912b9072e0e58b03048d072e11191cb0a92003400f89151cb23b440d088911c0e072c8d4890c8397154c1e983d5078637fc5f381ab0392072c034844f0caa175c00a8281047f0dfc5f04223a3962c0c4b3800d003e006c00a812b122a396411f81a11186154c71a8223120e24b40c0899515ae4b7a111c549122a3b444468d3107a6003400f801b002a03fc8a981ad044629145e28bbf0d620ee40fe8911122e13e43598bc912361d7c49d48c38a923b444468d31001a007c0d0823f002a02845a681ad148a230c0fe890e969b24a4483892d00e62d3271ac4d31c692d360c08b4c96072c0c8e5c99312a53cf63598f3c9d330ee45094995926a259c2ed85d70dae26544974df18c663a62581cdf1122a2c0c8bbc6c3130d37c66f88926960737c458189269cb30f4c006801f0a9e16846ee92ff162316845884b03921a24544b38df10b76223469887570b6245dc58192bb0a7e153c2a985a912ba240c4b781b30806139c7c283811c712c0e48a89670f821f0c2dd888f11be223473c8757237a1ac42ac83d307ae39644bd895d12fe420c2b29189028203a48968575094e19cc581512d878a1e3c2d883d709e244b42c54df1a26e0f5c278907b040e259c11d91cb25061d5c3c783c71bea37c435885a11c2214a40d5890d120625fc4bd896f030222847c285590e2e0e348968775028218ac34086dca507472c1eb84f120f61f1a8e5ced509ae0f4c11d891507ae13c483d8987121a240c4bf87790b76223c6c988df0f3e19cc89e849f018e168410791a9830225ba76ac7571da9375e6eb888ea2f313e46005153835a03fc40e917890e3164c0fe80ff103a21c495b504f8f1e37c41e3912c9f5b05cc9694e658b2639927d1c1730e2e2052722c23b03723e8a472c23b0372391240ac59f1dd220544728dc68b6b3fdc76b85b49f470f247d64f9384763eb2210ccf511223af444788670b1a151c201845707b610848ae4f7d8efe16a422b8fa29dc301cc770855312b93b861e983d500d201cc8d4895c96071ac436f49939326240c4b9890d122a0f4c7be8e1316061b042a7888f129a25fc6c987411dc13df6941896e9dc3454c2854d83a482472a4c9c967132623ec6c189270372497c4b9891525b1360e4b983bb044134b66968a129327360c4b3493187a6003400f801b002a24b43608930922b3b8448a859f0b32264a770c5912605360e1e98d8312fe1b047708d311b6e3df451589269efb06e4754925e9dc325cc827896e9b0725cc77089651cb225742a38f7d124e16446c14f7d8b221dfc7c94ee192e624340ff93070efe25cc28785471dc2257446c8f7d1f5625ea983c5910efe4c1c4938f938372497c1de8f92a60f341c7fb5305929a3a9c4c352df8eae4aea6a4c77f0b3e3e1c774879f005a02bc06d8d4920f926463e18990919708ec96f47258e4a232c34453038b2616349804bed89b238d2422c1af108a3aa24c9c3d3132526563598bec932726543608992a6030f4c006801f0036005448886c112314bfe3a0819ea5fb1e246f852d58a9e4b5297dc1b920454be63a092d0a5ef15442834df18b66081c6f852f581a22e72968c55125a147ce15a91f2a287450c60452f38a86203a978c5810af614f2977c5471d3147e68fc8ed09ea7085409981fb1ea54bb62d18ddc8d2f054c079468d8d2e1a32975cd531bc9388e1aa8e22a1db183487652e985d231a2973c2b117494b960238274a5c7376c8e94e4d8336393273dce851cf53f2e7e58276a5c33e5c3ba52df83724a6a96ec5a51ca548e63599238a4531acc91452db8b1e4b667918ea89be708c42c38df29adf114422683eb1add36260948d88a5af161c24f52d58e82142a960d2c123c14b4e06991e11a36083a968c19b0a154b3e0b98a48a59b066c94852cb837208ec6ff47b39b6e39e435987b2a59306e4118830b04653e8e7d18faaa58f06e408b8230a58b04a485b52c39afa214270cc54b1c31362e7f68f9c8d7b14dc3aa86bc90ff21fc807421f83fa3b8c6c5821e9f6b13d47da52c19a363ea234cc5a50d310d963878364a57f15cc3384c17982e0a4c60252bd9ba2072272fc3911cbd42ce805834306ee00248594b2396460dba8eec02b23b94aee00a801f0382431295cccbb16d14ade10e888d0a2a3b4295ac03b03494ace2a48d01835e340225ec5a109794ac66cb8a2a8dcb17f437286a6a55f015469a81050fde20d2374c6610dd21aa2932c43724c94ab62478ece8c6f185414686368b8b171433982d9105230a44ce8c2a804f0714013807e933b055424780f28c73184c31c899d11494aae381815506554aa612680b300a21f220c6c4f90be60632673c2d9162506360b1818d0d0e339a8b2c765228d41162a88ddc8c7b0a3c31e48cd911618ea464c039029a24fa2e2d1651812171414182ad055e0a645aa8c2d0c7a304a42cc8a90c7518f630a841f005617cc8f488510d06) (ReplayFast.packedGroup 6 0x27a43c7884b13da27e42a4890d12161d5c0e1878b0f1a1ddc2b990d710fa1c5c4fb854f0eea37747f0864310664902707c3911d21060e0c189f69b770804707484b8f0627f46dd884b03723ef43c1878f0b1215cc53981ff0f7608cc11d89b9154a164c2ab85bb111e364c1098e931f5205cc54f8a8d1bd647b40dc858904721e0c4bf897d1e11212e3c1884b1449404e30085ff1bb9212e7de87830f1e1ddc4258a729b7736ec7de878324ba2a926ddc78313b5212e1dd884b1b753f4e00480a29f7b1e0c5314f958b2616da7c9c6db232136ae7748dab24653ace7598c7c9ea3390c0f84f378eea47cc5814f11a026329a784c171100a3542776c1e11dd93b162cf87770ae6364c46f82131d8a1e7277ec78b0f1e0cf2425d2b110953ace14a8c409d3f19fc8448faa9d230cbc64f4b4387863a3a589cb1316853a2e1cc877498a70e5c6294e5988e22ca2727c1e7014d38d621c8f189c4b405c55a4e238be61a226f0c57f09de15bc78f8d45086e1292278c25309e613c433386090bc92c2e3108b0a9b430dec5824d6d90a6350c83e4d4f8a5a1dd26a4c03d05624792696c4ef09ea14bc29081a703e90ace15991f096170c245854d25855e1dd2682c60d0ee9300e01f916697f320ac42d8d6097db10640534bdf86b22d125eec6130c752f261868238978b079495a4bbf883e259a5dec23904852e4e29685210ee92d362bf84ef0ade3a441fc4b4989de13d443a4b4195b2071455a45238a42148a427c28700520d4c0e2909b24111aee30c905d109e1aea590c70509c92c4e2388b4096072fe479b8bef06aa300a572ca8107b62a7a56bd1a109c9294e32f906b1a9e0b1a4cbc7c7132b1d9c3d5499382d606824c8c20714a5263e2d08ddc931b107c1f14729806a1ca24c5c53b24411ff62cc87fc93130f1c6824967805647a24acc5fb240d255e2c98f0892ab009483c43cd8a820f324a1c58f0d9d09f6042827c926b151474f493382ae479a1f2c5fb07c924c61488e228dcb1984372492f80d22d220f6c2bd03d924b62fb8d6c853b00f414e492b807a4b9a494c2f31625247e17c90ac88d3030c23448818b422202282c5a30a0907362a581cc923b168c8ca45178b52145a48cc59b2349245e2a48e8a87cb00dc1f249119b4228aa487c5931a5923862ce88e10ace15947278fa891c3167406984791ea221a42b488e10f3d04460dc8eb30221087e0d9821e920f00e449f4905807202e459048c3808e0d9c138485f808a0ffc24d8fd3148120162d091848fa317dc3e847b78bea40fa3d8ccf90a7637d236bc6d524c51b167d58d488d4b0f2436a812924c61edc69246538daa06e41e4812924c608e429b8efc8bb702b408187ea8baf14dc93445b58a822012286c599019e061c108421782e6085a09ac0d1026913fe6ee836b0a0d10861b083630a190f360c08fbc844306e47c940ef8b464bf2050ceb51032364c749401592e602840778965002a472c1108987040e163c4b387c112fe44b44bd8141121a03647ca42219daa261a00ad1cb0142005407789650f5a081c89b83c30b1e0f4c11d85bb121a240c44788910a92384431f8e070fb214a429d894d044225bc36090a50e8224e4285817310f108860d78549030213fc7178a4b10f21c5c1c6895d1b0224e2078cbf1236d03be05089651326254c077897b01e21d5c4b387c1237a1ac43d8897e81e3249c2c7917681df249c4b380a1002a2fb42d487c312ba25944c384030a8e06cc1e087511fee22346988e390ac63ada00ac0a112ce006c00a88fb01de04ac110842101e224cc4c7858f0d8a2462078c0f1079a26448e9888d0ca62432078c5b50ef23c442ed85cf12560c84078891d0d5a1a1c06a8b928b6b03fc49589330f86163c49a877906422474869886911c2449a210c7c50443259c47d83d307aa138411087950b6a03fc495892f12621f042108cf5126a24a444986b30aa6112445e8de08b6b08842708015003604ac4b388fb0bb6175c35287c10dae2f7c35985b512691a9649785b58486217a110c4e1002a006c095896711f6264c2ed85cf0d4a16d43e387570f1e230c5ee8221125e26342c788d484432414110882107724482482c92b0cfe24ca461c0ff125624bc49991bd0d621ec62ac8ef88b6b173c2ed86a512aa256448f895701fe19fc5ee40ef814216d48e587b112ce23ec1e9800d07aa006c4b2897f0b1e1b044b780ef121a15040698ed1111e22644338b6f250e2b944ae85531186193c2278069026603e41e188f3a54242da461c98712ce176c2eb84e10dae25ec3598bbc8b6b472c3d8896707a60f543ab8ed50f824bec6fa84e1132e263c48286b10a9216d42ac86e1131618ac2a984488f63472c3ca85cf0bb61ec435284e1118630e44a1904f0f8d230e12387950f624bec3e347b192ce23ec2c885bb111e219c4b290d30e170c840a041cb8aa6113a050cb0311f6072c05043df8ea23cf21e6c7c31269072e4b391cb03960f343ab878f122a23521e6c1cb12ce08841e089868397249c8e58b0312ce37f41eb84f120f625fc0dc925f122a16ec44788df111a36dc2d98557037243143a683d30ef21ec43d783b90d664a844bd80f91c6a072c4b785a124da37720e5c54109ce1de448a85bb111a36dc3d786b70d6a1ec473c88910aae16a41e6890d11e6257484084031e36)) (q (ReplayFast.packedGroup 6 0x3a828ccc2070786384429d85390a5225ac4b78aa10eba1a946fa8ed515221b2c54e8dc91fca372c8cc8c53146d4666959926311ae26cc53d806909aa0fa42254f678a72384c4488e07111e237c4468db70b261d443bc87af0d62466451b91b3153a207c7b38a90a36746cc328c53b0a520e5c3288774a3331ac495989b323322a443598327153928a64fb8a9f256a28a495b8e13111e237c4468e7915421f0c54e875d0f1e25bc4b58757072e1efc35886d50d962a446e48d81063a29ec0a090830aca462295bd2b51452384c44988bd1122381c5508a370f1e4acc4d983270eae2a743df831f0d622b440a04a2987720f1451452b58d7e287a958c5391e614a567e88569231128a67468a28a4ff0b2c44b45b9950e27dc4ea8a6d0f8a16e479ec7c1154116e6709888d0d7e1d443c48db71cf216944b5896f153a287c10383c31c2214a42978539037e06f483d8e531e761154548927f1e7a03e453d88f307d6023c2dc528393ee275470988911c0e489c52e527f8d6612c2781c0d1041d36a68958d170a223c0a68bd12b1b52345a93bccd918b60b845da52638a9601dc6f8525f8b660cfc19d91b10e264a52920c33f24253bc67788b5e9dd70a2463841839dd6060c4df5223972e300416f8bf4a4430e444e3521f8aa2079477b4fb980a618547dc52198a4a149c31452078f120ed28f8c41f1e5d3db619a8d6289a30f541eb801509a23db28f4c0b905ad1b1e01b85a98bf62d12299c6c7002a14ca2cac5a90b29479e277927ea3cb004400281a6a39735447e749078072241c90c4d8b9b1637728d4c16f041935ee004816f1af5400e743880a9f073e0c4054c23802e00240764c17800e400a608c03b033d1936306864c981b00f4138475d8da21d748de4c07980e305c6084c07980e308c1428c0c980f0a241468c0696a72d441448b52a34b30845aa8297185940de0f981b7217533be6cf8cee86970d2c81b8e0d1076466a81bd0370697308460e834706960d246198c0922022f928cdcc2118120d4c5f251978b4a465a8a2c5870aea0bcc8a25037a336488c69e8009206d466e02390f70b9a09da8cac1bb2335461619b8714a2fb16842a78ddca25f135435184a2a25b1a8c2d291a08cb717c432d4dab877236aa7f7cfef142105261dc8148a24f0cb4890c84924653fbe4f18a39145e07f47018a3f1fde1f0c51d4fef945634c4446881911be0eec0fe859f1f5640bc6e28dc7146628c47f78a3690d719fc43551178b0e15d407384cb0232128401f815e9d3b034474e4ec188ba3b02869c39701363692284c77d0a121e7a856cde91cea1c5c0b98466a14b07d484dc1ef212f06e41215089911e478283cc39506e13ae62c98eb919e9413e0d1899306dd40fe34e84a69f1f0e5493b44678b3e119a68fcd1f1f1d26461e38990a06f0d8c61b50178be600c41f04fb78c120bd4634848d1f6d3ef61a281a69f6f0bd46a28d3b055e11427d4c5ef052a2d82578c2db15f9051e0a3814b15e214f27c9c5c9212d3cbe1478f2e8e571cac38a4f4b8b4a1292797c025222d3c862d08e529d8b153c29e4e418c060abc32b4d198aa6112a655c593134e083a435c5670ad221ac23c4ca183fe43224b3c7491bd523160ff859f225e399a43ecb0321ee360a425d21f18391eee0028f4a8f7303a425245b59a323eaa119c87d109608cc0ff859f0f161e3c2c485810b621d5c72085571e421ee43dd87c3065e0cf458a8ca10b6a25cc4b88a21154606e4737823904761a9429e8a931efa3294271841922fa10c42148ca716e6328c4b3830718d916d63dd832f194207fc3bb85b50f761f0c3dc85570b3e32ac76288c49957307465587570b121ddc4b7896b143e2a7411d86a5194a16ec271888f22fa237c65386db0f3d3c86720887d109608cc7978f208d8b473c3624eb39d662da2797ca5f0aae1d5c0ff85b10f761f0c7978a1514560eec6e288191d8a2972797ca6114be167c2c485850eee16042b9823b037208e44d4853d2192474c52c888f1b26237c10a879f018e19cc25384a5085212e42714f218b121eec7378c2707762852784c541101d3bf633f8aa29c8308cc77e878f0f160cf43ab887d10961e342c487770ae61ee43dd8ca11e12275c5108e411c1e384454d87690ee206f47ef4f09865e328479085b5120623fc4e289d51c22153c29c81bd1fbe1da43b3873d193e17941c7862904fe271a77ec87d109608cc0ff89cb14be365452e854f1d8a3eda775c18902fe2752656c0071e5d08ce3c782330f8629c2119c78f14aa21f442582330f1e32b44e6855703fa29bc6d98a6d1d8a3a4e44791d2995b07f43c7889d1b26223c7098a6e846708cc3c78a6e8467212c43e87570b3e1e2c3c6878f0eee16042b985b112a2254c50b8233195a06e42ab85bb111e237c3ce879f0e2e1c8433f8a6d14d237ac44081e125c21792656c87d0f1e49744e642338f161e3c2c487bb067a39bc6138233183a27340d583791dd521f674989e310fa26fc2ab89e910961e3c4f685890ae61eec77e832f071e328464f89e10ed239bc6568eed0e4227da749c87d137e155c3ab890d0f1e27b4485884b0f161e341cd86430eea1c5c4fc85911b8e3a4697188e290fb212c3c5878d0f1e1ddc0e189e9121627b4486887d067a0e741978643194e27e42a487b90f8632ac7c989fa90fb) (q (ReplayFast.packedGroup 6 0x44cc8924b43840e2d0a34ac06901261a5409b5337a60e005493d85510b463ec46f5413181a204c4107418d806a0632800c0f30b424002603c1df180d4cb66f78d468d171a2c24f52659d864cb27c4cf890765044611d81108fa300d43e84c538e7e314a899c793226540fe2d2903ea25f03a4897498d8bda26328c2c60124c9262e297898a8a670f5429943b78f1e0eda7d4c0291f51405e23890168f231e448c2472b8eaa1caa49ac599126938062a88e00a55b011495650b3a1660cf221dc5c908753cee8aa8f3a8c730a3c31c46bd8eb21af230ec5350c394abe05992aea08f17bc82352658e0649925c6c069171934ce07f8d32a66b0cd47774805833a2012999cb8d170112e625c853ca663118473a83e709a6064c3ea532f88ae3c6a7a8c1b9047636fc7a845338b9e177c299532d99f6395a995c27705f5236e04d88daa6534ca44d948dd8e2e2372994d2c101b5455e1cc85570e82066c96692f903de2bd48ab532786ba1dd223dc68701b2452c7d0856708f53ebe0b985471491243e2a3890e9c03066440247db875a3ebc1d946dd8dba1f6c45c85651c011cf6396873d26454c967f293239b9646f2958c7570dad4a061e18129256212fa8a4c54f0e824a023ced1e125a64b04678888f02e615a41ec88df22921e72678c0d319e24782918c8811bde37646fccdf91b9531162a7874103364be41cc8c44a2af2dec3ba4c45a59a311289ac4ef110216846959230a193134c89a4fb1832606646a84f138eb238146958f129daf3b5c7d843ef87de142a334c5a10cd121ae069886b219103be2ba81fb22ad030e0778741040e13bc2d987890186168c36088091a114b1e11d92c681871e24103904d0b66168c10384ef0f12162c70a86c100921ce42a7930f1a1206545208d53229a38142f280a90c8200843ba80c306ba481a76bced70b754c86025844ca63f1dec76d531d87da142a98dce751f4637a289ac64f22694c6672287c6a38313548e053179bd2195a7e6cd530d4d088e08c92b11a3904c611181309ec300547e64e819d020dba299c53307ae3d8400a531585c22e72895c5830471082e2018f1b253a44ac22c820a9a3f347c107513d818e44f2204c7cd113e06d4204851ea627120c07943af8ea20eba3f8c1350d662fc43f8530d832e4c32988c1bb010207da987c7890eaa0cdc395530d84d60dda6f3c5a51bcd1fce2a180750c660f6c80787f3084d3a06740836ca61738143ba530981c603ac7808e8ea5ff062497f4d0d840e0f0c6865307825249ea713c5fd1c4d4c0e10383c31c214bfe3908466a5fb18cc21350578d42415a399c7331fc94b9e0698b269f1f065c7c752e399fe0cfa970c3c925be3f0400a91caa5bf0f2436b81290a7608da95dcbe5185213e461952b79bea0f1c29d8f30876f0f1c10383b6a56b120c249858a93cf00440db89e69b971b5400a8dca995f327c6388383195d4a86034927ca52f0f1c479875713111b160ff86c50efe0e9a7dfc1891f7d347608c8d1ca5070f1c479527182f23b6a431d26b1ac91f7693180770fba218a8fdc1bb03ed46de6c99088a2434484475511d81a647ea832d02709c134067038d009957036465542c58f5e036434182c491c319fc4704e5d8b0a161c1d84d0591be364c94b496d8d5632da424c0d922391c960ff913e8ca705fc70c43bf9a0e16f2198c3bf111a16f428a85131cb9036e8db896d01b60cc40a0904b136639144b7896b15423a9c8ec8a5c86630cc406d91b712da2a1c2c98725109216e44478d050ca6237c54f8e670e2e1dfc3cf86731b2607fc1098173042a031c0dc85570eae49c452e839924fa1dd481a9065094549c61e4834504661efc18e9203861e0c0c11c914505f534163e0872490933914392ceb1154116e62c985ba8663036c198920302810cc63e180db0f8a16e468282d90db207fc2c98a9f15423a9c75488eb1092237c91983a51b1e1e7c198865d0be21c92901c327209626ca8dbc0db2367164c50f8a2b235f34c48db4f3d8ae616142504d05877a2a824b6c0db13aa25b46828a9d1c262244703888f11be1f0454f877f2312050479e89b325660c7451b4f3d9c26223c46f877f1bc746246c8c31f028134164ea80db155f3abc550496d93aa036c75787c3154125a60ff8fd08d2b03e445845b98f021dfc55740db93ee036c536420b8d6e196a086c0e108c2082c08691ae81b716e406d8969143e37f496583c3254226cc07c81290b262a4434a85bb11322dbc09a927f02811a5654e8aa1240616ea345c68b0d2925a636c87c30f8a25ac4b7896912da287c54f8aa1040e06e46fe92cb07864a844d980f902522a448e9889916de341452e90c11686065c6c8927c9a0b474c4468bf10d6e1ad444788df0ef2164c8cf879f0e3649c432d47e98c923b723e4c6031a09036e2dc8a87036625bc4b581fd0b26155c79e91b30eba1f0c3ab8a9d237a1ac436586d5152221c42ac85bb12ae223c08181011b26036c1cc8dc91bc5036e54f896d12d229741098215030a05e43e487e915a2036a79ecf3d0b261d447f583af0a8e1ac453d87c509fa2a743598a90a3672a847018a9ea333131400a4e7388ba1b5473991bc945318cc97745b98b724a0c4ea8a2914d93d9e3ab87be94532a1c4fb8a29040e164c70988911d7a381c54f83c31c223d9c8cc4ea181c2) (ReplayFast.packedGroup 6 0x3d66004833a969b10fc01f8657169a3d6421d4e3f817238fa9c7cb97176213e45dd538d8a5e07d2578cb0d15e22b02079c01919fa03ca648cc5b176a0b6c64b4baf98aa324416d8baea71727045ce5251a4a22d529c4d1e51e1903b6002800f01d9170e16e85c2a30314ec8c042ef81720bbc7b9501f992a407c5d9538785e63dca9c2c41909c91ede0ae8c2e8b87170c41187b6a4a32e740978bc2912b016444a4773807a30da3b2c7650ee6494474a91daa7070b640765381937201d454052d78aea4b5a8efc05323bd40ee01e86eb088a138c051903b1de94dfe5d38bad05162d1a9bec54f0aa63512467c573119d3d5e2b98f56a6f7060c4e54ae18aea2b829bcc24326ef06e411c5375848e08d29b9c24322854dc62718ef509c9355e3018d56a6df2dc45c282df168d2d065a08b1c87ab177c1eb8dcb07a94db60a68039219d4dae6478cb705ba313a9b4c35519ad4ae6810833c997732ec95c8c7099774da41438cbb189d4da65af828516ed4d360a89142a6934d249a68cb5050a316a64dcc5f05ba326a9aed35d19b14d9e0a680a697ef2d7c5c282dd16e10d265fb8c4b06922fba5fbc34706a62fda0d2c16703ae06929a6d34d26914cde99b8cd2a6cb4d9462d8b5f052e313a9b2d36505220a4c5c15365996a0a545bb53639922315416e8cc4a69b0a341448c4e9d674d34759536197b62e441708bcaa6bf315466282e1175d4c5698a8c7ea6bb316c16e8c96a69b4d34144828f16bd4d6e5e582dd179d4d3662d8b83050e31f2762c4ef1d894d2663e8c41052631c299dccd318b20b845d9533998ae0b746495337992a0b7462c531598820b7463541e983d2076429e40a5801e001c052529f8caa138a942cca518b20d345fe52378b664a7a911cf010471215e42b892ca3cf0eac38983429abb11c44e8412b8086012c253405f8256017c6ae51df804a01f28edc0a3014e155c8a3405f80be04aa8cccb39165213e456c40019a8600027a6c6210ee63d32221c05b0072053c221516f8c26186463e43d587aa46628b2c41907f5449601c814d24a107b60f68445210e4594053503b80ae40ea375c4450dd50aa602d82a9210d44860f382469db3055417b80f28dd71bac76c50c9a0523fda373c6e70ddd110e92880a308864412843c039029e421a4acc9591061418636d9060a087182417a8c689a7f00c469f83e0a07705140514ed98c360ad476c500382b613927b7c6071edd3d363b28062984b00e46124effa2de27fa77ec2d906553b7e4f683bd13fd3a0e4cd89cf00ea271a68fcbf3154932b650d867f14492fce77e8a88937b17a4821486f81a203644de48698b9a1764353446988ae1acc23445139d520ef489044698b561f5c43788eb246e12b206bc9a301a6286a050ca5f0b3a028499d84690a26035a354c5c5185d144e0e181a30b4613bc65682d90d821ce43e2854f1c1601247f091df1632144c43487a50c0e1aa2434c2d91a121eac3368ba88a27054459d40d7a67602842ce817f08d2385416c8a9b01ae1e9c2898bef04b20c8c51c45139c1648fc8028ffd17f62ffc5a782ab083e369453e40d7825a05fc06b815117c9035e16c91db0a26488c06b80d91c1648fc80282fd17f62ffc5a78bf3083e4774029828f207511a6050817f038611a499d47f7975a313c16d8c8e8fe330bc98a8c088d5320243544731975a313c1708cb68b3b297c05081c3267605fc3e3832708d30b644da824701a22f942348b9c8a272fbc60082e1172d11a66568f3e81432a9c99d89d7014211a42898a21151207f4801913e8a273b7c52f4469a676028454480d905b203cc2348243173911a699d80a113ae2a9c2348a9b1dfe297c0c48a8901b2347c1078a7d1016204473c87f510d21fdc4da855701b2167493d93070fe203e45498aa30c9e04cc0348d1688d32a9c3fb89d70142144c3c485b3040e479c4b883c3266e4c1c39884690fb5144e99d82d9014203cc54480d9154a1a1c5db87c70df22eca050ce831442297c553851301422a6a289ce8314424d342894e838a26275c553933b14be3a0c52f87c526722a8c3f8c23b136a49ec98380f90fe22a4a77fcdfd0fef4ce452f45138a264d245104513954e2a9452f89d726761fdc54d81891e9a449428988d911c636dc4098eff0772088478189b48fef275c52f8aa70fee3b7e11d8e839d4e37f453747f793ae38042a881b926760b644da80d10fee2e742d99001127e4a123fbc5a113ae154499d8aa70f8e3bb43fb8e7503be43223fbca7d1c020b644408279136a03442a881b9154a297c9ad820f02e63a0c0fa8edf00d2238c3fb8138a6b720443fa8e9d064a28e29accc5d068e32a29abc16b04314d569aa86810d062a329aacaa90d0e2a2a9a9c0d101b226ba9a8cc5f17720b6c64d46a99aa61aa29a7d1f5046d4d2e70a8a5ca6774cec9a78a5f153606249a5534fa6924d3670a817326972a9c0fe8f491d0e202c73b5349954a22ec5534f4987823d22050c1fd01414d1e53188bb14c921ae4358a68a68b18740fb5343a686269403b89aca68701cc0388a309f133fec5354d2b9a563e229a0cdb7103d4cfe0b38fdea67b47b47f0533ba67605045108a5f154e48bc99c533ba266050299ccea714dd44ce19087c6a24b1c8476f51158cfe2742708c1bd04063842399c7330eba169467e8d09222a)))) (q (q (ReplayFast.packedGroup 6 0x6047178e77231229ca172c141065613ac3c4820707860ecc16083b1065a4c0c29d852f035614a482687c101861cec172820707861e4c1c5856b1ce22a721c5ce131122381c447863f111a15242d38939147e28dc3a88f85083a0e341c58a308ad7384c44988bd1122381c44788670a92164c43c92b3072606040e780db13662a8403b868301b211e4857811714f611547928a9087171fa43ba42e593b2271c4ee89d50ea233d4446888f112638f442188bd0ad6274434180d921fa0b941498289071515ae3c485a51a12394c33990af13a513ae1958141042e13ac0a04217939a07fc2c987c10e7627749d2878127561d4447588f118ea364c6ed8ed10a82275470a8217205913ae709888f1b26164c68d93c115f6239a195c32b13b628f40a093b509d6238c53944eb835e07fc6e888791c262a7c0b9888f2522364c3928a8c865705042c9832b11c613ac709888f11be34142b5838d1e9a3bec0b9929126aa3e9c534456b8ad60caa471d3030a761f1c41cd1bd0606225a2b5c14109d6384c808888f1a0a25b2275c5930b4e27644e389cd0d02462c0ff877f09d646ec471850f0a82273c41c856b13aa11543a090b5205a24644e950118a923fa444788df0282164c9d787171e9a153c4408805202209d473d87750e224ae24b6c14126aa4af44b650118a9e22046f488050cae09d473d85d525713d369dd93c0948f33b4808900e8d5f15242c981ff0efe291c86b8e1323ee3c5438b888d111e05cc06880c906e2211c46f832d0f3e1abc1d34ef78f624e8c44b49eb8b3e27aa221c5511ded0a961528442854f0a9c7a6435187ae4cc20c6c3510319170e14385c2a0c317a483051c18aa64702612c2a126d904ee09d8c24a24b0adc892498b8a6a262a7b7c49b1edd14ce2f185328e571e143954da98b1e36a2789c52d1e25176e07f85da8fbb152c3ee4d7b802e35ea79bc3451e6d4cc6700933093cf13d44f34fb9851e3ee276bc58f1dad3ede7db8f1ea28b0bd48a2434b868a0d2a776c54f1dd9213e029884ea7a7167c7e84d518f22190c3ba4a4f825200546a847938f26293a3f4c6410fd147e607c859301a247e288bc15d02a22b8208ac45d0996045472982050406445c01053d19456289a9e7ce2915394f362a093cb8b2636e29e4ceab269f1f044ee4d1b9c26346c94652a1827205cc950528d83fe164c39282131d2e4c727d0c72526393d0e825899a883b139c0c089351c7210740e44afb9c2a470c0b98afb14d114663c085b718ea22443a685191d7a3d0a737c1ff0b2636e49608541151a4b3454f46518ca21c5c3a093b89b7336e4754481383724d3c737447b8b3e03647d0847b11c60f64409928ca78f05d40be8edaa113050406881b90b22422454792cd154233d444788991b262dbc107817324fa01a41e18f5286e70e640dc874103364be493e8373007e3a3a973c4031ae144f684480da9cd34b2c4a8895323b126160c08935041e0f6489e498193fe07fc1cc8557130e260c73489bb25ce2a3c2a084e7130226142c885a70db2362454c8ed1164e223444780c9019e27ac6c98459042605ec2a085911da2224444684e70efe169c86b91930e3a1c6432d8753070939462ba8e50a78b05cc8fbd1f71fd14f0e2c892d8a64b4b2c4dd42c7858e20f444f8753081141ce2a09072a39f1d5c991872f26490ede12a8253076e25426d3c5570eea367638b90d691af13cc6e548c79b4e473a3f5c5911b3917c61ec92d489d7276c4a289d881571f0c4ec406b89ee1dfc2c885490b4e384c78a888d111e22441e88d9311be381c7748dc70f3e05f40ba85f1015616d4066846f147625d446b89eb00d613ac46340ab8a160f4c277854912c228cc4af92b3035e073c035807714ee02a41f7802101561faa9e0ca2f1ce229b2473ca2f11ce299a9ddc5491c26223c6c98e2f27750dce12a824f06e54efe18f93bd848e472a9ddd31d0b6a2a729dcce13079a223c9dbca9f1a0a036a98ece2f01b545a662993229c5f07fc7324d718a9e35c48be44e987b233c453443d187a213a44f54385908e1fec22c8409107a0b1c1d383a5070a45a428f4dd19c5e374473252d1833615449688def07b24a1c534459789ce165c3eb50899a0a422289cc19b227147462cf91d0928b16444a291ce87df15341f74f7d8b363df248cc0d908ae246294ac54d263944e62d09138a3a316e44478d9311be4a526d1d1d11c2528365158a6a93d71dfc0ff87fa938728344e18da313d544361c9910ca76b0e4c51e53b382e638540c1537b89ee06049bd4ef783be3bda100c20113d92e860fe81ad17413bfe77f89faa7633aa454753af9b8e1e6c3408a709fb71b4c7ed4171832205c22adc55b1e914af61c98a329d3715140c081c89743151474d81812579105e20b81e890d7167c435499993322e82422c5ab10894eb675084a2a7573aa44e648ad8c6622b493153a98a8a060495e8ee8a74f07f450b5115a22a276a9d2c3bd13994e8e18a8fc6a3973f048e553a187b234a643388df1a514e7e0d685491e153b6624a8ed881e733ec0794bcf86b60e725e5cbcf05b62f2a9cad395168d2636015898ca73b0d4c659539b99262fd427c8c9ca73333445c0841f19914e5e761871519f54e565b882db16bd4e4e64b82db18b54e4601e827680bb029c406855300ba1122393c1bd0e4d) (ReplayFast.packedGroup 6 0x223c73c8d9311be088c4e89115039e47f470f8ddf1a521e6c3be877b1cee00c406685eb080e101493842238a9e13bc48188ff0b6611ac2d0858b08aa1184258908301f2273c8168cff2446135404787671add060e01687c113b62734036832f025a474c446888f108e364c46f86c482cb01b40168593030627542a087c113b61c84691406d805a00341c3820700da1a9452d406d801a00b41c38ed514c21d5c6fa86b10f82298c4e58e13112622f40b28a591c3e18ac33f83c7111e219c4468e790b263b5c036915d08ae377c07c8a5d14ae11cc2008fc71e62153c1ec8fc502b211220b2c00d005a1d5c1c38df50d621f0453183c7040e08cc2d981650446296a0b2c9cb1c26223473c806d14ba13bc2a785a10b16115484184ad14ae100426a8de907ce23a2036c9cb035e384c4488e07111e18fc4468e79113215244a3894b0b4e4dec1e68f85126a1c7438c887903921c5c1c6802b145a360452b841d210601b43a9837d0ace116422d81651db50e1e00689cb005a085c3e18384842f29540ff8e13111e364c10b438594c22954709888f11be364c5318e671dd23eac9dd871702e6469c52c431f9efa143c2da402d864e00b2172c9cb14ca3abc52a42178b260e14109402d805a15240068e131122381c10b82e50fb2384c44788df001a0c7c531838510f20c8c516438582e606049a5431f8ef2378a172c7d914c1085e3ec8a64805b00344e589dd13b23a9c4e693030a7200b49178141276606744e98d1d195627420cec5930b7622344478db71b2639dc40f402d8b26276c3bc81cf1a3a474c4e9934111190036006802d245e0034016927f22660032016c00d005a1cec172831f12a625443e08a750ea2085c70a86c10a9e05cc0ce8879145e15ac19591971482395a195c39704c21cec57190210e22360218fc73b0f820c7c70a85931c263aec447431f9d5e07fc70988911c0e223c31f8d93111a36dc2a48aaf03024a2c49a81af1df621e40e480c707b20e3451f80690ff236949d88a4b15050b9601685930b7622346db93ab269d01ae5258a68805b0034190802d001a01ac5388a7305ca1d5c36b8a6b063e1d042a7831d1c26223c433859311ce28bc6f4887914d205cc33f84572236142a18fc31d27810b96709888d1b6e164c53a91190ea2207c7a28a6b0d6204a418e88e7145e444436789aa842f06bc70988911c0e223c31f888d0a92169c9e08a6d072e0f3438b838a80d700b4006859300d625f44bf8eaf155a0f2410b8a9f0e820c7c12389b923961b3c135819d147a0e5c1bb4217835e3e1418e93b480d707fc709888f11be22344238549001a0b642c9877f1e2a399c8fb879f018e1c5c9dd81730ce6153c28583d30f8e1d5c0358255065a48cc1d383b905820bec13593be80d74eec2a491f702e64a442a78e13111e237c7338717068a0dc4777838d072e01aa016c9cd005a1f0c75889dc805b276c4e6877f03fe240447e800d05b2164c2d389d92786073c4ee87570dae274c8e9888d111e22444238d9311be08541098e670f3e00b40b9867b0cea4a444ea84e70a82165c0bd871908b60e143a9889f107a41f41d28387074d073e4ed9115032b3a443cf400d832a1f0c0064195832a00340a0853307864c0c7088529035614ec0df87c5042e15247098651111e2244703832b0e820b941eb88b5039e05cc6f585731e760fbc193934285cb4c0c29483c322aa14cc172432b9c26223c19583d71f0a4eda1ebd3b51a0a4af2195d3b90e2e384c4488e07111e18fc6c9854908d6036c0c08f8503920e343ba8cf30de626149a14217801a06543e289dd13b61d4498181ab0a520f0c8aa800d0a6605043bc821713aa1d0423d89d105cb201419393bc842f1de40a0890111fa003436c85930b4e139c2a08cf50fd6223444787190e3a36dc71c88df1a0a1ebc8da89d10c2e19e46c4888313a6229c2018635139e193c107c4d319a1065610b800d0282065453a87c51c26223c46f863f1b2622342a4800d0282164c5398d05236a363c53486730e2e3624535820f14da4a446f4817314ce084c2b181af0ea238ea107c181130a083c06889aa842f00344ee8217058b1f144ed4217858a085c4ea42c5828227343c081ff0e82452c4e8902d2522151c9e24217a79a27320cace13111e364c4468db70b2607fc3928fa104264a4c9d8400d85ca06541e1930322aa14a429d800d13220cdc8b4400d832a0b940a093030a7614e429483c322aa38441038793042e0f5c00680151206261c4bd8a4f250213143a88e1311e6132c358888d111e25946db88670589085e1cb8d510e761f1a0cac2e5028206543e083970eae1b5c10b832b155229c43578323136d0cae70988911d7a223c6c985490eae0e5c1958741251213ac5398a6b14ce34142018d7114d113ae2a48da30e4a2a5c54092e71519085e4e683231e85065617287c70282085c70985490e760e5c0a085b30b4e223444788911b26219c31f8ebd1c0e4a344a9895114ea06bc3a8838b14da13bc2d18e150a9e06740ca8a4f0ad6395c06084ea8ad71cec1cb87850f0e40843218269261513ae36083d90ce613ac53480d908ed13ae2a785a3229a1b04277895112a6470c242868f0936299c6908e051ae2100491b438b830224d420e81c907b246b4533432b86562a7c6d18a6c8657384c44788df1b26)) (q (ReplayFast.packedGroup 6 0x32410b83d68193007c3e2801f0f8604dc00680c91cde2ab2064c00d0732007c08e864f00da1b640ff85930b4e1dfc96081a9265205cc0bd818709ce150467a90d71b4e223444788910e2e1c7438c874d108e0f446c988df06e225a47c3879f0a120cb40648689074e22bc1268408826f01b400f800d026e26cc1c387c3233a0e643a0819b13760dc41968512826f01b400f85930a8236e418f411d801a007c036813706220e1c2a887c30b2604742a38f95111a223c6db8d931baa05cc70a8593071607fc96093b11bde1c5c86b8ea71559047608e8a56870f26a4753831f8f8626ea188c13700da007c3e183a4826f04dc00682c583360e643a092f9259a351c1bb4137803e1f0c09b907300da07fc2c98ed1111a36dc9d892c1058904de09b82178f86007a09bd0730b263b444478d9300da22346db82c512d211ac06d801f001a1f1409b8981155904de83993ca823b3a9c541406d864e007e10b81ff0b26007c3e0806d02e6269c109406d826e04743ab81ff073e00340dc859306224b0403693291cea436c7eb8a59151a1dfc197904b0b720504446888f194a211c6c9833d23da0e9c10a85cd21ce48b41f782c1018e4caa036c1ff023a1d5c09b8311258208cc00681b90a8201b45318a5920961dfc86b814123222c9c38b8673018e48b41e492030f7d0c460ff800d037226a44db89b900da4ca498d90db135e0c7c4d84137823a1d5c0ff85930b76223c6c987c11c8e164c2dd888f11be364c4468847001a155c0ff8213026e4b04188839b070e2984554806d1b8e0e8c994438783fe4b042c985bb111e364c10988911d7a237c1c383a31cce2a045468a3d0a8e2c4431993811fc50e8e38b91a70a1629642728d4706b231621c3c5930b76223c6c981ff0426224475e88df20e64ca40c48a6314ae28b46e3863300ea0e8a188c5930b76224475e888f11be00342ab81b90b6607d403483111d8a10041c387171cce2a04546854708460f645884387a34e3cdc52c43118b2616ec4478d9303fe084c4488ebd001a41cc994818914c6295c86b8da709f20c4209bc9a9136e26e419786c4823b00340dc875703fe31141c383cd001a06e493e809300d20e648ca90cd20461f043ab8c450aae07fc994854119ea22645b783c91162033407c811d09ea48dc2198da7026e26e21e6c00d03721d5c62281ff070e00340dc8757188a1f041cc8557073e16cc93e90cd238a0b9438b873f0e5e164c8398ed1111e237c733863f1b2607fc9948215018e463c5728a8d07921b5c6e587bf09c63cf2172d27d0732155c1bb8775056a08fa00fc21703fe164c00f87c7079a0f5c70a91c302e60b9410943d783fe164c0d493290a8206241c543cd8b2616ec4478d93074a457c70a43a583fe164c839838b00da4ca21c5cdb914c9007e006821703fe1f1c714801f070f05cc0d442e59016364c6db888f23c24ec2066c5b3218a293c95282390b0602a200fc00d07321cec71482e50aae0e7c0dc85b324fa0ddc1b8918d005a0df439d8385073e1dd43aa8343003e07fc2c9932919ea22344478db71b260b144b492c102824ec413680cc870b0954742437d8ec23a520d4c593042606a499442e5801a0e641cf81b90b66164c2dd888d111e36dc6c987c70e760b1494c904b02e605041bb8261047d0b1675489ba847f0e642ab927d06ee0dc401e80a300220d0c2798755228d085e0068e45047e0e7c0068217049e17844c18ea712920e6439d9020842f08fc00681b9047636fc2d985930aae4a6c16282e5260a0df496385750b06161c101925f1c863d4410b8ea7065e28fc3b1876f0a7a01945b38c4d187e0a3c5ae437d94c229947548751077a1e044788c751bb6295c1be8a5b023304646f9437d9f1a115c67a8a5923862972172c557047606e473f81f301160b948158203258d0b9600f83d30d82069a162c5570476455c1cc873b23b225bc4728e7f130e25742a08069077a146211fd3190019073e0dc81ce842f440441980471ffd073e11890bd08a500b63ac8b1a801b00342a4925b039d0036016899b001a085c11981cf048e16cc11f82070f6233e49418ed50f821ac429780f913b2276c2dc8fbf11c222344ea89d11cf216840c1858b13a61154258423f939a07fc036832f258227544e8854f0b424cf460e42239e06050210bc1cf24ba085c4ee82c5039e00b44cd8247001a3efc4ea854f04464b4c4e885a123a622344478db708ce3dec38b83b91f823f7a111c1cf005a3efc4ea854f1d4e27344cd88ff048e164c0b991d3111a223c6db88df1ef6363c1dc871706b223cc7e091a70a16293c7f989d10096034c5cd4217839e4974016824713ba27642dc888d1b6e4eac85b80f9025248044e941cf842e1f0c0e74217801a00b412381cf042e0f1c94187b10632088c07c8cf90a721ac44d489cb1c26224470392b3145a223473c8949129a4b7c9708dcd14b6495c94e84ed14ad088e4e581af034629749bd8f85047e2f9a10bc00d1396085c1c241cf801a00b412389a91396384c4468a6505ca073c53088911c0e4acc1928a2c839f42dc07c81292402296a0c1c4ef1e41059635a8edb036a101c28f40cd9d86465a036c1891d7100b6036925d005a1d5c36b890111fa00b43ab806d001a08cc2c989d302ca1f044ed87c313b2060c10383c71bea1ac42ac91d3111a) (q (ReplayFast.packedGroup 6 0xb3410280e3018904ce209827c826301d497e4119822202a400681b9003e33d4446888f1b6e364c08c813314aa06240948f8114d204c472a4133823202a467a889916de223c6c9888d1b6e04440068557003e06e41cc81291f0229a43a8813302e639540fd85691eca08e2099c00d037207d4034900e823302a467a888f1b2622346db8111025a007c4a887ad00da00340dc859314ce04a408c8a5503123c0c7828a4b02820f6453486a30b4a1a648d080c7042204c60fd8569047204761dc90508233007c5338cf5111e219c00687c50e760e64538811914d21fcc0698a4b07b628bc23b817321f219ba08cc01f12a600344a887c514e21cec5338cf5112622f444c8b6f025a155c0dc85b30b4a04640b98f0507b20474517856b232e1eac0a0867301a2432c371411d825a3a7403a81410272031c89641198b4a1cec2ab823f20f20b942b587110eb24562088c0a9003e25443d6806d0b2629ac2dd888d111e39e46db8867022229b436083d9250e29a48e181188223007c53589510f5a01b40888a550312067408a411994ce0f7c08ac7c514e104462c985bb112622f4446801f12a21eb4036800d03721f1439d8a711ff648043d980f9077208e47938ebe8153007c4a887ad00da254c00681b90b2626ac035823b1b7e38540c9819902224b1c7d880211c86161c0548a6b08260c5c0e740a9847606e46df875112a2254c08883b91c2a064c0cc8021117e13bc2ab81150ec602a208ac7ad14ce1f142a38ffb1f3101ae006806b260e01b4035800d022a26cc4d8927b01f248a43e289b6822b01ac965800c80d700342ab811d00da007c0dc859312a626ac5368a550476062496385750b0616241018f51034e08640988119022a01ac53341318ea2161c2a08a6b0262299c9358a691fee223411083271b6e0ee47c487b48263292c2db8a69111a38c473c8db707be29c208ec06d0f2a007c00685931cd226ac8ce87c5136e1d440b2854124521acc07c8f99077223ca064c3b91ef501b603687c7001a155c00f81b90b66164c09880c914ea261c5568a65040e3efc55080f1151e12f42d0888115323c4c76285bb08022234447927b1cf2237c07c8fb1095e37bc2b28d9a81e3164c3ce40c9826201b43e3800d0aae164c29980c924f64c1c07c81b11f6203c454b85bb111a223c44c8e791b262dbc08e864f1cea04cc546411d801a4c1c54b927b01f2164c5408f1b0ace3f4438540f1801a14cc064927b03623ec407c93070db2155c2c9811d026e10643278e7503522a144af896301e216ec35b86b5111e237c8da919f0e2e1c7c38d83ef252a171c32d88a505b218d413c8d2e835347840d48cf0826f164c2dd888d111e39e46c988df236a467c38b871b0a1637bc1ec8cf1150a257c4b1813714ed0476006853324f63ec407c93070aae164c52d85bb111a223c44c8e791b262dbc08e864f1cea2964099c0d3026601a46d4411d801a4c1c52d927b01f2295c08e8f1a836306c45318a9f031233d44478d931e061c2a0d8c00d24f603e498383c30aae06e42c981b11522036c8f080d3111a223c44c8e791b26219c5b7932f1ea629ec034864f1a2d06c63bc800d24f603e498386d919ea3efc446894b128e296c5f886b70d6a1d440d88a570c9e3efc52b8947129615043bc86d90fd61c7438c85c7114a18d40da92d30fa233c20dac20f14b106c667a888f11be18fc6c9888d1cf2150427385931e364cbc71d856708b606d40d8850d27a61f343e988af110a1e64711918e819314cc0068557003e06e42d98a7314aa3efc53684ef041647847ca8a690192299a105c01f1f7e29b400685570372164c446888f1b6e364c46f919f0e2e03bc7bd83b904723ec46f784e90a1506a61ec888f0a16237c93641379e36082c2b393d2826301b43e3801f001a04c49928a74826314cc006813124f64b2c4d489b91f7e26cc7d8813702cb4c1c4d84137801a1de493d80f92596155c2c98137135a39d44d785bb111e341438541378a8e16dc3f5888d0e2e39e46f7932f135d04c600f832713550326016821680db01b43e380c9155a0c8400f8a7521120032064c00d0732155c0dc85b30b260324277819b188a1d0497c8e63259a0b14016927d252a461c3a6875506ee0f4c69d85710ae615d434684391c0a1af40988d2b05a20ee433886b11e461ed2098c01f001a29a453591e11cfa4b42064c00d0372164c06490c124f614cc5a180f9032e49f4034809320e6367c76840c9803e29b467a801f14e6150471583b9111e364c00681b9026208e40fd80c8826303e467a889916de223c6c9800d0732155c0dc83210262050208ec56701934f4c385406d801a007c73483990372164c2d388fb137226ec47c88f513561de486082070ea23c8c7bd87af077223cc07c8129149e0dcc4d88023032e26cc35b927d09ce150467a8069012600f44468891135a0db41bb8e791e363d8c71d832d0e2e116c1ee81b1110e059200fc11d03fe003409b806d003e03244a48ea72582260c4b087c1263625f2064c19b0732433200fc01f0f8a03240368137023a007c0ff800d037216cc96081a909de155401687c3260a085c7538a8e842f134c2d083e71bd20d44396868a8353298c98d8a58819301b409b811d003e07fc0068e29033639d43a083990f860dc419692c1151e144c546406d80da) (ReplayFast.packedGroup 6 0x546c346bd802a3c0230ec0150c391ade00a8f3a8d6b005476e46af802a47d2352c0150fa9039600a80e48c8700543214699802a3d1a34ac01520651a3600a8d648d1700547e74645802a1912344c0150d9119e600a8ec28ce300546e4466f802a390a334c0151b31196e00a8e5a8ca7005471b4651802a37ea31ac0151161188e00a8cfc8c2f005467d45e5802a1792010c015004117762e885dc8bc71f2497245e18a4214bc0fb45df8bbe0a4c77545df98820a3462740e7802a053407393448b9f129c0aa849e8b8f00549d642cb859605022cbc30305f5159e9b48c588a670e3c91045278832195a28cc7571275143e302874a8a1b4c8c3e34509871e278a283c5570ee91406179829920dd13fe2938537089e123422844ed802a00b46cc44eb8b8a30e222dc97109d625f44a4825304aa116c49184ed1b5e25441e283ac89db25c4275897d08b6248c4c188bb121513ae4b884eb12d613b43e0898289db242c2a0800d2126248a275c4eb121625c400689230e721f042768f83130513ae4858971001a248c4a4801d0016094412a819f276609042758be307062f82276c8071c6513ae4858949003a002c0cf88ff246a1ff44be8e1512d50c7618e814089bb48f40a044d18ae63f2205fc01504a602fa1e9c83b21ee1c4c3d543bfa04239ec92282748153432477c4015802a25cc48a890d001a249c3e09176802b0efc3e380a900290efe2688015802a240c47d83bf121a05cc1e9818102fe25bc96a894c877f243426e893900e20efa26ec90d1dc20efe4b98915001a082c4934015877e00544bf890d0bbe178c2e78973001a249c6d781fd12a6380c26e8986877f00541e985e30b9e24344a6897f25f225bc4b98541001a249c6da8987077e13aa00ac3d30d8225cc00a892712de1f04276401592e624543ca801525f6003448d93010a8236e4983890889db3b944c344eba39e254a274c34306e10bee17d8ba9028113763ab9322897b473c134c73f0f920dda098c269026112ee1c88fba8967091c11b44b1878e3bda256c42d087a14f223dcaa30d062a2223bc5a30e86404c1f9861088cf168c889445b801a242a229c0e108c23d2a211c15d1641073e1b181ce883b34ec27f44099c16362a203c5a122990fbe181938a87bb1a048dd43d791024c5a1eac54b22190f462d09044879b15247f443b783fa137476343a587ce47021d1c11b1ec10e2e3b692728153178c05443878b0215ec7cb8ec286fb15444198fed186e41121b9c545047d0d466398cbd051e2de2190cd831bb22c0a044c08921c9021604291fa863f0ddc0b5836e862f0c5c29c841311610c5e68a84c50b0e488a090c121024e396a016c55300590c461be927285cb149429c81f685a33d647e5427d801a028211fcea91a0223b2111c36722d5088638890f28037006c0078007002e083a10bcfe11ac63f7a108c33f1b0506c61bb81b106e1083e8aa90de841715240d68e0919d5073e1b0932d0a1506d639a8fe48153005408d80a883630d8495141a98e2e3cd20cece1f2052474a0c1c67f23a6223c6c988df1dc605963cd8717026f05cc9d0850a826b06b43294133a1ae23748fb41199bae384a078c0111fa5033697887be81932244703888f1b26223469881fd030206b47879259251502a62e783d480db065c0f7806b807a00ec1bb401f84aa093c740400d80d603340068ed513061f14036400d819a081c064812d001a155c0dc801f0b66046405490230f821d5c94183b71bea3b1407c86b10802355425d86230cd204cc55480f1151504ce2dc888d1cf212cc54b88e1150902a608c84ef019a081c064800d0aae01ac2d987c70b461ce470a87890b1605cc22a85b90152223c5478d93247a088a08cc119019a0324096929682631cfc1bb411980d62a842a087c7019a0324006922f24f647e40a040cd80d6007c53a87c10f86007c538806b14ea00340dc8757019a29b46228233019229cc2dc886b111e224475e90ad12a2254c2d9875703723b14700813114ce151c08c41318306104c752411994ce16842d9875703723b14200895312a204b42718c2b1dda0f246b88dcd0f7d033600f806b14ea1f0400f806b14ea1f0c00f8a7300d629d4064800d0b723efc44c8a5516de04641cc875712a625442ab81b90792033493e91950d2903360dc81970322033208cc0c9003e29c42dc88911d7a29cc8e881410a8201ac53a87570dae299c5388a6b02220c74517411180ea37c2064c00d00d6032408887c126490446064806b003e1f0453a40c9801a01ac00f80c9022204563ab8ed313124a0a088c06b130601b2064c9ab1c8a29d2054c5a30b264784069888f10ce11d41ec8fad0a0d01ae006806b023202a43c4820707864c1c92a811080d701ac00680a90192036c93d80f9223903260358cf5111a36dc09880a90f5a01b44be80c922a901ae05487ad001a04540354111801a02a40888118826322645b780a9001a48bc93d814101f204d208cc0a90f5a01b41e19154822b4b2c47b4111802a06e43608e150092064c5a140a9803e25443d6806d0152046453686c10e7238541ec81730222299c6f4850114d1044600f89510f5a01b408c8a6d1c2a05cc36083d9001a06640c981110152164c2db888f1122364c70e8ebd1e0629a40a0811508ba151c4a889531fea04c451781330042)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x247c76040c3849e030c0048047064e054c08587c70096010c6f3821f07be00344eb8aa714fa2a4c3598267115a28e2133c26701410f7e19387c70186087c085804b0d82010c6f3856b13f227fc4fa89f119ea223473c8db707bd054e2ab874c827f1b8c81485bc82170c9c3e380c300961b040218de7007a011c0048007000a169412784d51cda246c55585c70e36113430484550c82195468c862304e61004987813f001a15ac53789d7154e139c2a2884481870c9c3e380c309aa154c08584530e76054c3fe809b072e36f20a9c4d508a61cec127815321a613b6304827488a723d446d8270821713542d2824f0b66144407487b908a6233c2bf845f0d7a13b428b40c38186093c2d2810b0a2203a40a98f570f560ca461b413f843e15ac4f689f913fe27d42c68f8c8217030c127810b02a6238c2d2813e82a7169439d813f8f563afc2688f57027e054c07082318d7a08c22b5c9f7001a2a6a0e7c52109e61f4a085c609064609d2061c3270b66351427785a10f8e030c23080e1021608148d1858b0f4a114c59382cc81870c9c6a2937d0f8e183c12785b30d7a1c945a188cb11ea1ff406181cf0ad61cac72b86230d1e105620a8b1a91974df439c85a10a2203a446588cf1cae20ca5a1c739234e4df42d0860f049e123459388cb1066440c72b8755002a1dd2465c01104c2232c7ef4b2789de11fc83d848d26fa093c47a87fd0ad6395a392c24f1a8a1684307872511ea0ca413b4b238ba6117c34c4b1b8e263b1257dc0e1040a468a572c6290bc92b8e0068aa4955f23d424f4a4b86d643b4777471b8b663ed412780210e36292a555c5850ae6010c525c04b094129062f6841f1f71283e16680c493931f2439f836e93631eb410f47558eaa1d644d3c6790c2e1eaa3f4c9c90a0d06c62a7874103620dc41bb8655039d087e3f4821e933b0c6c06082ec8fd327ec555872314461fa455181fd0d7e0f046e293cf13b11fa64fd872314462aac3f48fd911e11fa65558aa90ef21c8c6d88a228e471fa44fd42d985b21c8a1a8c2d906a1261e16c91e8877f0b641df498585b2359a2eec2d90bb9260e16c90088bc70b642f14141a4f20502233c46702811ee63dc8140883b0b6420e440985b210223cfc79f028106c616c81b08037006c0a0420f841e05024c0c2d91ed10cae195814092ff0b648a041d185b207423ccc7990281006616c801881db0b64076497b85b238fa4b9c2d9214125be16c906e92db0b64989486985b221a24b5c2d922b5259616c8f3e8dcf0b64373496185b240023bdc77b02811d0e3a181408e6b1cd40a0495d85b23f324a9d30d02812536686814092970b648b6494985b230324a3c2d91f2524fe16c924692770b64803464d85b2193249cc2d91ee5249e8a28140923744bc0a0491985b2308a48ac2d91af5030616c80c0921b0b646f2490785b2241a484c2d91c4911f616c847c91870b64461490585b22412481c2d925d5240616c8e168d2f0b6434b413d85b204f2377c2d90ddd1b9616c86e481ef0b6407b46e985b21ba247fc2d918d1232616c88c891fb0b6495548fb85b2267247ac2d91c1523b616c8b2291d30b6485947f98ff20502473c2d9247d239616c900c8cdb0b6433648e385b23e72282c2d90a09238689d814091bb0b6487148bf85b243ea45ac2d91f4922c616c90f4915f0b6487040e581ca0502451c2d92119227e16c90a2910f0b64820488585b2429a435cf8b0281218e16c893e90270b64802480785b23ff2402c2d91f3d1ff616c8d3a8d5b0b6469c46ab85b2228a353cd0f0281185e30b81408d271a4c0a046918d22050217cc2f902810bd617a814084c7098c0a0426b84d6050213cc2d904f10bce179814085ef0bdc0a040eb81d60502178c2f102810ba6174814085db0bb40a042eb85d60502166c2cd0281038e071814084c309840a0427385b209ca13ac2d904e909c616c82708d371a6c0a046a385b21aaa350c2d90d5903d616c80f485af0b6416b469f8d420502342c69f02810996132814084db09b40a0467785b21a9a194c3290281037e06f8140859f0b3c0a04517a32e0502288c6a3028103a60748140880b48bc0a0413794c2116c2ab87eb1546087c3e08757155216444fd81fd12ea25e47848a9d036636bc538851123ae3c2c446888f1cf2364c771821502e606140bc80ad238e46f43648a950d6237bc0818a8b1bbe04dc28b84050cee1a1498f451193f62a8c55481fd0b221d5c119854714fe14444db88d525822a548bd8a8a8a23151c53f851114c236bc53881fd1e122a743ab845b009a2a2c8588a9523a6223473c91bf1bbd087e3f587c71546298410f8e1522e2283c7728a08843f2a8c0b989fb043e0f0455547eb93f6288c3f4c00d15451f6692480208fab1e1c3c287d38c861f36389877486a305340e8429786a20a2c14b8c848003210400047b382de0ea485d833a8f630a2c8354387a132097a00ac015070d1ebe00a90d8824300540904317802a0c5a3cfc0152449083e00a820e8ad700542b5479d802a204a3cdc01523951e6600a939681e70054079477d802a488a399c0150e651dee00a92648e9b00547a8474b802a4a923a1c01520ad1cd600a93088e4b00548a4471f802a44d238ec01510c51c6e00a8ea08e2700547024711802a3a3a367c01516851b2600a8dcc8d8b) (ReplayFast.packedGroup 6 0x63214ec0c516c5063606c84ef041e35140c683632331063627a84f3067e03620c5c64d05e5058e0238361034d036659980d902c6062c14c9101006a083c5c986210e0239020c5c57f0ade13bc1078d45094e00d40c6818b1581063617e8299006a083c5f8829d02ae42fa0c5c4ef041e35143628b29168235720b1c035141503661798929006a14b4290806f100a1dd2037c03509de083c6a28b1d23322c5c30685011b4100d603782ab05e6010c48f80f7166601bc17982ab008609d42e5898306b603644c38b0d118643ac49484ef041e35148cc8b39162e2b645978ad302c62ca40c6803503864d9c55a4035879e00d44c692a910a503662c18581156501be03784ef09ea1da48b082ab00de0dac40382f480df0aac277820f1a8a0d141b3835b06d20dac17a818b161a01bc59c8b2923322b0458b8ad9121217dc51b80d902c629ec03b920e8317182417a8275000e160c2c0847d05fe0ec2037c60904ea008c277820f1a8a0934594919915822c5c56c8909079e28044f280af02c601bc03b818a86d715bc277820f1a8a15fc2538cfa841f158c3b3852b0a420dac228820f0c1e23fc1078ac906d7158c10784390ed214bc503836b1a4e083c2778f1f09aa33e2503c20f11ea1ca22b1c5630ede083c2b184ef1e3e2af447a87fd072a281c67c4abd841e158c55e8439159313bc78f857f0a5615bc2908fb705e6129255ec20f0c1e13bc78f852b0a5e148422884d5055620cc881927d19f1281e295852109aa443a2b1c20f0ac613bc29585211f6e2cca2b1c20f0a5a158c6c087fc8ac719cc2b14729863a20ca2b1c20f0a5a14841798de10ee9083e107856304da1ca41b08367049e0ba417a8a071616282e58e8da1162d281e107872906d60d9c5c945638a42083c394836706d60d846a786030ac51ca6107872906d214bc5038d270a4214ac2258ce715d5281e82187290c1a23fc394860d08322ca459982f325d22b045869017015e35b2394c729140e14ac290892905e6113c0a687fe93df14b42908e8a8e532ce48cc84ef0ade083c290852b19fa112c2278703153a281c54386030c560d1420c824f0b0213cc2968abd0e521eac575815d1366034c5058e9f0a1a27ba394d0e90f2a2b643948b28957b2af45648acd21d21e543944acd97922b3267ed04319f92f262778bc923322a1a67eca0719f713bc8cc8a8716662f2672c8ac0841f281c2958521041e113c225870315d6057412185830afe14bc27081291792409a673c15d048d083e295852123e611240ad8cf9007a160c40982e90afe339c12784f5010e0084062830f0b0214b41858a4f041e1efc8348b2499cf14ac290892905e6204c2274a0799f6281c26984d50afe14ac2b7852119ce129c67e9043089d33f61578efc99cf33ec6738a0719f6134c26a852b0a42113c1568efc99f715fc2b782f305ea129a67cc24715d5281e2bf852b0ade148424f84a10896112444f82f893432fd416d8bee90df26844378a0699e333c418f816b1b062c8a57dc16f02d20dc234ac68d017a1a5457d820c99e749045914aaf86ea484c59148dd91ba2aba634c5d30b9231a2244ccab1aa6257469b87a5091133c61bb8b03164532ae3d4849d0d4531d665b82df17591f9e20f91dd00561f9a634c54f0f9931362098127097d0a365c18b77051a2da261fc895013d30e665b828d18fd309616b85cb0bb20efa611d2431841307e2fa8c1318622d145e14b638a5e14ac27a8b628a4b14942948066983b4d6c5ed4c0d8b8a30f25f8cc25219e00f417d4bcb97962e425f4c7a512b92f9e304804704e9268643780d513412f8e9c782df27352f869c580c10fe12ea624a87fe973700e402081ee96471f143e189e914be00349a38a149483199c69b4915878e3f1a190c31f06410a5e034829691db172c59141cf870a073a3e6c3850f99178e46185e290fb0d1443e4799868a0c8220ec02b1481102620e840887ab06bc1ea44778d3a11da00fc01f08b504c61cb8130870b0e1422d41eda19a116a0a7c14f03d91d963428798857b0af43b242b5856a40ea40dc4f51229158e1c288ec8ac306cc2a1881b0ac615847a4481b8b561d4428f881a96f306841ba4b678df60bea2cec3450b392d8e033802096bb0d8445f4b5799d224e22efcc4f0e021bec9b28cb5196e177c1708e1b17592d369a18e8296872c3459982dd15f92cfe5698b05208e2cba59ec9f1133e478c4f14b278bbe2d8a57dc16f06e12aae28884a28e5b00344f1471f8cbe02cc16446c58a424e321d2c3a50e5a1b1438f4a09936a00344cf49c38c022d3248dc6d50a31239659e8b3f0a791dce880877303e91cf63ab873c8fd30e6c3f448db8736141a465c1df048d22b632887be908b036c54d44b78b5e12da248c49116ad1f4e1ac8be88f7b302c60f834f18751ee632991bc8e5b1cb46f446a19aa6181c350474d83260082392c6330dc51c6e6c98e928d173a4c0b2c8df0cfe05922e7c6090ced16f64e18a0889530b5c103877c88a733141bf8c7e87bf030c1e48117064e093c6c8830306462bec3fe83df08a6372c4b784a90f8221a2254c4a302ba08d42ba85870b9d114e06183c9022e093c13786090d16445c3be43df81860f2408b8d9106461ff472288e711ca201c4c184a30f7a057411b839d0951099e304898482a740e4903410b9bce)) (q (ReplayFast.packedGroup 6 0x14cc3828cb2842303dc31085b300ba17342e483270e160c940dc852d04de2c8c13e850904b22bf462786fb0e021d8c3b4877118b6018c30884e9095a0842137c325064e1884296870b037203dc02e85c904de03b4140870101da3acc9a48907007224ca137c05d01ee188437d83250a5a0bec17e864707324d2207bc3250e1601743048603064e188431b87050aae03dc2e885c904de230c023896b119606442f18a4f0a6e14b4146830505024ddc0768ae1117d0a3614b828c84df0c94385805d0c1a180c19386210c6e1c140dc85570ffa17442e6868704de0e6448f83710a0e14dc22480f10d9e0d0a343c3250e16017430183270c421c143fe894904fa113459e46379d9603de192870b00ba1884301860d0c1217442e580f70a0214a429d8775073a09bc3cd82ff0d5114066ff884d05ae1aa207bc3250e160c9c02e87c50c42180c30686090ffa179c2e885cb0db2155c0dc8dfd01ee213416b870509464b242ba8203208a18dc11b83050d1239fc139803d0a021a9445389f30d0e21bc5018bb08d13155c1cc88c3129207c231bd2c91bfa06e42ab830b0d5e40741cc827d1dbd03de021893901ee485a310c3270e0a17ae1218c2a842308440f280f119e5084667882111645140663f8bdb0c6e3362139cc75191d017602e8327064a1c142b18c2a80bb1c14344870b04ae09cc280832700ba0e6437d87010e624dac17e85eb12f62c9a2efc29505122db202ec68904ae140438585df0df61c0439687630e021bec344827306be0c9c38583250db2029c4b78621083201744649125167e12b2310c3270df61a2412b862092df0bf470d8f6a8e5b3acc17e8bf7052a4d72344c273064e1c2c192872d12e609d40238689123f0e6484d927c92270a3c60242738e160c9459182730f86244c12c872c92270c9440348ff86020bea403ca3f1472278c29685930d862842396c70518b1178664d8cde8a030c94385850116461f0c13986fb064e17844898533071a2b1c2848b9b04fa090a2f0c3250e16140459187c304e61bec193850904fa4dca280c38d0a020c9c123838d0df61cb417f88070bc20bea396c38d0a021bec385891f11fe077c2f0836d05f64d7c3e187b306024ddc3969068923f1c2c1c68501064e0c9448f8275008e425c93e491f8e161bec2f089138e0a4cea2f0c38d0bc11cb61c681ed0aae1404396835f0df60c9c38583250f261c4c37887050e021dd4338891f11fe0764489897b2675244e5a18b67112a00b4489491f871a1bec3858f790c520bf44039336921349f429d8506917f1ff42258b3d114f4d4c5d948078e160c9413a804712e6140419388070aae425c0fa48079d9614023f3c571257d140639686fb064e1c2c19287e712de1404192870b12e625bc17f830105fa1f0c6138325100e308c2b64807864e42dc76f9251001a26d23f3c6fb0e161fc42f0c5e10e5b1bec19385eb0d13091c3828c2a8bd717ac385832512de1c2c19386890e0a4cda344c2ff060202e4563896517360db43d993788bd70c9c38585eb05f60bfc18086890d8a4ddc3828ae08d8b090c3f84689864e188638585f7848e1fc22f5c70b064a1ff438284a28bd341a461345e1864e1ffc385457787863f722b1c2430a5b1cb451c4521814e2d345c045018b8a2662278c2431d9113a6778829505122da2238c6150c76107c45388a910aa1f948ee80d523bd0ed62f685eb0bd2338a1d8c23d0d510dae66c8bbf19990d265fe8c7b17ae335c62c8bdf19a90a7662d8ccb19ba2ffc5fc920a831b05543ff4163869244220a3cb1715fa0d3456c40d980ae0082037d157136500d610780d9006a0ab40a69215270d00d606c82f31252010c01a806f0d8a34b440289ee80df03644948b4900de00d4277820f1a8a2ca455a8b41165e107c4ef40d989de083c6a2806f01b206342bf856f094e2a1c0b185770a5614b4297852109ca136c0a384c5053a186c720429d8a5e1484295852d0aee083c2778d4501b201bc2bf856f094e2a1c0b18035031a13940a3815d2006178426d84c5049e13cc3e487750d121f1c39d89d503462fac5778471157d0636277857f0ade129c543870502c72c4c56540d98df6036401a8b1c81b3036403784ef041e35140b1818d053a071456e841f14f50a7601a90430d8a01bc27789d4831b410c55a4163a0862ad406c8b2f006a410c36282f500de13bc1078d450afe15bc15789291c823bf44a389d5094207140ae8ad481b30bd401a852d0a422f9c4028d2480df063414e80d902c60bd41b586ab00dd0dae06c829d1f22063401a816309e613d4274429d81b2058c17a84ef041e35142bf856f053a12848cc86fb0f4e1a8a14ecaeb02c600d406c90430d8a339a0c6caeb006a036482181630d8a160c297818d06020bfc11c8240831b058c06c84ef041e35142c18581076a46643d390ec82c70364821803509de13d4023816306d60bd45f38299055e0a0c82184ef041e35145a481510ffe070c2358b29156a2cbc58280530fcd058e06c82f517ce0a640239043049e063414e830f02c50dae2f081a082c7093c06c9043008e0bd45f38299031a0a74185852d01b2093c02381630b021efc592858309ea14bc3889068853b160c2bf829c831b0a64157852b0a5a13c4181862882c70bd445f83610b06160484f909c81b313bc27a80d902c6) (q (ReplayFast.packedGroup 6 0x4e2c13391c889631e3c25844f18f1e20a4258c3c50c6d108608a80aa876f02ac3c785b1076e1ffc2d2842104862bac49f893b1272074476491bd0606450c5d48c2a88431ffc00c8919250626444c487330eb50ede94b824325ea13c21abc24f04a64e2a055c7c100de091c25880ab144228948e887c3144502ae037835713b6275c8e880aa86af01bc12381fd01a21e3c1ab84210b3215140c0928b01920edc40883b9117a3d9c3e186b11c262a8c5688aa488432a6c89e8a9e86af03443c785b10a9e25845ce406f8f8201bc4dc427190760ea41d5849084972bf45948ad3166e1b1c58241c582a2071414c85e2838b092c63e8357038a09c45ff4357849631f41ab827186c209c21abc24b18fa0d5c66e8151071a01a41ec8bff09f2092c1b887ff084224244ea435786c609c61bd8ca68497010c7c8864d04e21c2c13c88f5050633742e685e70556204c14c8cb517061a0c125886317b1063e1ab818e8497332c3418c7d00a600ac1e78ac718fa092c66c8c970cba02cc3dc830d19b645bc82e88311a9a1f2c441871f02c21c241cf8341194d1ee61bf8cc28d07054461645d9837622540fa45c78732141a2bbc39b0bc515ae1cb85e285af0d0c2ec82d6877f03dc17d82af0bc6227c473856b0f821dbc1df81b08ad70bec30188e70ad61dbc0d8456b85f6093c8e787c6877f1f1c68485771052090409f927c836303dc157890106e2180c0d8898711d106c615789010362180c13a87fd113e093c2b58419068a001c61283bf0e0e2f8c3dc456b801200142f185c7150e2a7434187c902ba34647bc856b04811f260368beb13a9171e26a85c68f73300467087d11999192e0f08246862b067c1e881a681b300e405a80d8862705342f142b185624e4211bc315062608da2eac5d50b9a19e428b45d3891e0114457447b8c961842225d07b047909be30281db8cce19da09fc0f704de05740e981d903b614ec29c85350a5e14a46c88323243604fc22587fd08f504fe137852f0a6a14ec29483232436074c0ec81db027e11ee5818377197628b209fc15d04de36441918d570a7614a40ed87c911ce261c1df81d303da39042e987b9043e1ff4400862b036e06ec11d847b0b8e19cc37188b7131641cc09f498b94423a1c553447b843e251c669868308f627cc50d8a870a8245d2137c1db04dd261e2e685d50cad260e22f812a92f741a44b9cedf001a2a9c1de8a6e92df2a5c5468aa522ba2a024b5c9c70d7f284451f86bf147125766178c09241a307a4a4ce5d0d59246e1a78ca88dff1bfc27149078a62113a47bcb1122fa1d046ba48cb86ea116a461cc3d186a2d6c5df8c188843168421048bf8b1215f42c1857507520302336c78f0cd9229e1ac8c5c810b06642a88084897316bc25c45df96ea2d9436d85df181d1f4e61d87d3181511c62f68470913714ac2798ae48d432024350486f81ee1f1a426c1e11aed20e601a8b56901b1f0410f4771856e178a3a6c46b177d1b0e09685e28abb319436d8c668ab71b0c2ae855a8e5b26fc00689d6840308040ff93a6840308044f0419983321d3238dc70105723bf2385c0430c0609e2357c6011ad108861108ec88d4b05a410c468b89c64b742724079804a01e2344c7c10795039e4b2815101cd1a1e5918a608c8f2a8c4db8a951042288a31bc3031ecd16de55289fd001a28942db8a9701fe2b3a2dbcaa513fa164c31b8a810b6e2234698800d144a07f475a8eb714562ab41dc891b14e518de55289fd001a28942c986370d862ab231bd17b151a2a948db917b151a27f4552800d251e2892238c41f08e1188610c83d11ae9178e07b8efc80170e6412a800b003a2de22e4cc9d05b62eea299cb5f16e60d3c5c443d39a120f4a290c4950d4514263ab88390a121d5c8de83c522aa473c39f824304820e646bf87c90bfa05442cb45098a52155c98182408a031a8c669406f933e28244d181fd048614044da89a90a1226ac6dd83bb1336371403745099412268c4cf8795136a1424274850114121f0c3ab899f134607f44da89a911ee05cc29989b31b2a266c1cc85570979140627889b9133e28244d181fd136a3c246d789b3135614842808533937226dc0b984e90a9e26d447b873d1bde1a2c4d74521936a28244d1899f1372142638d8ee28a031f0c27444f18f8213a650489a3136a267c2c986c313750c9e3d790dd00410c9616b8d90852f16c430287c312b9096601e932081ef1f0c07b405d8df61c1402e93370e150176192825901720c041818297064e1c2c4b2805d01ee172c44d92b709e246f2192c32504b112b63c4866c864b02e41a8870a852f0964193870b064a1c1437d8701052e01a41239143158e01142268b4c852f0964193870b064a0a5a1f8c3c90e210a5e0768247101a2d52146c7050df64cea12cc3270e161bec5b382ff060217dc36281b924f608e410282d70b960172108c589018106f6121938a81ef0844310805d0b960c9c38586fb01ee091c28040f780ba17342e8862101ee0964380873f0df6184414687630ee208442d985c9064e0c9429781bd13160a5c1a18aaf009230fc759852c852f01742e483250ba2188407b82590e021cfc37d8611131606f438286f104220c9c14b83f10a410a5e10383c3149e453c3be428da0420ddc18f80490d9e09be2948c4684b308441928b23073a) (ReplayFast.packedGroup 6 0xc0c64c802518fe1b1c03c8c5d01e20a1c15c85e3061e1dac5ed8ce1017e16fa078c02f170a1b1c03c8c5d004a31fc66c80f10ffe00bc5c2802518fe11ac1b5848f19a503c69618fa880f30aac0bb402f985e009463f807905e6317401c800119be0c0c64c86c716662cd4187830d17b63314017876919c202fc2df8289057a336205fcc5d09f2246a03cc00119be009463f86c7061a1dc4078402f86fe32da012c0010612337a000ccd300021b1c01782e9004a2e14027c2ad0bc500966178001005e0ba4363804f199a174c5db85e3055632dc17e8c7f00a6009418087b117b620d409787e500f2070c504823c809f000401782e90d8e178c1578cd905fa31fc3a68001005e0ba436385e3055e336417e8c7f004a44a42388bb6805f00940008c99185e013c15582ad055e0a6465b8b8519b231fc8b78053005e41ac41a88370fca222c0828107199a17b405f4107804a0004363804b0c1e23d46ad81d1004e30040cd8246820b000464c804f055a2e1414c8c7f004a41ac41a87e5005e0abc8b782ab0d8e11ac1b5848f176e03c41858bdb025e4abc4aa821b03860ec2078c4f1196d013e61780250d8e158a017c02500020bcc52980af176d009600082830d8e009401e802f17b6093c61780f1020a013c02a809f18fe07641828634820b00bc5ed8001050600940a78bb719a630bc36385e305d232642e0883f0fde02b4078821b021212ac07b803d049e1b1c123912109c2138c0ec82b5010e18d466c8305187103c6617807b8d8e090a012c00104ba00941748c98804b0004141802f17b6096c12e8b85176e009409780510d8e02cc2e08107107a20fc25587e30fda1fbc6698b95020a11ac10d80f709be106403d81c301e1097614186c70bc503665218274805f00bc5c280d9060e31fc14583b681b300bc5c28cd9051e036212dc6c702ef178c179402f85060004017814f86260bca017ccd3176e0a0c00086c70bc60ba464c80af060e000414186c70bc60ba464c8057007a028c21c8ccd088a336420c8c3920c624ac91d883d19c2215c600400198ba00bc6698001029e2e1402b88ff05062ccc59a908719b20a24149817718fd053e14380d880671a5c48c92b5075634f2000cc5d00022e140148cd3005e1b1c183830118fe0bec83580b51062209412e8033199a17ec12f82a518ba00045c2802f060e31fc8358831104a1b1c669830105f6097401988371116186466686c70e3633642f780bf883e18ea019c48f008a2602000c02f00ae334c0008cd90576421c47f4001805e00cc65b8cd30d8e000416c830b0542114a000cc5d0bde00bc0198cb7017e096c4118307060231fc0008c988067334c0178c5d0d8e2ccc59a923b056e1dc46008033060e0c0463f8c9905f600040a788231de6336206cc30718fd02fe02b8c5d068a4d641a9845b180200ec0b580bf01b20bea152ccb706a62594600425d9f52097466c92ad199905de1528cb6805f00bc5ed8c5d0d8e2ccc59a8177170a00e415382eb1932170441e88270f9e334c2d4838318fe0aa486882a519b210e465b85ef199a0a4c01b8b608b530a0c150865c87072ccc59a905d050a0a2465b814f19b10a9e6698177170a00bc5ed8c5d0d8e1ffc47d83130ee211ac6668283054232dc01b85fb18fe41745a28831068a0d4c9ac885518024d5c27b83e482ef00bc5ed8c5d0d8e00a415385e312321ffc141846b19a605dc47d8cd9199a17bc309841f22fe47720bbc283054631fc82e8831104a21549568177199a30042fd83e50082097c27b8fbc854f0bac64c85c1107a209c7d48cd9054e097466692ad19a50a9e1758c990b8220f44138fa919b20a4465b828718fe2ccc59a82a682ef0a0c15c82a3255a32dc63f8ccd06a616a2017cbdb18ba2edc17d8cd3005e2e14028812f015a1b1c17e8c7f050e417441a87e50fde255408281c3043603c611e8c2e805f00bc38182fb0d8e111415d82fd01e2261c63f888705960bfc6628343070500be17d8c5d19b200bc1448708805f05dc6668cd9176e0bec0178b85083e47ac3ef884120ba1c22017c2fb05fa05dc66683cf18ba33642f78bb7005e02b412486c718fe015482e8b4510620d1441287cb1de605843b88cb7171e40e49ac417799b21b1c3858177170a10e415b8e4f185d05de62e86c7052a05dc3ef87e11082209482e8fa918fe0a7c2f141778d8e2edc09788f918ba0a5402885ef005e01f44aa84190386175c600817718fe0a7c5a64177805e02b4124905d168a20c40bb87ca8baf317414a8bb712aa070c0978051005e1b1c47c85ef015a092402487b718fe41745a28831068a175c3e547b785fa0bea385cc5d19b217bc5db802f05f632dc149870b170a1c240978c5d196e0a4c2f7802f109e2d147978c01171e1cce20c87a08e1732dc62e86c7007e10e48688c7f168a0d4c5c787a118011c2617e8c7e8d8f1edc669465da0ba31fa326c3c5043d175e0b0819e87070e0c65444f9868a229c4268c0089e30dfc66244219a8e3c7c2eb8d6a876f1dbc65b436792560d9c8bc8ce083a3106420f83fb199903b63ca9354815703dc27880ed1232108412180ab0f1e0f1435b80430c6e450a055c4f10ffe11ac210824315d600641db80ab0f1e16c4434849d1276126c67492f703a2211476493230c0a4aea278c42104860edc3e184f10962)))) (q (q (ReplayFast.packedGroup 6 0x5cc517873d234d041e4f18a391c26223c46f852d039228cc08386bf0f821d5c51e91c70f8628bc7d58a3a8393070c29681c90f8225aa0e4c107039228e44f1852d14224e7c07c8d1108ba070c12083b509964d0c0538b54876b3cb43e341c9820e14b450889e3147238b49cf4107947214b450889e31d1a041c3e1856c820f28d41e18a3113c614b45088a391c262244703888f1b26164c0fe83b5134a06b451d83cb146607240839053251605cc0bf8a37252228b2083c0690a5a28444f18a391c2622346988f0f01f2223c6c981c3048207f4063815f1b22041c7328a36820f09042a785a108120aa43f8848d0d82041a0e4c5490b263d8c74d81c907b228dc0b98b108797384c44788670b2607f451a83b5079626921e1c52d1422278c51c8e13111e219c2c981fd076a269407b8a3b0786135451983cb88ae21246c843c38a5a0ede0e1824118550ed60d68dc114890ec657189fc875715d410380c087071be4290436b847a30221b3c75709790cc60db833e85b327cc0068a88857b06ec6ac426f836e06440fa42098f4e09ba0b4c37f06f231b2083d14d03b504162e5921c81c3190c38988da803b1a04000400b837e1cec082869d01ee00743d2800b063e05a4070400b8016041c00e8209003a002c28e41cf854e27d2083c105037e00740058af10f821e941af81bd020e0a944bd8baf0452124428e40e1837e00740d0856a801706fc39d810509361b04070800b07090386082849b0d8212540df873b0d3a1a3c00e871301c2171c43a83770ad6039e0a88c2a81c300740df810509361b043d2873b06be16943b7876d06ee21d4073869d0d1e038449f81cf114505a61af84f502d2122215aca7d001a27c2154c24127150a9e0068a9282d30d7c0b4881b06e90a9610383c30765041600e81050b4a06fc39d87ab0f0a342400e82938e7615ac81041d18aa619046bc41bf837e00740e881a0841305749c541d1837e00749a681bf02a207420dfc01d054e06fc10482930f4e0a9424d86c10aee068c12387d2854f0a4c3d381bf1606360c0b582a509361882152c01d04121472149c01d04124cda10cc001262a2efc99c4209837e007410484951686450c24786c10906090c48c824720f608642bb833b02c508260df801d05f62bc43d38481020e090c123907b0aee1e620dfc01d037e08249c581770485096e2088fda841300740df85e30f821a1c5328a5f1352082499b848f0d82297412d8a5b245203fc12ec1771429096e0df801d14be1f042f18a651352082499b848f0d82297467a889916de223c31f85410b1a031c22d85a5098e295c93789cb0aee155c12d87170ece13ec865935c84b71eac23d87d48413031c343845b0ce61a3c34e87a709361c4c8be8a5d19ea22644498b6f117a1b8c36f862b0d66236c52d89cb235649bc52b41bf803a06fc0a8914303a3125461541bf803a06869c5815d0a39054e6748350820f4e2c00e4105a69a0bea00ec7c102a6041c00e851105f603ac0d081d1037e1e6c08241bf803a06842888153020e0bec07481bf0485074612a88ca837f145c3c285111d7e03a412381e30e6a3bbc95c83990679068639d851105f603a40a98107003a1da48f6816314aa05dc121884a82a706840a98107003a144417d80e90e760ddc1ba851707321e1412380f106850686083868882a7041c00e851105f6054c07487c10486068452a8a1514ca0cc452f4153820e00740bb815302c647b4581415388b61da40a992128343116c8cd8fc30ed2054e2ea833c820f05043c484dd003a144417d80e9018e169408384f504120ecc72983b9034203c43b481528343144417d84052151054e8cd89e91352285452d81fd1a65041e26e8717003a144417d80e9020e054c0d0823d0ed2466c4f489cb1352285443b8a5c8343054c26e851105f6116c3cf8789003a40e493a920703421da48ca41a189ba03ac074851115be4b5c382830d06164dc20a9c01d1c29041e1038152803b144417d801d020e116c3cf80eb034e1ce412e8516820f1cec28b84dd0f0a0a4c28885170f0a1e1c12d801d05f603ac0748247034207441f983e7037e1e7c7aa8385072e041a0dfc5b3002606fc20a877a84b7144417d80e90486096c28b84dd0f060412149c399204109763c3857b034e35d42a884770376105433c425b8a220bec00e80eb0e761ce40d341e388b60e641c241d181d623dc0d0401d8f8200720bbc9e9001a297a083cb4d16a900760b4816b240e144417d80e9063a00741218105879617a200ec16b0e56059c0b484f5003a00442d980f111da4064325824703c6064413e89e910fa19a43138f97164e278a078c72706163f0205fc5ef051235ca03dd03525222dea017cba705be31aa000cc2f00021b1c504807a804b086c12140018002337c05f80f1005e2edc0128c7f0002337c363812f19a630bc5c2810505d20ab43758c9919b20c340838c3903ce393c4958d49083210e41da8011199a00c40bb88531a860b0c5e790c682ef24ac670892d07c6300427b83671789041e662800119be1bac66c86151932015413d88311a9a0b0c863837f196e079c5e741058002165c66f40f1805e000466f86c70bc603c45c282ad0b2d03c60178bb70002337c09780bf861e2f6a017c02f004a31fc65b800119be0c34278402f805e2e14617800119be) (ReplayFast.packedGroup 6 0x14565aa8c2d083e30a227dcc97083e324a27cc9bd176910765d8841d1769088e1b4822289e32f6420f8bd489d31d5c83444df8df21f1a26ccf670f8d12f637985fd148112e60a88155185512ce0dc813e891332b4511448195fa2ad41438b0488f71dbc65d446f970e333c20f8cda88b32da463c841f18f9100e26c8164827f1c9c3ec41198232178c3418bb482330bcc5da410385ea128a080c40b02c901be03784e881db26dc026c21f0f821fac08080ed13b225dc10f83b513f62a8c07689d9020201345458aa90b3629c40818a9d09ce33d42a0888d111e464c49e8d9308de3e1a081c21f0eae31148ab8741027d0406076813713b103b655489fb03fa03b43438119154503b60818a9d009a27ec080840303fa070c2d6821b15162aa42cd821f0e820e945518241000233ac5748c330f2e03b2201c64d02010e962a787410eae3d6c8a686070bfa392c9938800820727ec0fe8d95154504064fd8aa9009a2a2c538877f03fa070c2d6821b0b362a8c1208ced0a92464c57480ed911a223c3fd8d93226101362358977043e2a8c4fd8723144607f402680ed108a36546d989d9076a1a1a076c04d01da087c2d889770749013653889fb0e46288c0768aa308d625dc080804d1a262112080c9fb0e46288c0fe8aa313b2152472f8d9514921a1c9498a9c81db120455181650a8e087c07685a712ee27ec4ba8979144607f48eb888d111e22446988e791b26381c23d81b314563adc7858a710daa2a5420181012106040c2af84590a3e1d4c3a783810f822aa424483b5239e27642f393c7122d12263438137113a276223dc9fb154605942a3821f01da11ea240caa302ca151c10f80ed0d6227ec23dca2323ae223469889fb03fa087c5158eb714e20ee428c4285997a0a146424477829a0bea238cb75052a244a1f7c8f5041e0d7c40443dfa43235e21e5c553249d083e277820f1a890e466198c0906b22f92167c345073a0d2a072c0210d1a039416780c4871f27fc0068aa686f302640b2433ba7320c662268164852f02740b2421d83fa164c40e821d0a2a146c7bf8ed084ff364c0c08e770b29073e68391e0839b18a4328411190c24bba076c0ed073e0f240e6827f02ee0444722872d1c220cec707411184fe05dc088862b01da07341cf8391039e47b46bf427f8e46059408886330a5a18ac07692b1039a1d5c1e4839f0b620c8c27183cb039e32cc1bf8c7b04fe0a5c1a18e110aae279a14bc7570f161cbc3df88db0eea0c6429484b2839f4ac42718cb32562138c1bc83ca822303b495881cd0eae0f242d88111020e073c1c7829707be0e4c3968e4507de138c1bcc37919490f7e65a8b1d195e1db490d438f81da073408881cf020e1cbc4c38cb51afe0e4c396429781da0e7c8c68757079216c41a1900b0012384472291db123d073e083839f02ee0cbc1c78cb5193e261c19e411181da059439187c107624ac408889f903fe167c4b88757039e100c1e4839f052e05dc11987bf0d621b745f992f31536153c3649230852f1f041d8816501da1c8c95881cd022227e42cf81cf08060f241cf831d0d02000436e88690d623d9c2b985810b121e3414b85cf2041044695881cf0806151c7f4894511223af4238842502220f7a238c63307bf0c742964111a562073c03b81110e5a391450441cda5621c8c0b281cd1c8a0e6c27181070ede0f1e3198cd0839b0e3495881cf07921c8c076839f0e5a38440d781cd07be0e5c0bb833b078d0f7e39681650fba041a0e6c72d035e0e3495881cf0f820ec439180ed073e059426d84e307be0e5c083863300ee498c0e68ebd02e62244948903113f2060454d43df879238443ab845b02ee08cc19d87bf0ed237e41ef88810346484a1c8c72d048e0e4461044539c92130a20ad37726e90f1e1978ca481db03b43e083b081db03b4537929701da105476a8aa3078e3b544c888970f2a045c89b82cb0a121a0497188690001105653780ed801a10544f6800d0eae26240764415a52e102600689ec87e70c8c08340ed8f1e25341e38f310a523f1c67f8ed313223b543c787950a120cfc81c886900021a0407685bd0b42085a1f7c1b90aae1d5c5928cc109c612dc25c8f670b124dda1e5c75707920f2a1f1c67f00010f2e36b84e319810f0e18e8106856b0f247b3416592b60ad40b283c2856b0ad450c89f10f862a0c45d87c515010f0e1e18a83139e0ad450c8a7d0a9245ca1e1c7c1056a09044e783c3150227c415a8a19079622ec54143cb93e229f415a8a1915023a341dc87c30a3229fc35886d50d9629e48a989ad1b221a040008c2b0b9e14841f743c395020ad450c89cf14fa36ec5334165878634c415a89f114323ad40b28a828787223453e85b913e105963ab8a7f14fa155c15a89f11432164c5158a67238e1f0453c8a81038e16ec4d6888f076a364c52b8fbf1dc629ec0b981650e7a469c53b41c98c66448a083c8070f82201c3ab8a3913c6164c2968a11020e26940e4878f238e235451a41c9947a14b47f74107947a24dc51c89e30a5a284408389c7100e07f40e48a370a82203c5168fef076b0e642ab878f078a0d9c2848f6d032e4c4435b41c99472278c2968a110b72223c6c981fd039228cc89f8d90839328f449b8a3913c614b45088107138e201c2dc888f1b26155c0fe8593009a28c42a382130266)) (q (ReplayFast.packedGroup 6 0x36664b82df1769030614c80230676180c06c40558532182413a80050046015414c860904ea001407b81090bc60574083804d09aa03040b24109928e0a02060c6331c4e30b202ad085067500961398025272a178c14c82ab16d22ddc02a80af96960c2c0844055804a4e542f182af17060a645b4861500462dfc2f682ab16ee0a0c5a3806f01aa2dc4057824d26de0f3c0188d3500aa20c43e580c1170e0c34084c37f16f9030642a8d4d049a008c5bf83cf0cbe1c7c441839f06662dcc5ae86ab169e35845c4402580462dfc5a38031156e2ad416283010cce2d2c012813d06060bf45c38b6904e6178c14182af05722e045af8b770bf62d141aa8353068e2e245a7827116e50096011833b040e0c8c141802316fe2e0c2f682c5168e0c045a580ad006201bc06a925105fa2da4060883110aa0f8420c802306761bf45c1828305fa2da406088350fde0c045a5805509c612ac0128108858b2d1c011800105fa2da41628b83066e0a0c18183010a362d2c02a89bc866f008c5a38001058a0cec103c2070bc50b161708b5f055e178c139cb81040f05745aa40c1860241545a54023858a03042f1802300020cdc17d88f505320aac07b802f04e6081c1b1837b191a0b7c5d5433781ee0b1406085e3050601bc011800105fa0bfc181830102be0e1c19b812f00a22ee45d3906b106220941d5867d0db62ed415782b9086e2e8c3988029168a0d4c4988b970f422eea1d5c65905061aec25584e30caa13e219bc2c50182178c011936117a623d41558207066e2f421c3c2c50182178c0118001168e2df41708b5f11ea0aac1038b77066f0d8c0b442c5866e0304162848f008a008c5639336866f0cdc162848f0c1e23d4494824f01ee008c103937d0e761cbc6bc87c70ce219446e58f6705fe473219bc8f501ee35143a08206858b03043ff4207804609e410340c18972030213cc7fd0096183c15582af18de1eac3c383cb0f99081e3fe82ab055e4df47af40c18182008c99d812182ba1fc2079cbb905c2317a011c02301e60cdc0d0802301830c8c3fe4023804603dc06086a307ce03cc037848d1856181c33b866307ea125c19b84ef20921a8409082270a3a08f4162827881831f0407b806f066e008c07986070182494409086e91a6e081c33288f5070e4e52103ce29048d0486246815e818303dc3d48337004603cc06087471c52091c70a83571856048492b40c1861613bc30388f5037e03045d78d371aa606f41038972870f2f2c8328122866f03dc079860706022bdc246833702be01ba19bc2fd06461ff4122402381e6181c0118d4507ee123428e830105fa057c0378323048b041c1228eb282bf057c5c0424588f6041a0afc12317ad01fe039807707e601ba02fcc6b05b62e9a011c0f701e6181c20c805f091a10dc3518947116234dc57b91671f363c7c64887a90cf219945789395004603042c5815f17460cdc03785e3025e0a0c5e58c09060e089c620885100a620d412287e5038601fa19bc15d1811057e3518af7272a324437384190bde0a540af8b97066e04b40a58bcb0f4e01442e48359070d0cde57b8c91272a0a5469b86650d461b9c8328307174e214441888250f4e482c2e4415fa6a2324430993950d4610644d082db02be1e9c64e415f852a17bc90588cd105903065618b0f05b62bfa02fc0f701e6181c1ff84970706017c1f780c1020e057c17e8b01090220220afc3ef0ada002c84740c18646125c30380f70706121429180f30bc630ac824856d1012094c333856a80bf0ffc1f58485092e03dc079860700be057c060826786021472060cc2b0bc60e0c19b857d0b06002c12980c10d1a39ac225415f80be15f42c1860701ee0ffc24b838301e6099c0af83df0016094c06083ab0e3a0bf420790bd04810f7e079860701ee017c19bc1db0a39099e1c18301001626143e3808986163d9a02fc60701ee0ffc24b838307d603cc13a8279055e13fc044826703b613f419b8323017a15f42c186071856089c1e5805e866f099c15784ff05560a64191806f24a20c6c114823d1a823de44028d80824704bc5d94089855e13fc1558299049e1e9c57d857707be188c38a8b5d0b1a003c0448337024614922bbc58d0aee02222c6c021017a0814191806f048649422bbc30f0a490e0e2c0857b070515b61f78af1101115ae29584f30c8a11421ffc0f701e6181c57b8f1f0a3903ce24d83ff01e61bf437b885e81e71a8c4a388b5116212e407943ff87fe13bc7b7849b008a181c298840d01ee1a8c45887a90cf2252a227c44f02c90cde3d3862306e20cdc8d445638af20d7c46e452d8e5a271228fc6790a3d148633684ad0f8d147e2d287aa89a7251c32b43958d2a09e21c1c58917d10d362fe86f509aa34da177c5a5095a1eaa14ec4d302c908660aa8919031a120c249846b1db2000447d821906062b1c0118041053a146c07b834d043e0bfc34382ef04661efc3ad9212869b3acc08382bf072a0d14180824712b90bbe75981070ed20afa14eceb316622e0c5978c7d19b6316c5ff829d20d617d4418882504be0d141a68ca71e6634f210cd35d04322fda0e2c15501ee00d403c82f300860e0c00088fb270e0bbc05b851f061a146c5c18cb5181a0714665451f90c61aa420a824287070e0c24a8cab20361e9479c451b8db62e1c640863d199d) (q (ReplayFast.packedGroup 6 0x1ae2020c6a9183a05542f1828300020b742fa85e10cb2092438d82a326d64c5430c905b168a20c41a28353068e0d54441845b17ea323464e8707008205ac41d90a91d461b3a017c5e3050600a400082dd0bea02d4183931500a618f482d935d10621c6c412936b04be0d4c4b28bf48057000416e8c94804f00940118b5f18ae317c62483cf0056197c126802f000217cc036933711fa0a0c151931500a6186482d88311a9a220c3838027183a02cc38f87cb073e0ccc0b083431895009e017806d004a2d7c99b88fd05464c54141805320b620c441a87e510aa0ae49b58155016a009c20c802502aa008c62b896517de2c842358d610ece3182013c02712ca2fba036c02318ae00bc00085f318922d7c012833b26ba055420f86130db6178c31c8283188241844528d431112197c18383050d7230749b183bd0e3d00be017802480bf3b6419d402f9db23162012c02f020e0c8c03e806d00be01cc012806f025e0bf417f8bcd17a20dfc5e9407d80da017c0398025004601f403785e304e204bc06a82b9053e2f345df8bd880fb0fcc017c06d005e0bf465d876f1d6501b6039802500be00bc5e5812f00de14740ae89c080bf01cc0368025004600bc4978301060e0c3c1859351175e01f40a5806f0bc6035414180bf05b6017c6498bbf20d617ec9c988310572209442a87f71262097c1f285c9068a0d1c27b90250f4e143a05fc0d518ae31045df939305720dfc3fb407d805e099a039c07317220c1c0398b9100462ec40178ba3004a2e9c14380bf176a107c1878bb900fa41aa05fc025005e2e8c5d3828700a601cc5c88023176217ec497830f1772186413d8831104a097c05f85e305722eb449880c0817f052c5d9407380462ec40178ba30bf601b407b8025125e01cc09685e3050602fc0b2841f176a17f471382b9174e2eb40618b4517720c0c065c6ef00162612061c35501830d4c1a38bbb172e0d945d540bf80e604b42f184190caa01cc09685e3050600940118bb1005e2e8c2fd8bb5017e214c42d8841115221445d3830917ba2ee205fc06d004a008c017892f01ee2ec45d18073025a178c5da80bf1776181409180f923ba11ac69b86e70cca419205fc2830bf602fc12f882b10b6477423586a30f2a17e205fc28306aa2eb414f8ba720aa01f641b888b017d01ce037807d00de00940178ba300460cec191810705221dbc5d6406d805e4cec017802500da048417d806f025e0c049b0406d80e6008c017800100da03dc012892f01821064061812d02964d840288ba305f6000417e8303174e03cc143882f20d5030e5d182fb0002178c14182a306060c045d380f326c2014c1d5895920d5030607b8073005e0bec011807d00de1bfc56b82ff06060c04229857524a214e45de4073804600bc93b8025000201b420f82fb01ee01ca03ec15d173901ce17e82c480db2ec41708c5680ab008c036402f804600bc02a806d8dfa1bdc19d405580aa008c039807d00da0cec060876f26fd0306157810680fb01cc0128055174e008c5d885e305060abc5da8851083e18542f68a0480db095c017867300e60b9c42188b9004a01545d3805300462ec4015812d02962e440368bb5083a107c147807d0fbe210482e86de80db052c3048673055e01b457b810701820132039c02500aa00bc0618073055e178c0658273020d032e0a5815d178501ce011833b03621164039814b09e101ce011806f0bc601d403980cb01a2035415581c1199603645ec8cb5192e0c3c185846f0cbe41ac4188d4d05920e7c7888b5d0d562ffc0c78cdc8383008c2f182ab083e2f54658830b06fe32fa0d8c1b10bc60aac2f1828300de03540e08c79179a31f42f6830f23ba320442d861310b107062f1828300de032c02981c101b22f6465a8c97061e0c2c66d865f20d620c441a8d4d0fca0b240138f1116ba2ffa0e0c0530bc60a0c03780d5019621445df8831106a09c45ea8cb11a9a1f94649830f0616009c6678cbf17f6197c5ae82c90742328a0d8c12d02962f545ec91f11799030e0128055004604bc03780c3067605740d88c13025e3cbc61641b1840e01ba061c025025e01bc0d880f9005e0154157806d0582041a036c15d0c120abc13a8009000a239c1af8be7006a01b408284d30b9e1f04061876f071607bc0e0406d82ba1824157827500120014473835f006a0d3426a86610d461e9c3b0876f06361ea403684411aa608bc0e042c1804a0154139cc7b05161dbc65941b1805e1824339825700460b0457b82e3108622e41918107009a0304468833a818313543928164805f01540128023000200bc060833b01ee0b1417781b104e50bbe012805500460304000802f067603dc1628bb1036209c2162c2c5176231e46658271025a3cba162c273025a05741628c2d23e2304a162cbb50c7a2e9a139c5e306060c041398bb917222ed45d386db00a20eaa139c30100de0364097863d179909c6037812f06022f52103c023067606c60ae851481b301bc097830117b10306380802f055e0c0417f860304ea011c003830311ce015412780250a423d9c3b3876f0f8e265c0d8857105aa1ad408386410c3e03041778ff909b50306659828b18f500be017901f055e04242f1402f804600040608055005e009431e80d881832ec416f8c9280ab0a6417e85e300aa0304084c15d0d51) (ReplayFast.packedGroup 6 0x18cc02380d5192102be08d84cf015d02d602380b501ab00f401140b58122011c00380950646046c18191110196013408381650c660bf4668815b0169032e2568041020a04f44ca40b582ba2dd204ac0470bc6024405a8095004502d63ff85e309ca02d4028851c816b0c0c17f83011faa17aa039c5e30576008a023c091016a01cc02387ff0196139428e40cb80e6024405a8053008f05940268323020e18cc02389471bee030c2768c9081873b646684047817e031c0aa9337008e046205fd01f009e0bea039c0b5012201cc08d84cf021e02bc07a901e80e702d404887ff017e22d4458807315e206f408f87a50f4e1af4152862d05261d8c43e817680e7024405f88b10bc6102c2d78041006a01cc30482ab0dce34dc6a992050252049c3d38394817f02443ff85e3016a014417d40b5812216bc020825306060bfc1808317017e15fc2c28949129602d43d580c32676032c26786c4819701044a587ab01864cec21187f081870d8c47140b5817e1614048857f05fe252423184650b0e0c0418182fd16d643fc57b85e70c0e030c26180410b5e252c011815b0bc61dc434582830046094c18b80b50a0a02741b589931c1a304c5e18c3117322d12061c09115ee181c2f380bf097a43fc5b580410b5e16142bf894b05fe2524356830106060bf429b8413096a102c3df86b702ca087c0b588b319a218cc1a440bf86020bfc17e830304a616bc02084c50a56104c05f87a501e6162a05fc091019606341808303017e04840489026817f013c06540918b5e010405f845d2356035426580d906060bf417f830123aa131429b852b08220244563831701b6042c0618ad6821702fc34e86790d3203ce346899c81b702fc362869d0cf2036c34c40918996178c22e8041000e12b496e87bf01e6036c3d589970ed20afc48280910bed036e05f80da81e7001c25680bf008204ac06dc623117e1e9c38a40d981aa013c00540d588ba0104065800b01aa0c8c3fe810a81ab117406580530015032e18183010981011e44288e70c0609d439d8047077d030e13c80c19a8a1d1c47a40bf849e094c00540b5812a0274254823c816728741e08a98815f102c68586ef0aa6447a03ec3010606342a039c40b0b5e178c02f82ad055e10842948dac80bf178c15682af089901062d285710082031c03987a900fa0bec090870500bd01f6039804f8046056c02740738f520104063901f2676008c156889f0bc603dc0268303249901b60a884ea80ab027401140418f52169402087ff0ae20154146933b05f6017e27083010606409a02ac04100a7178c028c2ad0045010625c8b9d02ba2eca017c3b1144a2a94017855b155900be4fe802f14c60ec45128aa50976276c02085b700de0264019404193fa2a941d88a250b2605942a38ed1111a34c45158a730eba07f475b83b9005e298c25d89db046616c44be87570aae3d9c8e385b713ce1ac4037896f021a19bc019c0231b2100be01785b700dd00be4fe83b1144a06cc0178aa512fa00cc4ed8e8d0eae154c1dc83bb14e614643ae91cf0d9619c43248c530eea041c1c688791f0a05cc94a8a9e806727f45528593235e0ec4512897d14560ed4539402f82ca00bc23589fd154a164c2a38ed1111a39e469883b1144a07f44be81b314563adc4ab8a73077203e42db8e730a3201bc54b86b12106157c71d8381239e0ed444089db1f0a036a017c9fd154a05942c985471da2223469883b1144a07f45158eb714e60ee428c86b10daa25ba015c55502c9009e3b3876f063d00960e58164804703dc017802b004a008c01389290676055402187eb04362b1c85486a8805f009c012802312520cec0aa85e305320712015c0250046009c494833b005305545d44027804e0c240128027060600a4376802b0d520544012802706061bb401585e3266e1ffc00587c70daa4a7a015c5fd019500a601280230055009e01482fd004d00a60128023005200ae10c833a8053009401380b9004601042f1828305720a8c0148b7f16be2e1c5bb8b69006e17ec1808b4b168a0d4c4b28b4e805301042f182a30572009c012802305fe00a465c8c8106fe331a014c5e305720a8c17f8029189e31041bf8c548053178c14182b905460c040158ed9000200a4609906b106220948b180b912ca466a014c5e305060ae4151830100563b6400085f5005202e44b2802f0066092c5a285e305720bfc1518b0718e231dc2f182a30ffe25b42498169123202e479982d6806702e44b283451606058c387805106a62b6c56c803280a31c3c58e8b1f0067246401983a9068100be0148bd5179a2f445e085fb20d60d4c57c402b817225949068cc918b231ec66a8bd717fa17ec9ce8b44804f00940158027005e0544618402f8ffe125466a40278056009c0128023005e017c0118b7f006e17ec55b8ab500aa009402885e30ffe0a0c15c82a3093a002c5bb8b69121a198c49d8b4f06a62d140574051804a05445aa402f804e008c017833b00a2010401485e305060ae41518cb306a6332463d85fb00a6416c6be920880a300ac011802f067601540128041165a2cac5fe89650ffe02dc24e800b1205010625c8024805f00ac76c80248057009c012802300022fdc2f0865905ba00a464983cf0056055438285e3050600bc60e80510082325c27d86130db6418445288891362))))) (q (q (q (ReplayFast.packedGroup 6 0x1d7439e8757238e16ec44788911b26381c07792270766271416582d3004602ac337809913cd02e62959106816b0b6450d4097812e01ba04eca93054e151c8498a1c813736440374079826e1fac10f87c115462aa42c880ed025a1d5c10d824322ae2a740368d1314e101b63c788d5238e2a52020c303062d00b602f8019049e012c307820f1e3e351c637806d0082088c41987391c2a1d5404d92670e56029414d822305661ce470a92670f8a153404e80790059029600c89a6813b106400c85350a6215ec2d7906d10d649a43d584e116122ae447282f9025a3cbc562409b9e3e012c3078c6f0082088c159873910661f141278e151a8e017c00c8d0905e2026c29a85310af215f42d79269240e13840b581130746039204dc0190096183c6378f1f0e72342402082230566093c3aa8e1500da351c2a6805f013a10a403c8d6a80833c7c39c809b009601047a7883280833c7c025860f18de45ac04d8d47049e00641b080410f561d5432087648083351c04d860f049e010204dcf1f1a8e1534025860f18de093c04d409d803215341278d790eca0d847f0409b80321ce43aa877480db3c7c70a8f1f1c52012c3078c6f06fa3d3c03681e10cd6012c3078c6f049e00643aa850680db3c7c714804b0c1e31bc1be839b1e3e19ac714804b0c1e31bc1be8d4700be3c1c916405f807e017c036860f1e3e351c6378e29013a0df2042cded17f901b601f806d0cd6182c70a8d5a80fb0b2c8f6406d80be01b47148c0300fa15bc2c087aa80fb017c036807d03ba07541bb407d80be00fc0368e2907f2027421e80871c6a2dec083835f220a01f40f38c1480fb301c1bb406d80be2dec00c806d0d221a146018e330aa2079405c406d80be2dec01f8ebf014a026c04280991f660bec05a87ab18de026403480190596173403782ff060201f49bb806d067a090c3de40b58f0603dc181924d043d0216052809b08b6017c5bd8f190b46487c71984430332021402d8c15020d029602f803f003210e471a83fb0b46487c2e684671a1221f43c189e902ee295452f8a651d56285204dc019017e006404d831d2429026e00c803f002e116c02f842d0136069c0f281d50b460e2484a87551ad5026e216803f00be38cc6ad85cd00de005c0348019059a0bec7f880bb097e01b419f928480db27a452c8a5b149a097202fc03f00d20f6400c805f013601b405a8d5b1c6a182c0d180a5017e01bc90882b7160627a44e58a5d14b221fc49a40bf859a11da052c0bf00de3ecc1238391014a27a205ac0bf014e01b46c287bb1c29029e00c831c814b2e7c52c406d8136017c01f801900da0fec78c84670f120c7401f83fb0b960294053832508ed01b602f803f087a01b42b785a318de1d1405a82b706be0064065406d887a0d7c04d805f007e00640368d5b0e8a1eac684858101820cac065c7631b2230fa061c55d0512321c36d8c8881831d1405ac36f13260dda039c28518c501b604d805f1cae1d1c3c487852042026c72b8d5f071213bc21e835f00be006415b8073010611dc129806c80e71e1c01f80c100e5026e01f80190d221a146018d8d09de153404d835f016a02fc060839700e5030600982b71b0902fe00c8d90816b300c6c68b7b017d026e6c6842d087200fc00c868518de300c5bd8739017e15346f5845b00321a14348839d013602d499f8b1a817f153400c86850d2202e639c87cc816b15e42bd857d15762bca03cd33f22d501ce3898c3e80bf006417a805e80db0b3432d405f9a8e00fc3078c6f1e3e2dec39c854d0f561e1c02f82b10f99017e11187cc80ab1e944674053883e2e02021c22500e501063208678803303dc029805500be0064005818d266d006602f804f165a008c0a680550086013c01a824f00be006402087ff270e01e441c80bb016e13443078d45018231a434c405f80aa014c05f404380aa014c05a80bf1252002c0c6401980aa014c03685e300320abc00587ff05f5006603680430032138403685e300a6015402f82fb05560ab402080b90aaa429440287ab04f23d5a05cc2471051017e00c806d0bc601540298041031a23ec235800b055a0a6402f9049048e20e467b87a311b5017e2e288c2803301b42f1805500a6010480f933700be096400c87ff270600d4156860f0ac6121c05b81d10d3101b602a8053017201b480f40b980aa014c08440b5a03e24a499b405580a60154057800a80ab0154057d043004501ce11382290c690156029804300aa01cc76c80e680e7010c02981a100ab1ffc270851c80a701cc02a85e300a6199c18082ff05fa0c0c1298043015e138c270869d0e26226c86a82530cce1a74389848d0aa6188c33486790e56360445f82b7120e1242057c0410bd616cc479841504220256297912a80e7015403940918122310c145876f18a1024614882870ede31ca02ac02300aa055c615405582b6008a029c05500a60154181804d0646024492680410c0609d400384ad13290246027805585fa011c99d80550646056c1224055808e4cec02185e309c601542fb404781720d440114043816a02541918107008e001c048814d02aa010c05782fd00fa032c99940af808e010c04a81550646041c0268091266e251c0578df702ca18cc06140b5812a0c8c04880b5017e251c0578df7012a01341918107016a02fc04880af02ca) (ReplayFast.packedGroup 6 0x5f61538a1d152645442dc4175854e28745498f7522ae2a442a08cf5111a34c49678a1d0732155c6e181ab141a284c12b80b282a33dd4615412d83c2047a05bc7571afe1dd409680ba808f0544023811f21520f240118351119202dc9bb4047808e00643e387050df6008c0a79336826f03040b04135891a459207ec5290a72052a03dc9c300f503ee0c881b703e503260b581e506ba3042040c84b075a000a03fc6d90c6607240bc91830dc101de0ed8af08007000c53789ed010200341db4003810229bc4f6800d142e3a3400180c900fe01dc03687c312f501fe537800d142e164c040807f041501de53780811c26224475e854902e605fc0c08a5514da096408380770c6617c421340c98006020453789ed001a285c0d68e131122381c70c80c9026a05cc5368a5501f61b64948827881f7020453789ed001a285c9cf80ff14d6080403684c904bd000e53789ed0102003450b939f000601b4139813701fe29aa001ca6f13da02040068a17273e03e4709888f10ce164c2a4894f054a09fc064829301fe03f407d8a6b020204f42628a6908aa0a1c069817502fa000a13fc2a5010229bc4f6800d142e384c447820100de046c5348a6b0f8202ec017827f030629b2152c08114de27b40068a1712f63a3214fc02306390a6e060853c8533016c0514081810229ba0eec297004502064e680810812285c2ad8a748103102450b89ed0366077404042938d621b544108a6a850f27b410088aa84cf048c36040818b260204119875711aa16e4535888d0daa34c474c8f6684bf4b0453441dd93da003450b81b301023dd44a885570732455c9308a6d0a823b948ff8f0b14ea0ee407c80ff0eae29ac36a8f670b0a1e2c3c6804d068627242f24111912a14f40518112812f079c3ab8d7f01e607a2040c0810117008c04d40818102022c4a8828b02b205142598a17012e041c1388a6f205e22346db81110c6601b43e187c514ea3884017411180d209c404b828714aa0a2c5378547022229a481788911d7a155c040808b12a205640a284b3142e4bbc7738425084e29ac20083db0b5e27b4536890f069613bc0ee84e90a7904461458097020e09c4034826704be29bc0368a6b205e18cc088428f803203a410c428d8d3601b2145c15718550a1e0ab89ed012e041c138806914de151c8eb88911d7a455c5368c2b050e099c12f806d145229aa143ca691c6a0f6c61442858b220f7213dc60b02d1087e065853c81db03dc03640798032026a001c47908ea17cc1e7800280db1c8c076821f0eae20345548aa3144601b453880791b762762036caa3101a2aa42c8821f00da288a096c12d254d028e09680a284f304b49c24179825a05e204fc12d013d09d609684e0848f04b45f6411f825a091a037c11f00dd046e08d806e811f023c0374273880601ba041c08300dd09c61bc806e81d303a4037426789ae01ba12fc4cb00dd05760ae806e82a30544037415582aa01ba0abc15700dd05160a2806e82b30564037415b82b601ba0a6c14d00dd0236046806e822f045c037425d865201ba12cc32300dd037e06f806e81030204037423b847601ba045c08b00dd050e0a1806e812302445c6425783da0d9a126c2ff0c6d092e00c8500849301a423840e183c6038206ec2df01b909162b983828487063428f423d8b1e21b2117c7950b3903262a280c8845300644a94227831a247200dc00d0035089600c85d48443088478341db8032076a111c0191555050600c8140843b00643fc4219831a3d2a10bc0191219085600c86a68423006430b4207803219da0a7c2ad029d074636991b88397006426e41c5803210120e0c0190d4506f600c8516836300642ee41a7803225fa0d0c01910d1066600c86e4831f0064348418d803214420c2c0190d09028e20c80a282f31064271416988320ff20b2c41907f105862288164829711240b2413d898e059209bc4cd02c904be21b8164824f10e40b2412387ce0592090c3eb02c9047e26a81648237133c0b2408f811e059208cc43102c9044e2168164821f10ac0b2410d88520592085c64f02c904261f68164820b0fa40b240f58c820592079c43302c903be223816481cf19240b240e5885e059206dc43f02c90366222816481af10d40b2408381060592043c08702c9024e049816481ab15340b240cb881e0592060c40d02c902ee2a98164813300643aa404d88223fe200dc01b009a03dc10f404d878a1f0c02685190d621b54323401b8132006c05d80190d82385439c83d902e61374060855b151d030600c91e1111e387404d40bb8132006c05540339c06299200dc54f0b261e3c1e287c10eae45547b3802f238e1cf4358801b0066060c05d8de91bde3ebc0b240bb805e07f42c9895f12c62a142dd8559043a223c6c98ee3042a06140bc8ad10bb500ce8e3802f078a1e3c2d8859314b62354037803301762962019d15509de16840868def042e066444a80328177164c2dd888f1a0a364200dc78f078a3d9c35891550e7a1f04017854f0db2473c44083a50b76224c45e8ad1078a1e3c16588e1003609b417d8deb1b22339204cc6d9124602ec06083c5013228548e7888109120e9400040c1817602aa05fd0b9064d02ee00c86c11c2a1ce41ec817309ba02d48f0888f1e82364406b40ab8db21f1a04cc9230a9e164c2d8878f078a)) (q (ReplayFast.packedGroup 6 0x2840078007016a041c05180bf80ea2d5205ac0a10053007c01780f7063a01b434080d100022e740148c2a8143022c0ad8c2a813b06e478b401f8f82034c050873b003e02d40e5811c803f006c069854119ea223c31f8599014202341cc801f0f8a01b439d855702764c3c04e8673031e061410887cd01ea18ac845409d8142034c006801b0a8233d44468db7111e219c4488ebd0c7e16640468399003e02740fe873b1a623afc7f38214813b4c3c00c82cb011a43041cc873b04521f140368a270ea2027418e8ebf019e041c10a83b90f6a1ac43598a1d0f5e0c9c26280c5080204040e480de813b02342ab801b0b32063c0c2821101e21f3407a861f0c36115422b80bf013904ee069811d8006006c67a888d1a62003475893d081a70284046801b0b32139c4b88aa70b56155c3e283990e7601b4114811d144206e40e2800303fe1e0475488eb11de364c3eb87f508aa0054544846901a62a4c2ba8583040a080c75f8021064e06146268099096d005639d8019044a06f4810878704da00543e640d3811a06e4036801b0b32139c2348a930252494c11d8e5501a64a8208ec08d07321cec11487c500da155c4b8801b0b3207f44a08f491d0e0ebc001856510ca1ac435990c102824c3c5498a890f5e03c406784c50802158408040f18ce6063c0c2821108e61f341ed80f4819f15c47b840a180361664050818902ee297c50a90ab14c9028605080190036003467a88a1111a223c38b8db71b264a6400181cb016a033c0fd856903fa085408e8a26816b006c2a08599016a3fac54740cf80361504455809a811b006c04689d70a5a1504067909313b9033e3e0808d0036275c2968cf5111a34c40678a2b0005033e04680cf13ba1d5c07b806d0036275c296802f19ea224c45e91bd238e1ac44e9887115a2026a067c08d0036275c2a090930a59006e04680f113ae14b44ea801b00063aac4ee87c3011a03c44ea89d70a5a04ec017806d0a9e033c0c189d0827703c404689d70a5a275400d93c9000503c60788a9b01ee04ec3e0814882a706ec10f41498276054c1198a5f0b621544277802f02fa38043ab8149234e0f440c9812302fe04541e2875d238e1adc44a82bd00460b2c1d9809b063a249c7ba8179020e0f5c60a417f94be08cc01788810292469c0b98971000637641978df91b563d9a0a4c59f12e21c5c39e86c900063d9c0ff814882fb00bc68f800121ce0704544806d0eae08cc0be8003078a0b2c3ed417d94be08cc1cf81ff065e1dfc7d5833d11b22c544238f7d03f229445494153827638a40cd8153259a347c00090e70eae1d041cc8c4524960dc20a9ce29033604ec2a88971078a06d428c86d51b9644e44b387491a3e2384285824b20ea042209dcaa7027628840508e29117600ba09dc27d1c521f1a099c1c5000503c62ab80f0822f096407b809b020e01b4011828504e103c600680f10006006c50f81170ab62a8208bc01b108a003450f83c50f821d5c28c802f238e47843588a91111e2084682809a81e300348d980f701e200bc70a81732532364c44785b881e303c4698888d0b7103c6067877f0b2606543ca800d14561222067c01b000604cc2a3812322fa3e8c588408d83860234006824101e2041c709888f11be03dc03680cf00321b0c01780231b46462414287c70626000c3bb808f01060f141ab824d0d1a0eca067c1c3011a003412080f1020e026c709889916de05f409c80cf185633bc52381c316aa091c09380d9185230b42f683e110a6350c08b839f05960b0c60d41179c26223c6c985490b2600340018201263a084c74b8173005e367440040f1863a023470988911c0e223c00c8023005e01a468280f10006006c42281af1d3503c6709888f1b26164c4b48258811b070c0468117023e04ec07881068277023414f4117811a022a078c07116a9023607881c3027600e4046811f25e90236078817f005e04ec0a98a21022e023404781070a960f544018d05016a06b40018157216d04ee0bf8153144225c40e181ab023e04ea0d6c1af02fe00bc034859f02a628840ff93a91cc2374c0b9817725222a6a0d5c17f02a628844b8815702774b8443740f181360c74083806902fe00bc2cf81531442070c08f80f700da03c485b82cf000606bc1c9817703fe4ea46508ecd15364a4c05a40f1823e03dc078824712e20c04187830b060e04a409d8a4f007a0bec61587c70232036413a87571ece1a7c0e64181803209720bfc0190386026c18e811f020e01c45aa81531442070c00c809b023e03c40c08a5f182205fc5f2418182a628840e180190136047c078831d020e071400185b312e20604527809f25c2003c1c78231047e15d42c185890a7e1cec3d58895030a02620c0c1531442006404d831d020e0714001803b0f8238541c783731535054e0c080690386086c120897117422a6c0d58019005e2bac57680f700da1f1c34087570a9e00040e081a1034e410c20385a1264619440a98be0835706040348ba11536070c10d824115d62bb404d831d020e091c06a81ab112a027c01c88d3173a16840698a8883570e4c3b18c208303070c10d824100462d541e1817d80e2026a0bac17514b62a4c1538f75143a060454c87c30b7230ac44682751a6205f42358189108a006c5064181854e28745498593178e000c00d8ee51521) (q (ReplayFast.packedGroup 6 0x1e203ec00d00ae006407591ef13d21f042d287390f461da488593570d4a06fc72980b280af00344f4803d031a006402b808d04460864419807d019d023601e818d011a442c41984d10379023600c807985d606fa02bc03d031a006402b80790ed206f4909883309a101e6179816280af00f40c68223043220cc05380ce807b006401e87c505d2003403c80b113d2023401e80570f8200643b480b3027a0bac04c40b381660c0c57340b3801a3bfa058c08d00ae00344f480a78ed2058a052c00d13d247bc0a340998b4a06340bc87331a95024e015855102d10236006808d04ce02ec4f481bd007a015c00c82eb05d208749098d83024204343b180b0811b029c01e80570032026c006810713d201d417492131b0614cc0f28246807b169400c845b001600f40468225037a1e1c049826503021f1422d80a502f20264321825a812716940c6800b011a033c049408d807a002c2d2818d003202cc8858833094e1c1422e808c8167002c30680b3007a00641318169030216940c687c502f211740c584a68167153c00580190e721ca4976403d817600f2058c1a525e100f6005818d0032116c01e8225037a033c3c380b104ca190c15587cc816316940c6800b012704ac00c827710660bcc81f403d801616940c6801908b600f43348983016900f63b3800b0182024c025803d089d024e0058019016901fe06092f080af02c405d809300ae01fa03ec07d037d024e05b8093016601fc30680b100de1c3c22d857908fe117c2f280c10e1e1d7c3b3853d089e0cc401e8059055a027a05bc07f0b4a063400c812b016b0c7461b40b38b4a06342bf820f094d024e03f87a3016201bc0598093256a13d481c40b180fe02c4059c16f207102c603f80b10f1247b2058d1b10f8a4b740bc8078812716cc7ba8aec811b05e404d407f88b608940e5833c80ef34bc66e4057837e006403e401b8126006a01cc53903b2058201ac2eb05e6002a019c3c50005007e00181c5005d006e0438020801f0b2c001400d806a015c0068003007201dc513400d80ae00d4006808d00660e640f6800f0056006c860807f144e2a9c0fe81b30a82371478583b9003e09c404980871eea03fc346802115ea05d43c9826903a21ad200fc03500fe2a9c02b8033011a0e64006801f005e07bc7ba811680ff00cc04690c100ae00341cc801f005e01fc0f788bb1eea045c510407f8ea2007c017877900ae00d4006808d00660e640f6800f04e2024c0438f750042370c29c807f11e23dec7a286b1217203dc059881f00d901fe02b801b1bb6365c75a8cf51441015e01a800d011a00cc1cc81ed001e06e41c7927d012601dc001933500ad01de04680330732003400f802f0a263aa419688eb03520dc201ac08d00660034007801f003613dc03b83c9006901de019808d0732003c015800d04ae000c01c801f005e1dfc0ff87c300da006c2738a21124a248446385a70a8233d48fb919321ae22344478891030e05ec33d86750e2e1c6442389eb1b260dc47c3832d01620b1c1d34039811a00cc1cc800d003e00bc4888a2b07761c5c40c912706e100d61cc81ed00561d5c13487c306be06e43ce927d01260a5c043874b020e13d41888097220a292c9a44033806600d40bb4033801e007c017808d0036166401a8a5f142a07f48ff803307761d5c1198003238e296c46a8028806b007c017801b03123efc01a400d82e6003c00f802f011a00344b880350732065c0c880390006015c51088bb154e473c39f80e71afd015e0dc86ce807300d41af8971011a003c015801f005e3ba44058d311b6e28ac7548a21071e06e41e487110eae1d2c2c18152806b003c00f802f011a006c52f872125fe08bc40a88190eae000c08a91c714422a4c0e3802984e2022a006c173001e007c017801b0b32139c2d3800d0a8233d47df91f71e0a2234447800307b2364c46f8e7700521a1c50a918903fa47fc829803305961fec1dc80c70eae08cc8e3845508da3f7452d8a5911aa01bc2504029803615040b9801f005e47dc001808d001e003445087171e0a0f640cb811707323dd4014808701ee30ac06c80b70f8d00a61cc81e300560b94783844f0f22042c073850c801f003c00d8cf5112622f444c8b6f11223af40068543003e00bc04680f7022e01b47ba80291856041c13c8dcf01f201fa007c01f011a003c07b807701360c747ba810700ea00d40ef8b8102f24ac43e3403580ee026c00d80f700da0c7408387f3151202340078f750372150c00f802f2102297c1af89710aae13dc93e803905ea0ba41358035029e028c44a826d02d23d5c2518713239a1b340bc4039811a006c2a1801f005e420452f800f00ee026c7ba81b924fa03dc036831d020e1fcc54480750c660e644b8837706da1c5c397803900ae0bec339874310f62a4c22e81290099015e0dc82ff06021ecc11c4039803e00bc04680c700722314051800300ae49ea03bc0f700da003c00d8543003e00bc8408a5f06be25c404685570046011c340815703b2077c0008f7501a21b0c7c78f0d0262410c10381c100ee010c5d986630921028627a857f0b06283c010400f801e0284046801b0a86007c017908114be49841cc89710aae03dc014806d020e1b0c3f98c2b151205e405a91d50daa1f1a05ac01f011a00840cb826b15ea40dc8e387c6801f) (ReplayFast.packedGroup 6 0x74c2d98b2704a21c14184830705fa0c1418b8095047209d429e8589091a04148e6871280ab026c0208015024e04bc0248043021a035c07b8309060e0bf4182808102d601544c9819f0212048c281835d04ea48143e6405584420d943ba85c703ae47bc576853c80872dd41248b528083010c0ae8043002a3dd4038805d00aa05940b4848f0ba2010417d405d80ba010c7ba811f002a0114024806f091a11fc17d82cb01ee0bfc1808303063a01b40bc8f2b020e4ac40268f790c6601d48c2897b171501c603883f500dd01c6037805500863dd400a848f05f6094c020c0f70602010202ec043023e005401f81df03ce0154025860b10ba0bec180803f002a010c08f81df03ce012c305805510ba0bec0f68f7501ee0106020817880972c0c1bb80f080830bfc020404380ba0054021804b00aa0bec0aa848f20bd010e165804301ee01b4004805509ea004400a82fd06020c0c04d831d04f205e408380a308fe3cac2d7804d0bbe14e429b86ae8087010c025c03f01360c7405f8106808703dc025804308fe025a025c05d01ee094c010820d0d7a08dc04d827902f2049477a404380e200540258043022d017602e809a8097012c07880770c023b3c3b391a702d1012e1af804b06ea46348f383430b161734245916480ef0d1403b8d3d014d017602e800700aa0054062827880e301c400a804900aa02f4062c48f059a0bea05ec05d012f09e404d405d802a0172038c04900aa005404d806f091e11fc17d8253063a0bf4180830301ee041c03681790c6616bc19391d5009a02e47958167014614dc3578b7480df03dc13c40558c0e04d2025c74104f5010e31983c280733dd42d980430b1500b66bf87c6802b1ca417482f5002a3c7c01c819b0c1e012c8b280d5005a0d7c10791571cc60e643a080550f8e025c93e8f770135015608586f10fce1f3201cc01504c2041c04d80b5023e01c4615903d16a9005604d8015023e0ba417a8261002a0bcc1af80390096183c1e5820f049e091c04f8127112a233c3ac87130eae47343af82430de21f1a01cc1070096183c01c808106b60d8c1b091a702d230ac09791a480730c2c928401584c20d7c025860f041e093c049811d002a04c40938271010e00e40ef91030322075407d879f0222118425286930e2500e6179824f0096047400a8131010e09c4093860f012609841af820f007206e4088922b0e26010c349845f119e162a01cc0150262036c1388f7500720e6457a85c6807300540988261023a049c49580fb08c20bd42524015817a04c4307804b01260984127801506d24404386826f03de07d40dd81b90f3e3dd403788cf007203d43a14015817a16242c2813101ee0474062824f002a14ec0dd81b70f3e183c127807900aa04bc2e340798f8e0e6428380f50ca10056307804b0126083c00a80790732043c7af40158c1e012c049824f0732005205ec2f3026203dc08e860f0096024c130835f041e0e6405e81bb02a607d488081bd1eb902f61af824f04de0084230858b017a08140958f7524a104ae037812a8263183c0258148823b03dc2d284990aea15cc08e82e923460c2c18784d8823b04741cc860f009616840b482710b4a024c1af820f049e09bc098411d8c1e012c2d081690b4a024c130835f041e093c1cc811d032204c60108f5d02a50476307804b0b4205a42ba8093049e03ec7ba81b903ea006c97481710b42183c025809301f63dd40dc81f5206a01b424b848b023a0c3c926411d81f63dd42ba804b049e04743be40fb8c1e012c04980fb0261047624b860f009616840b4857301260d7c107824f061a0c148e6811d067205b413785e50eb2044208ec14f00410316130811d013604dc86082f305d2051c2b885751fba25341858f75018a04c20a7c01b230217620a4d2cd02d1051e130813721820d7c08e820f1d1204c404d894d1ee904c6307804b0126093c01081bb028e006c0b481311c99051e0f8910303ed05063898894826f047404d8261026e041c4a6907716aa04ee03880b4826f026c08e8261048e049c06d82f305ea0ba457083b301ee01b4186924c82632e948818dee82570bd4570411d81ee1e243c787c6822f1c1403640ff80b6027a06ec1d320ed003600680dc81e300344f440e9801a34fa070c00d1215037e00689f481a700344fc40d1801a27ca05bc00d13ed02d600689be816700344ff40b1801a2782046c607040d021613a803d1eb901f61c28767164d01e63e380bb10e5015e036803d003b0074017403d8f8a00f201ac019006900f601e801900ae01e404c825c80f3003402b807900fa1cdc70a89e9007a1f042d2818d08b60e6c9c48557011a161422f89970cd202c4042801904c605a4179822281630a5c09b408d9c2a16940c680190432127c075879f02d206dc14b8f2880fb00344f4803d031a006422d8225039606f40678787051e190c04c87e9011901e6006805713d200f42d2818d0032116c03e80e900f208940de83d30f0e023404cc11f185502361cd80e104ca360a03cc01900fa062c03c407d807a063422d82270446086460b81a323ca01242bf857908be033c2ab80210cd21d7c39981b70535015e00689e9007a1f042d2818d08b6015c03e82270446086440b8c1723ca20cc02480cf004206fc3b4816b016501f601e818d003201f40de84d11066)))) (q (q (ReplayFast.packedGroup 6 0xfc03480c702721fd400e40078012001c01a82f30116005c24a8483092603ac044803f00ea01b4015810701564244043844f0182032c01c876905022c9a01cc02b089e032c060852b0eae041c0f186110ca200e40318042810f1d5c01580e501ea039c3b3876f03c6194430e8d030a7a3dd427a858307e101d6083807501da021c05592b11eea2d52045c08b01760024003803f023e005c08382f3006a03b424980eb011202ac8488757011a023c70d809f08362252047c04300ca113a046c7670ede377402d408b802e041c01f8075048e047c5aa4089800e0082001c9150005021e36c8178810b1b6483a40838db209d2040c6d909b101b614e806c80ff1b64046407d8db2091203dc6d9041101e6284800280ef0e7c19040738db20702038d2c50005019e8e3800280bf1f6c0014059a60e000a02bc6d9042d013e8de8002809b225c00140418db243ba01ec6d921cd00c616a8002805b1e3c0014027866a000a006c5b12029002607b800d061e001c010804f001a002434f8f570111003607b800700121a7c00682fb00423d5c013861100be1d1401e40278bfe06f402f400d801a1c14003802100121a7c728803f023e3dd404e804e801b002400380210d3e0ba42358c29173a000460d803100190076017889323a6034a004c0070042010400e8007004200fc07b831d020e00b41858301060e0c3c4378519010213647ab82330f160bd41a180110012009c930809f008500b607b803f003a001c18e802d02f2041c036801d007e013406c9250809b0074003802108d62f0c6148b9d185a02b431880e8805b041c036813d08ba013431985271859007607b803f023e3dd40dc85b3000e008402783c9256205e4015801d08b600f41198085022a3d9c6e584f30a7a0464072802d0ed20e6c6fc810700ca0b44759402d9eea047c0dc8f5f04660c7486181070ee62c9a00ec03f023e3dd40038021009e4ac40bc802b079206e42d987c10eae0e6400e81e3005a01e40728f6711ae14f200ec03f023e0e640038021009e1f043b3872f063a001c01f811f1eea06e4010804f07924ac40bc802b020e00746e58309049e4d2200ec107000e0084027875709b203347ab811900ca0bd403e801c809f1f1c020c057007900760c6869309b21c4c03f80408027004c0a04017863a001e02780f7002e1254003803f0d86006426f801d03ba05e49588f752715007608f938a802f001c17d80472285001e00e801901ee1f1c24680070962000a003c0f70412068401f86c3073e008c23e82b7000e005c02590210629007607b806d0032007202bc73b043900fe01f815b0115011600a8102807f026c02c809b0046096404d803f0ffa03dc0ab80450fe100fe12c810701ee01b404d801900ae128c79e81b10046055c0a19043078e00fc04180fd04e204fc154805f86060bfc26c405d8ade15fc250405780ae026a02dd04f0095015e02b85fd01ee069c12c8527034206c40c680af0f8e1dbc3b087672646012c1eb8023204209c40d140578136096402b8059829a008a02bc4a301ee1ff402b907100f6008a022c6070ffa076c28e403f811e048418c400b80b20c2c01f809b0042005400585b100ba016c59580451ece1dbc3b3878d070a010421d822b01ba012a022c02100b2026c005805d1656016c022803f063a00542d881071eea047c999822b01261d5c088405b81ee01b4010860700b5002e07b87c700b20c0418e8015008a0084005805f00cd016604d802100b2054202ec0211855016604d831d007e01c402c80f700ee01140108015185601cc04f893303be07b4083863507920172039c0150042026c18e803f008a01c407b80771856021c036405d80da01cc061805d0f8d021e083811f03ce021c319807280b301640dc809e80ef16cc30080db206a149c12384ef037210ea038c021008a0c7403b4045807e03dc036831d0136008402282f700e20a6406d924c80e30084022831d01ee0bdc5c0806d002a041c9268c590ede0a44659405b8c024932022c03f063a026c0108045053201c2022c3070042005417e82fb04a200fc18e809b008a125c242807100b6044c05080910af615f48338af2812303fc02d82810c4a07a46154045804201c400a82fd05f603dc18e805d00b60112038c30702be026a022d0ef050100fe010809b00e2011401f830702bd01de00a806780ce041a038c01500420c74083803f00cf02445c0405d831a017a024c7670095010632988ac80430f0c0108041025e049c00a804901363dd40214021808204bc09380150092010c00a809b008204bc09380490e0a01745588b27021a008418680950ec607ac08f405d860204a413a848d091e0bea010c041025e049c00a804901361c145588b27021a035c01082ff079208b43e38763001614f405c8274804301040978127002a012404d8705164e043418d8cff04a60bb4166805d04ea048401086bd00cd017626292b10f8e1da4067404981360104086801504a203dc183830905fa0c14024805d023e4ddc2c38589098a09d400584d880bb043411a879b0b0e048426282748093005402080d7024e04bc04d830505fa01247ba808100ba01dc038813b16b101de7ba813b16a101c614a8b5480bb07bc0f88ead072201561cc80f08093012404d8041025e043409380d7002a015408f8f75025a) (ReplayFast.packedGroup 5 0xec303801d0015007e0178017003e00464608ddb008a005a000c0b70a9e142c00080c903ca047c59d4005800a041c01d831c800b1dbc3b480050076337464182f505123182002c2830046009c01d8769000a008404c907f000100162ab839900aa0a04002801121e20cfc58c80a50ec6018a022d1e101a500960208016804300ec04d4001800200f40108101004901061f180ec80030004037403f81da0004042403d81da0004041403b800201cc0764039815203b201bc19d01d900d691c80ec8063387c076402b8b6a03b2013c0ed00020102011c001007a03b200fcef901d90076076800120b1006e33f80ec803318cc07640178002034200ac6e301d9004e3c08779003d00367548070801302c42ad80d2800f019483f844e800300040038151007d0006076801900020024003803f0b66003400a800b061e0c74184830d020e0254055875725621b447598099082e30aa006c007007e02640048007001a3cf400c84a3051a02ac1e48081061e005c04e400d81da006417b82f3000e00fc18e810702a2004c08f801b005606e400c80010012001c05583c9249a2cac184830f001a4ccc9bb8113002f15d400b401b8002001c1e34019800e00fc361802300320a5c04c4019807e1b0c0288001000e33440038019003a147200cc03f0d86001c00c805305420adc076862f05060004180830318b231ec5eb924d19aa32cc01b8b4500f6159a00cc019060603b4000800719924934333807e8033001c28e933709363322000c76f0001004e0038c2a8003001c0008b81053e041c0038cb3004e0a4462c4001857600240768007007e009c000824700321d9c0788385009601ac0ef80ab25c20542000c03f0d8603b40138035001200c400380db01e6004c000805d094617f43498767070a012c3898c8a8003036c009803f0d86009c00080e30ece0e1400d8077063e03c2009c03f0d86009c01a801301d61d9c4c7805a802700fc361802701da00d40048031000e017425185fd0d26004c04f803b009100d601f80ef0aae091a018c5b10155009e003803f12520abc3618044800300040764017800e161c96b82f7094100060008017000e00fc36182af0062015c99d801d808e30aa00bc03f0d860abc0048007266e17f40cc807d015600cc7b34001802e0bcc00c80f100021d9c1b74001802e0954179801901e2009c3cf82f70002001c5958c5919660bac64a835f0eda1d8444a806117022f5c14885c3020e0a8c63d4019800e1d9c2b38cb2802f001c01f81510012005c176804d0155005e00384a3002a003c17d4009831a001c01a82230032011417d83030015001e0038009006a)) (q (ReplayFast.packedGroup 4 0x39c01886510d620ad2005c017080214dc29c80d3000a002405991e1111a39e400380df08ae12bc6ef80f90d620f2478e87be800f00140048006800b034c002853701620024059800b01be0034033400b81a6100429b80b1002e002405991e1001a223473c800b1bbd001600480b3002200b400a8013000a00ec011803300f2003c02f4005802e004c0024015802a00240598757002230ac033803e802b005c069800901661d5c0088013005e005405a8549009e1ac401c4015802e0044009802f0176034c8f0888f10ce00240598757002a30ac00c80670079006600b801b001202cc138811b01be08f41ec804f089e1ac43158036802b3dd4014401380121f04059401181a602c4006c1cf002d002600480d325b6005a004c017001a02d406991e1111a002400980590021003600681c30482005c069858f0f5a4b64099886e801b002400b80d30a923fdc4468db700260034008c03501bd002e358804e80030004012802e800f4ac40594005808200ba000c03b05ea000433980110029000600080f1003e1ac43b7803b07320e5c0058107003202ec0138007000a005c05a894301a5001600c800505160c62002c15b02ba010a000c02f000a1c843b7803b0ed2007402280010041011600e80050ede31641ac834f06762ff40648ca4803b) (q (ReplayFast.packedGroup 2 0x34c0058007002600bc0008757001a000c67a83cd016e02d40dc8ec4801b005c0098007001202cc017875701be034c2a3915d0d6200ac0274003802e006c06f80d3111e219c11e83d9112622f446f800901661d5c2c780bb001a1dd40a5844f0e2e371c01e814502b2000a006c017001202cc070862b01ea) (ReplayFast.packedGroup 0 0x1400480b30b62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33794 : (runProg 6 (evenMask 217) (s33794,get4 s33794 0) p33794).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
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
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h32 h40 h64 h78 h87 h88 h91 h94 h96 h112 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33794 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3418,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u45 Z634 45),(R Z5159 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1784,(R (R Z7261 u30 30) u94 94),Z1784,Z1784⟩,(R u113 Z2551 113)⟩,⟨⟨Z172,Z3716,Z172,Z172⟩,⟨(R Z986 u91 91),(R (R Z5759 u32 32) u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1972,(R (R Z7536 u30 30) u94 94),Z1972,Z1972⟩,Z2749⟩,⟨⟨Z315,(R (R Z4083 u32 32) u96 96),Z315,Z315⟩,⟨(R u88 (R u87 Z1177 87) 88),Z6332,(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,Z2200,(R u128 (R u88 Z2884 88) 128)⟩,⟨⟨Z472,(R (R Z4585 u32 32) u96 96),Z472,Z472⟩,⟨(R u27 Z1367 27),(R (R (R Z6850 u30 30) u40 40) u94 94),(R u27 Z1367 27),(R u27 Z1367 27)⟩,(R u109 Z2323 109),(R u45 Z3121 45)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3467,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z748 u16 16),(R (R (R Z5272 u32 32) u96 96) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1858 u40 40),(R (R (R Z7353 u16 16) u30 30) u94 94),(R Z1858 u40 40),(R Z1858 u40 40)⟩,(R u113 Z2605 113)⟩,⟨⟨Z189,Z3773,Z189,Z189⟩,⟨(R u88 Z1021 88),(R (R Z5778 u32 32) u96 96),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1991,(R (R Z7697 u30 30) u94 94),Z1991,Z1991⟩,Z2779⟩,⟨⟨(R u87 Z342 87),(R (R Z4213 u32 32) u96 96),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u88 (R u87 Z1231 87) 88),Z6552,(R u88 (R u87 Z1231 87) 88),(R u88 (R u87 Z1231 87) 88)⟩,(R u107 Z2226 107),Z2965⟩,⟨⟨(R Z507 u78 78),(R Z4766 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1477,(R Z6928 u16 16),Z1477,Z1477⟩,(R u109 Z2360 109),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R (R Z5433 u32 32) u96 96),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1880,(R (R Z7402 u30 30) u94 94),Z1880,Z1880⟩,(R u124 Z2662 124)⟩,⟨⟨(R u65 Z237 65),Z3831,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1042,(R (R Z6066 u30 30) u94 94),Z1042,Z1042⟩,⟨Z2046,(R (R (R Z7770 u30 30) u40 40) u94 94),Z2046,Z2046⟩,Z2819⟩,⟨⟨Z384,(R (R Z4332 u32 32) u96 96),Z384,Z384⟩,⟨Z1305,(R Z6630 u40 40),Z1305,Z1305⟩,(R u43 Z2243 43),(R u124 Z2988 124)⟩,⟨⟨(R Z559 u91 91),(R Z4913 u78 78),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1591 27),(R (R Z7044 u30 30) u94 94),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u49 Z2491 49),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3656,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z920,(R (R Z5613 u32 32) u96 96),Z920,Z920⟩,⟨(R u109 Z1925 109),(R (R Z7459 u30 30) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R u113 Z2708 113)⟩,⟨⟨Z277,Z3877,Z277,Z277⟩,⟨Z1114,(R Z6238 u16 16),Z1114,Z1114⟩,⟨(R Z2099 u112 112),(R (R Z7792 u30 30) u94 94),(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R (R (R Z2865 u24 24) u40 40) u64 64)⟩,⟨⟨Z406,(R (R Z4558 u32 32) u96 96),Z406,Z406⟩,⟨Z1341,Z6786,Z1341,Z1341⟩,(R u45 Z2307 45),(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z603,(R (R (R Z5063 u32 32) u78 78) u96 96),Z603,Z603⟩,⟨Z1754,(R Z7174 u16 16),Z1754,Z1754⟩,(R u113 Z2519 113),Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3439,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u109 Z663 109),(R Z5179 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u43 Z1804 43),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u113 Z2555 113)⟩,⟨⟨Z177,Z3739,Z177,Z177⟩,⟨Z993,(R (R (R Z5763 u32 32) u96 96) u112 112),Z993,Z993⟩,⟨Z1979,(R Z7554 u40 40),Z1979,Z1979⟩,Z2757⟩,⟨⟨(R Z326 u23 23),(R Z4148 u78 78),(R Z326 u23 23),(R Z326 u23 23)⟩,⟨(R u88 (R u87 Z1181 87) 88),Z6372,(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,Z2204,(R u49 Z2902 49)⟩,⟨⟨Z478,Z4600,Z478,Z478⟩,⟨(R u27 Z1378 27),(R (R Z6854 u30 30) u94 94),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u109 Z2327 109),(R u109 Z3141 109)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3493,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z753,Z5302,Z753,Z753⟩,⟨Z1864,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1864,Z1864⟩,Z2626⟩,⟨⟨Z193,Z3799,Z193,Z193⟩,⟨Z1025,(R (R Z5784 u32 32) u96 96),Z1025,Z1025⟩,⟨Z1995,(R (R Z7701 u30 30) u94 94),Z1995,Z1995⟩,Z2783⟩,⟨⟨(R u87 Z346 87),Z4220,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u88 Z1239 88),(R (R Z6574 u30 30) u94 94),(R u88 Z1239 88),(R u88 Z1239 88)⟩,(R u107 Z2230 107),(R Z2972 u60 60)⟩,⟨⟨(R Z511 u78 78),(R (R Z4828 u32 32) u96 96),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1509,(R (R Z6962 u30 30) u94 94),Z1509,Z1509⟩,(R u45 (R u43 Z2393 43) 45),(R u128 Z3198 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3591,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5466 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1884,(R (R Z7414 u30 30) u94 94),Z1884,Z1884⟩,(R u124 Z2668 124)⟩,⟨⟨Z249,Z3843,Z249,Z249⟩,⟨(R Z1068 u23 23),Z6074,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2078,(R (R (R Z7776 u30 30) u40 40) u94 94),Z2078,Z2078⟩,Z2827⟩,⟨⟨Z388,(R (R Z4430 u32 32) u96 96),Z388,Z388⟩,⟨Z1310,Z6724,Z1310,Z1310⟩,(R u43 Z2249 43),Z2992⟩,⟨⟨(R Z587 u16 16),(R (R Z4956 u32 32) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),(R Z7066 u16 16),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u113 Z2506 113),Z3317⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨Z924,(R (R Z5709 u32 32) u96 96),Z924,Z924⟩,⟨Z1939,Z7480,Z1939,Z1939⟩,(R u113 Z2718 113)⟩,⟨⟨Z289,Z3881,Z289,Z289⟩,⟨(R u88 Z1122 88),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u88 Z1122 88),(R u88 Z1122 88)⟩,(R u45 (R u43 Z2113 43) 45),(R u88 Z2870 88)⟩,⟨⟨(R u65 Z437 65),(R (R Z4565 u32 32) u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1348,(R (R Z6797 u30 30) u94 94),Z1348,Z1348⟩,(R u45 Z2311 45),(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z609,(R (R (R Z5117 u32 32) u78 78) u96 96),Z609,Z609⟩,⟨Z1769,(R (R Z7182 u16 16) u40 40),Z1769,Z1769⟩,(R u49 Z2523 49),Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3455,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z693 u16 16),(R (R Z5198 u32 32) u96 96),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u107 Z1827 107),(R Z7310 u16 16),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2574⟩,⟨⟨Z181,Z3760,Z181,Z181⟩,⟨Z1003,(R (R Z5768 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1983,(R (R Z7597 u30 30) u94 94),Z1983,Z1983⟩,Z2769⟩,⟨⟨Z331,(R Z4166 u78 78),Z331,Z331⟩,⟨(R u87 Z1186 87),(R Z6428 u40 40),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u43 Z2212 43),(R u113 Z2934 113)⟩,⟨⟨Z488,Z4648,Z488,Z488⟩,⟨(R u27 Z1416 27),(R (R Z6892 u30 30) u94 94),(R u27 Z1416 27),(R u27 Z1416 27)⟩,(R u45 Z2332 45),(R u109 Z3150 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z772,(R (R Z5373 u32 32) u96 96),Z772,Z772⟩,⟨Z1870,(R (R (R Z7367 u16 16) u30 30) u94 94),Z1870,Z1870⟩,Z2641⟩,⟨⟨(R u1 Z201 1),Z3818,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1029,Z5972,Z1029,Z1029⟩,⟨(R Z2020 u40 40),(R (R Z7734 u30 30) u94 94),(R Z2020 u40 40),(R Z2020 u40 40)⟩,Z2787⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z4246,(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u27 Z1267 27),(R (R Z6584 u30 30) u94 94),(R u27 Z1267 27),(R u27 Z1267 27)⟩,(R u107 Z2235 107),Z2978⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z4861 u32 32) u96 96),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R Z1515 u94 94),(R (R Z7002 u30 30) u94 94),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u109 (R u107 Z2420 107) 109),(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5471 u32 32) u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1888,(R Z7447 u40 40),Z1888,Z1888⟩,(R u124 Z2672 124)⟩,⟨⟨Z261,Z3854,Z261,Z261⟩,⟨Z1077,Z6120,Z1077,Z1077⟩,⟨Z2085,(R (R (R Z7782 u30 30) u40 40) u94 94),Z2085,Z2085⟩,(R u87 Z2831 87)⟩,⟨⟨(R u88 Z393 88),(R (R Z4514 u32 32) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1317,(R Z6764 u16 16),Z1317,Z1317⟩,(R u107 Z2272 107),(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z591 u16 16),(R (R Z5013 u32 32) u96 96),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z7128 u30 30) u94 94),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2510 113),Z3324⟩⟩,⟨⟨⟨Z158,Z3684,Z158,Z158⟩,⟨Z930,(R (R Z5713 u32 32) u96 96),Z930,Z930⟩,⟨Z1962,(R (R Z7522 u30 30) u94 94),Z1962,Z1962⟩,Z2731⟩,⟨⟨Z296,Z3885,Z296,Z296⟩,⟨Z1128,(R (R Z6270 u16 16) u40 40),Z1128,Z1128⟩,(R u109 (R u107 Z2139 107) 109),(R u128 (R u88 Z2875 88) 128)⟩,⟨⟨Z455,(R (R (R Z4570 u32 32) u96 96) u112 112),Z455,Z455⟩,⟨(R Z1356 u94 94),(R (R Z6809 u30 30) u94 94),(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u109 Z2315 109),(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨Z613,(R (R (R Z5148 u32 32) u78 78) u96 96),Z613,Z613⟩,⟨Z1773,Z7195,Z1773,Z1773⟩,(R u49 Z2527 49),Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3462,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z5268 u32 32) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1837,(R Z7316 u16 16),Z1837,Z1837⟩,(R u49 Z2588 49)⟩,⟨⟨Z185,Z3764,Z185,Z185⟩,⟨(R u88 Z1016 88),(R (R Z5773 u32 32) u96 96),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1987,(R (R Z7601 u30 30) u94 94),Z1987,Z1987⟩,Z2774⟩,⟨⟨Z335,(R Z4184 u78 78),Z335,Z335⟩,⟨(R u87 Z1193 87),(R (R Z6500 u30 30) u94 94),(R u87 Z1193 87),(R u87 Z1193 87)⟩,(R u43 Z2222 43),Z2952⟩,⟨⟨Z500,(R Z4733 u78 78),Z500,Z500⟩,⟨(R u124 Z1455 124),Z6910,(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u45 Z2336 45),(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3517,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z776,(R (R (R Z5377 u32 32) u96 96) u112 112),Z776,Z776⟩,⟨Z1876,(R (R Z7384 u16 16) u40 40),Z1876,Z1876⟩,Z2651⟩,⟨⟨(R u65 Z226 65),Z3827,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1033 88),Z6000,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨Z2029,(R (R Z7738 u30 30) u94 94),Z2029,Z2029⟩,(R Z2809 u23 23)⟩,⟨⟨(R (R (R Z379 u16 16) u24 24) u40 40),(R (R Z4276 u32 32) u96 96),(R (R (R Z379 u16 16) u24 24) u40 40),(R (R (R Z379 u16 16) u24 24) u40 40)⟩,⟨Z1290,(R (R Z6594 u30 30) u94 94),Z1290,Z1290⟩,(R u107 Z2239 107),(R u124 Z2984 124)⟩,⟨⟨(R u107 Z545 107),(R (R Z4866 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,(R (R Z7006 u30 30) u94 94),Z1572,Z1572⟩,(R (R Z2458 u16 16) u64 64),(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3637,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z894,(R (R Z5609 u32 32) u96 96),Z894,Z894⟩,⟨(R u45 Z1904 45),(R (R (R Z7455 u30 30) u40 40) u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R u49 Z2682 49)⟩,⟨⟨Z267,Z3873,Z267,Z267⟩,⟨Z1095,(R (R Z6198 u30 30) u94 94),Z1095,Z1095⟩,⟨Z2094,(R (R Z7787 u30 30) u94 94),Z2094,Z2094⟩,Z2840⟩,⟨⟨Z397,Z4548,Z397,Z397⟩,⟨Z1327,(R Z6774 u16 16),Z1327,Z1327⟩,(R u45 Z2299 45),(R u124 (R u107 Z3033 107) 124)⟩,⟨⟨Z596,(R (R Z5017 u32 32) u96 96),Z596,Z596⟩,⟨Z1731,(R (R Z7140 u30 30) u94 94),Z1731,Z1731⟩,(R u113 Z2515 113),Z3328⟩⟩,⟨⟨⟨Z162,Z3708,Z162,Z162⟩,⟨Z934,(R (R Z5754 u32 32) u96 96),Z934,Z934⟩,⟨(R Z1967 u40 40),(R (R Z7532 u30 30) u94 94),(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2743⟩,⟨⟨Z300,(R (R Z4011 u32 32) u96 96),Z300,Z300⟩,⟨Z1140,Z6296,Z1140,Z1140⟩,Z2175,(R u128 Z2880 128)⟩,⟨⟨Z465,(R (R Z4575 u32 32) u96 96),Z465,Z465⟩,⟨(R u27 Z1361 27),(R Z6842 u40 40),(R u27 Z1361 27),(R u27 Z1361 27)⟩,(R u109 Z2319 109),(R u45 Z3108 45)⟩,⟨⟨Z617,(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),Z617,Z617⟩,⟨Z1779,(R (R Z7248 u30 30) u94 94),Z1779,Z1779⟩,(R u49 Z2531 49),Z3399⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3433,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u109 Z657 109),(R Z5163 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u43 Z1789 43),(R (R Z7263 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2552 113)⟩,⟨⟨Z174,Z3719,Z174,Z174⟩,⟨Z989,(R (R Z5760 u32 32) u96 96),Z989,Z989⟩,⟨Z1973,(R (R Z7537 u30 30) u94 94),Z1973,Z1973⟩,Z2750⟩,⟨⟨Z318,(R (R Z4084 u32 32) u96 96),Z318,Z318⟩,⟨(R u88 (R u87 Z1178 87) 88),Z6364,(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,Z2201,(R u88 Z2885 88)⟩,⟨⟨Z475,(R (R Z4586 u32 32) u96 96),Z475,Z475⟩,⟨(R u27 Z1371 27),(R (R Z6851 u30 30) u94 94),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u109 Z2324 109),(R u109 Z3134 109)⟩⟩,⟨⟨⟨Z35,Z3488,Z35,Z35⟩,⟨(R Z749 u16 16),(R (R Z5273 u32 32) u96 96),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1859 u40 40),(R Z7357 u16 16),(R Z1859 u40 40),(R Z1859 u40 40)⟩,(R u113 Z2613 113)⟩,⟨⟨Z190,Z3774,Z190,Z190⟩,⟨(R u88 Z1022 88),(R (R (R Z5779 u32 32) u96 96) u112 112),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1992,(R (R Z7698 u30 30) u94 94),Z1992,Z1992⟩,Z2780⟩,⟨⟨(R u87 Z343 87),(R (R Z4214 u32 32) u96 96),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u88 (R u87 Z1233 87) 88),Z6560,(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,(R u107 Z2227 107),(R Z2968 u60 60)⟩,⟨⟨(R Z508 u78 78),(R (R Z4774 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1489 u30 30),(R (R Z6937 u30 30) u94 94),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2361 109),(R u128 Z3185 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R (R Z5454 u32 32) u96 96),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨Z1881,(R Z7405 u40 40),Z1881,Z1881⟩,(R u124 Z2663 124)⟩,⟨⟨(R u65 Z239 65),Z3833,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1063 u23 23),(R (R Z6068 u30 30) u94 94),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2047,(R (R Z7771 u30 30) u94 94),Z2047,Z2047⟩,(R u87 Z2820 87)⟩,⟨⟨(R u88 Z385 88),Z4340,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R Z1306 u91 91),(R Z6658 u40 40),(R Z1306 u91 91),(R Z1306 u91 91)⟩,(R u43 Z2244 43),Z2989⟩,⟨⟨Z565,(R Z4917 u78 78),Z565,Z565⟩,⟨(R u87 Z1612 87),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u87 Z1612 87),(R u87 Z1612 87)⟩,(R u49 Z2495 49),(R u128 (R u124 Z3295 124) 128)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3660,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z921,(R (R Z5615 u32 32) u96 96),Z921,Z921⟩,⟨(R u109 Z1930 109),(R Z7474 u40 40),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R u113 Z2712 113)⟩,⟨⟨Z283,Z3878,Z283,Z283⟩,⟨(R (R Z1117 u24 24) u30 30),(R Z6240 u16 16),(R (R Z1117 u24 24) u30 30),(R (R Z1117 u24 24) u30 30)⟩,⟨(R Z2100 u112 112),Z7828,(R Z2100 u112 112),(R Z2100 u112 112)⟩,(R (R (R Z2866 u24 24) u40 40) u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R Z4559 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1342,Z6788,Z1342,Z1342⟩,(R u45 Z2308 45),(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z604,(R (R (R Z5078 u32 32) u78 78) u96 96),Z604,Z604⟩,⟨Z1755,(R Z7177 u16 16),Z1755,Z1755⟩,(R u113 Z2520 113),Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3451,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 Z664 109),(R Z5181 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u107 Z1815 107),(R (R Z7301 u16 16) u40 40),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2556 113)⟩,⟨⟨Z178,Z3756,Z178,Z178⟩,⟨Z997,(R (R Z5764 u32 32) u96 96),Z997,Z997⟩,⟨Z1980,Z7558,Z1980,Z1980⟩,Z2763⟩,⟨⟨Z328,(R (R (R Z4150 u32 32) u78 78) u96 96),Z328,Z328⟩,⟨(R u88 (R u87 Z1182 87) 88),Z6384,(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,Z2205,Z2916⟩,⟨⟨Z481,Z4616,Z481,Z481⟩,⟨(R u27 Z1384 27),Z6858,(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u109 Z2328 109),(R u109 Z3143 109)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z755,(R (R Z5317 u32 32) u96 96),Z755,Z755⟩,⟨Z1866,(R (R (R (R Z7364 u16 16) u30 30) u40 40) u94 94),Z1866,Z1866⟩,Z2628⟩,⟨⟨Z194,Z3800,Z194,Z194⟩,⟨(R u88 Z1026 88),(R (R Z5785 u32 32) u96 96),(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨Z1996,(R (R Z7702 u30 30) u94 94),Z1996,Z1996⟩,Z2784⟩,⟨⟨Z348,Z4224,Z348,Z348⟩,⟨(R (R u88 Z1253 88) u96 96),(R (R (R Z6578 u30 30) u40 40) u94 94),(R (R u88 Z1253 88) u96 96),(R (R u88 Z1253 88) u96 96)⟩,(R u107 Z2232 107),(R u124 Z2973 124)⟩,⟨⟨Z512,(R (R Z4849 u32 32) u96 96),Z512,Z512⟩,⟨Z1510,(R (R Z6983 u30 30) u94 94),Z1510,Z1510⟩,(R u45 (R u43 Z2394 43) 45),(R Z3209 u94 94)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5467 u32 32) u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1885,(R (R Z7435 u30 30) u94 94),Z1885,Z1885⟩,(R u124 Z2669 124)⟩,⟨⟨Z250,Z3845,Z250,Z250⟩,⟨(R u87 Z1070 87),(R Z6078 u40 40),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z2079,(R (R Z7777 u30 30) u94 94),Z2079,Z2079⟩,(R u87 Z2828 87)⟩,⟨⟨(R u88 Z389 88),(R (R Z4431 u32 32) u96 96),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1311,(R (R Z6739 u30 30) u94 94),Z1311,Z1311⟩,(R u43 Z2251 43),Z2997⟩,⟨⟨(R Z588 u16 16),(R (R Z4981 u32 32) u96 96),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1621 u91 91) u96 96),(R (R Z7073 u30 30) u94 94),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,(R u113 Z2507 113),Z3319⟩⟩,⟨⟨⟨Z149,Z3677,Z149,Z149⟩,⟨Z926,(R (R Z5710 u32 32) u96 96),Z926,Z926⟩,⟨Z1943,(R (R Z7492 u30 30) u94 94),Z1943,Z1943⟩,(R u113 Z2719 113)⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨(R u88 Z1124 88),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u88 Z1124 88),(R u88 Z1124 88)⟩,(R u45 (R u43 Z2114 43) 45),Z2872⟩,⟨⟨(R u65 Z440 65),(R (R Z4566 u32 32) u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1353,Z6801,Z1353,Z1353⟩,(R u45 Z2312 45),(R u124 Z3093 124)⟩,⟨⟨Z610,(R Z5123 u78 78),Z610,Z610⟩,⟨Z1770,(R Z7184 u16 16),Z1770,Z1770⟩,(R u49 Z2524 49),Z3375⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3456,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z5212 u32 32) u96 96),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u107 Z1828 107),(R (R (R Z7311 u16 16) u30 30) u94 94),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2576 49)⟩,⟨⟨Z182,Z3761,Z182,Z182⟩,⟨Z1004,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1004,Z1004⟩,⟨Z1984,(R (R Z7598 u30 30) u94 94),Z1984,Z1984⟩,Z2770⟩,⟨⟨(R u87 Z332 87),(R Z4168 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1189 87),Z6440,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u43 Z2213 43),(R u113 Z2937 113)⟩,⟨⟨Z489,(R Z4676 u112 112),Z489,Z489⟩,⟨(R u27 Z1421 27),Z6897,(R u27 Z1421 27),(R u27 Z1421 27)⟩,(R u45 Z2333 45),(R u109 Z3151 109)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3501,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z773,(R (R Z5374 u32 32) u96 96),Z773,Z773⟩,⟨Z1873,(R (R (R Z7368 u16 16) u30 30) u94 94),Z1873,Z1873⟩,Z2647⟩,⟨⟨(R u1 Z206 1),Z3823,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1030,Z5976,Z1030,Z1030⟩,⟨(R Z2021 u40 40),(R (R (R Z7735 u30 30) u40 40) u94 94),(R Z2021 u40 40),(R Z2021 u40 40)⟩,Z2795⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z4248,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1273,(R (R Z6586 u30 30) u94 94),Z1273,Z1273⟩,(R u107 Z2236 107),Z2979⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4862 u32 32) u96 96),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R Z1516 u94 94),(R (R (R Z7003 u30 30) u40 40) u94 94),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 (R u107 Z2421 107) 109),(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5472 u32 32) u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1889,Z7448,Z1889,Z1889⟩,Z2673⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,⟨(R u87 Z1082 87),(R (R Z6134 u30 30) u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z2087,(R (R (R Z7783 u30 30) u40 40) u94 94),Z2087,Z2087⟩,(R u87 Z2832 87)⟩,⟨⟨Z394,(R (R Z4516 u32 32) u96 96),Z394,Z394⟩,⟨Z1321,(R Z6765 u16 16),Z1321,Z1321⟩,(R u124 (R u107 Z2276 107) 124),(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨Z592,(R (R Z5014 u32 32) u96 96),Z592,Z592⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z7137 u30 30) u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2511 113),Z3325⟩⟩,⟨⟨⟨Z159,Z3686,Z159,Z159⟩,⟨Z931,(R (R Z5715 u32 32) u96 96),Z931,Z931⟩,⟨(R Z1964 u40 40),(R Z7525 u40 40),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2734⟩,⟨⟨(R Z297 u78 78),(R (R Z3934 u32 32) u96 96),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u88 Z1133 88),(R (R Z6272 u16 16) u40 40),(R u88 Z1133 88),(R u88 Z1133 88)⟩,(R u109 (R u107 Z2140 107) 109),(R u128 Z2877 128)⟩,⟨⟨Z459,(R (R (R Z4572 u32 32) u96 96) u112 112),Z459,Z459⟩,⟨Z1357,(R (R Z6830 u30 30) u94 94),Z1357,Z1357⟩,(R u109 Z2316 109),(R u124 Z3098 124)⟩,⟨⟨Z614,(R (R (R Z5149 u32 32) u78 78) u96 96),Z614,Z614⟩,⟨Z1774,(R (R Z7206 u30 30) u94 94),Z1774,Z1774⟩,(R u49 Z2528 49),Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3463,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z724,(R (R Z5269 u32 32) u96 96),Z724,Z724⟩,⟨Z1840,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1840,Z1840⟩,(R u113 Z2602 113)⟩,⟨⟨Z186,Z3765,Z186,Z186⟩,⟨Z1017,(R (R (R Z5774 u32 32) u96 96) u112 112),Z1017,Z1017⟩,⟨Z1988,(R (R Z7602 u30 30) u94 94),Z1988,Z1988⟩,Z2776⟩,⟨⟨(R u87 Z336 87),(R Z4188 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1200 87),(R (R Z6533 u30 30) u94 94),(R u87 Z1200 87),(R u87 Z1200 87)⟩,(R u43 Z2223 43),Z2953⟩,⟨⟨Z501,(R (R Z4741 u32 32) u96 96),Z501,Z501⟩,⟨(R u124 Z1459 124),(R Z6917 u16 16),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u45 Z2337 45),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3519,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z808,(R (R Z5378 u32 32) u96 96),Z808,Z808⟩,⟨Z1877,(R (R Z7386 u16 16) u40 40),Z1877,Z1877⟩,(R Z2652 u60 60)⟩,⟨⟨(R u65 Z227 65),Z3828,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1034 88),Z6012,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2041,(R (R Z7739 u30 30) u94 94),Z2041,Z2041⟩,(R Z2810 u23 23)⟩,⟨⟨Z380,(R (R Z4329 u32 32) u96 96),Z380,Z380⟩,⟨(R Z1301 u91 91),(R (R Z6596 u30 30) u94 94),(R Z1301 u91 91),(R Z1301 u91 91)⟩,(R u107 Z2240 107),(R u124 Z2985 124)⟩,⟨⟨(R u107 Z547 107),(R (R Z4867 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1584 27),(R (R Z7007 u30 30) u94 94),(R u27 Z1584 27),(R u27 Z1584 27)⟩,(R (R (R Z2459 u16 16) u40 40) u64 64),(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3639,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z905,(R (R Z5610 u32 32) u96 96),Z905,Z905⟩,⟨(R u45 Z1905 45),(R (R Z7456 u30 30) u94 94),(R u45 Z1905 45),(R u45 Z1905 45)⟩,(R u49 Z2687 49)⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨Z1101,(R (R Z6200 u30 30) u94 94),Z1101,Z1101⟩,⟨(R Z2096 u112 112),(R (R Z7788 u30 30) u94 94),(R Z2096 u112 112),(R Z2096 u112 112)⟩,Z2841⟩,⟨⟨(R u88 Z398 88),(R (R Z4554 u32 32) u96 96),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1335,(R Z6775 u16 16),Z1335,Z1335⟩,(R u45 Z2300 45),(R u107 Z3037 107)⟩,⟨⟨Z597,(R (R Z5019 u32 32) u96 96),Z597,Z597⟩,⟨Z1742,(R (R Z7141 u30 30) u94 94),Z1742,Z1742⟩,(R u113 Z2516 113),Z3337⟩⟩,⟨⟨⟨Z163,Z3710,Z163,Z163⟩,⟨(R Z959 u23 23),(R (R Z5755 u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1968,(R (R (R Z7533 u30 30) u40 40) u94 94),Z1968,Z1968⟩,Z2745⟩,⟨⟨Z302,(R (R Z4012 u32 32) u96 96),Z302,Z302⟩,⟨(R Z1146 u94 94),Z6312,(R Z1146 u94 94),(R Z1146 u94 94)⟩,Z2176,(R u128 (R u88 Z2881 88) 128)⟩,⟨⟨Z466,(R (R Z4576 u32 32) u96 96),Z466,Z466⟩,⟨(R u27 Z1362 27),Z6843,(R u27 Z1362 27),(R u27 Z1362 27)⟩,(R u109 Z2320 109),(R u45 Z3111 45)⟩,⟨⟨Z618,(R (R (R Z5153 u32 32) u78 78) u96 96),Z618,Z618⟩,⟨Z1780,(R (R Z7258 u30 30) u94 94),Z1780,Z1780⟩,(R u49 Z2532 49),Z3410⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3434,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u109 Z659 109),(R Z5166 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u43 Z1801 43),(R Z7293 u16 16),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2553 113)⟩,⟨⟨Z175,Z3733,Z175,Z175⟩,⟨Z991,(R (R Z5761 u32 32) u96 96),Z991,Z991⟩,⟨Z1975,(R Z7552 u40 40),Z1975,Z1975⟩,Z2751⟩,⟨⟨(R Z321 u23 23),Z4116,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z6366 u30 30) u94 94),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,Z2202,(R u128 (R u88 Z2886 88) 128)⟩,⟨⟨Z476,(R (R Z4587 u32 32) u96 96),Z476,Z476⟩,⟨(R u27 Z1372 27),(R (R Z6852 u30 30) u94 94),(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u109 Z2325 109),(R u109 Z3137 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3489,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z751,(R (R Z5275 u32 32) u96 96),Z751,Z751⟩,⟨(R Z1862 u40 40),(R Z7358 u16 16),(R Z1862 u40 40),(R Z1862 u40 40)⟩,(R u113 Z2616 113)⟩,⟨⟨Z191,Z3793,Z191,Z191⟩,⟨Z1023,(R (R (R Z5781 u32 32) u96 96) u112 112),Z1023,Z1023⟩,⟨Z1993,(R (R (R Z7699 u30 30) u40 40) u94 94),Z1993,Z1993⟩,Z2781⟩,⟨⟨Z344,(R (R Z4215 u32 32) u96 96),Z344,Z344⟩,⟨(R u88 (R u87 Z1234 87) 88),(R (R Z6570 u30 30) u94 94),(R u88 (R u87 Z1234 87) 88),(R u88 (R u87 Z1234 87) 88)⟩,(R u107 Z2228 107),(R Z2970 u60 60)⟩,⟨⟨Z509,(R (R Z4789 u32 32) u96 96),Z509,Z509⟩,⟨(R Z1490 u30 30),Z6939,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2363 109),(R u128 Z3186 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z828 u96 96) u112 112),(R (R Z5464 u32 32) u96 96),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨Z1882,Z7406,Z1882,Z1882⟩,Z2664⟩,⟨⟨Z244,Z3837,Z244,Z244⟩,⟨(R Z1064 u23 23),Z6070,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2048,(R (R Z7772 u30 30) u94 94),Z2048,Z2048⟩,(R u87 Z2822 87)⟩,⟨⟨Z386,Z4356,Z386,Z386⟩,⟨Z1307,(R Z6664 u40 40),Z1307,Z1307⟩,(R u43 Z2246 43),Z2990⟩,⟨⟨Z579,(R (R Z4927 u32 32) u96 96),Z579,Z579⟩,⟨(R u87 Z1613 87),(R Z7061 u16 16),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2496 49),(R u128 (R u124 Z3301 124) 128)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3671,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z922,(R (R Z5616 u32 32) u96 96),Z922,Z922⟩,⟨(R u109 Z1931 109),(R Z7475 u40 40),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R u113 Z2713 113)⟩,⟨⟨Z285,Z3879,Z285,Z285⟩,⟨(R Z1118 u24 24),(R Z6244 u16 16),(R Z1118 u24 24),(R Z1118 u24 24)⟩,(R Z2101 u112 112),Z2867⟩,⟨⟨Z429,(R (R Z4560 u32 32) u96 96),Z429,Z429⟩,⟨Z1343,Z6790,Z1343,Z1343⟩,(R u45 Z2309 45),(R u124 Z3087 124)⟩,⟨⟨Z605,(R Z5082 u78 78),Z605,Z605⟩,⟨Z1756,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1756,Z1756⟩,(R u113 Z2521 113),Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3452,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z665 u78 78),(R Z5188 u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u107 Z1818 107),(R Z7302 u16 16),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2557 113)⟩,⟨⟨Z179,Z3758,Z179,Z179⟩,⟨Z998,(R (R Z5766 u32 32) u96 96),Z998,Z998⟩,⟨Z1981,(R (R Z7579 u30 30) u94 94),Z1981,Z1981⟩,Z2764⟩,⟨⟨(R u87 Z329 87),(R (R (R Z4152 u32 32) u78 78) u96 96),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z6414 u30 30) u94 94),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,Z2206,(R u113 Z2924 113)⟩,⟨⟨Z483,Z4636,Z483,Z483⟩,⟨Z1413,(R Z6869 u40 40),Z1413,Z1413⟩,(R u45 Z2330 45),(R u109 Z3145 109)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z756,(R (R Z5342 u32 32) u96 96),Z756,Z756⟩,⟨Z1867,(R (R (R Z7365 u16 16) u30 30) u94 94),Z1867,Z1867⟩,Z2638⟩,⟨⟨(R u1 Z195 1),Z3810,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1027 88),(R (R Z5788 u32 32) u96 96),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R Z2017 u40 40),(R (R Z7703 u30 30) u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,Z2785⟩,⟨⟨Z353,Z4232,Z353,Z353⟩,⟨Z1254,(R (R (R Z6580 u30 30) u40 40) u94 94),Z1254,Z1254⟩,(R u107 Z2233 107),(R u124 Z2975 124)⟩,⟨⟨(R u43 Z519 43),(R (R Z4859 u32 32) u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1513 u94 94),(R (R Z6992 u30 30) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3211⟩⟩,⟨⟨⟨Z87,Z3596,Z87,Z87⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5468 u32 32) u96 96) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1886,Z7439,Z1886,Z1886⟩,Z2670⟩,⟨⟨Z256,Z3847,Z256,Z256⟩,⟨(R u87 Z1071 87),Z6086,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2081,(R (R Z7778 u30 30) u94 94),Z2081,Z2081⟩,(R u87 Z2829 87)⟩,⟨⟨(R u88 Z391 88),(R (R Z4432 u32 32) u96 96),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1315,(R Z6748 u16 16),Z1315,Z1315⟩,(R u107 Z2270 107),Z2999⟩,⟨⟨Z589,(R (R Z5002 u32 32) u96 96),Z589,Z589⟩,⟨Z1678,(R (R Z7086 u30 30) u94 94),Z1678,Z1678⟩,(R u113 Z2508 113),Z3321⟩⟩,⟨⟨⟨Z150,Z3680,Z150,Z150⟩,⟨Z927,(R (R Z5711 u32 32) u96 96),Z927,Z927⟩,⟨Z1950,(R (R Z7513 u30 30) u94 94),Z1950,Z1950⟩,(R u113 Z2725 113)⟩,⟨⟨(R Z294 u78 78),Z3883,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u88 Z1125 88),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u88 Z1125 88),(R u88 Z1125 88)⟩,(R u45 (R u43 Z2115 43) 45),(R u88 Z2873 88)⟩,⟨⟨(R u65 Z446 65),(R (R Z4567 u32 32) u96 96),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1354 u94 94),Z6802,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u109 Z2313 109),(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨Z611,(R (R (R Z5138 u32 32) u78 78) u96 96),Z611,Z611⟩,⟨Z1771,(R Z7185 u16 16),Z1771,Z1771⟩,(R u49 Z2525 49),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3458,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z5237 u32 32) u96 96),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u107 Z1830 107),(R (R Z7314 u16 16) u40 40),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u49 Z2579 49)⟩,⟨⟨Z183,Z3762,Z183,Z183⟩,⟨Z1005,(R (R Z5770 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1985,(R (R (R Z7599 u30 30) u40 40) u94 94),Z1985,Z1985⟩,Z2772⟩,⟨⟨Z333,(R (R Z4172 u78 78) u112 112),Z333,Z333⟩,⟨(R u87 Z1190 87),(R (R Z6497 u30 30) u94 94),(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u43 Z2214 43),Z2942⟩,⟨⟨Z495,(R Z4704 u112 112),Z495,Z495⟩,⟨Z1453,Z6902,Z1453,Z1453⟩,(R u45 Z2334 45),Z3158⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3505,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z774,(R (R Z5375 u32 32) u96 96),Z774,Z774⟩,⟨Z1874,(R Z7379 u16 16),Z1874,Z1874⟩,(R Z2649 u60 60)⟩,⟨⟨(R u65 Z221 65),Z3825,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,(R (R Z5994 u30 30) u94 94),Z1031,Z1031⟩,⟨Z2023,(R (R Z7736 u30 30) u94 94),Z2023,Z2023⟩,Z2801⟩,⟨⟨(R (R (R Z377 u16 16) u24 24) u40 40),Z4252,(R (R (R Z377 u16 16) u24 24) u40 40),(R (R (R Z377 u16 16) u24 24) u40 40)⟩,⟨Z1286,(R (R Z6588 u30 30) u94 94),Z1286,Z1286⟩,(R u107 Z2237 107),Z2982⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R Z1517 u94 94),(R (R Z7004 u30 30) u94 94),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R (R Z2456 u40 40) u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3633,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5598 u32 32) u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1890,(R (R Z7453 u30 30) u94 94),Z1890,Z1890⟩,(R u124 Z2674 124)⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨(R u87 Z1083 87),(R Z6170 u16 16),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z2088,(R (R (R Z7784 u30 30) u40 40) u94 94),Z2088,Z2088⟩,(R u87 Z2833 87)⟩,⟨⟨(R u88 Z395 88),Z4524,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1322,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1322,Z1322⟩,(R u107 Z2277 107),(R u124 (R u107 Z3028 107) 124)⟩,⟨⟨Z593,(R (R Z5015 u32 32) u96 96),Z593,Z593⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7138 u30 30) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u113 Z2512 113),Z3326⟩⟩,⟨⟨⟨Z160,Z3688,Z160,Z160⟩,⟨Z932,(R (R Z5716 u32 32) u96 96),Z932,Z932⟩,⟨(R Z1965 u40 40),Z7526,(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2736⟩,⟨⟨(R Z298 u78 78),(R (R Z4009 u32 32) u96 96),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u88 Z1134 88),(R Z6274 u16 16),(R u88 Z1134 88),(R u88 Z1134 88)⟩,(R u109 (R u107 Z2141 107) 109),Z2878⟩,⟨⟨Z460,(R (R Z4573 u32 32) u96 96),Z460,Z460⟩,⟨(R Z1358 u94 94),Z6834,(R Z1358 u94 94),(R Z1358 u94 94)⟩,(R u109 Z2317 109),(R u124 Z3102 124)⟩,⟨⟨Z615,(R (R (R Z5150 u32 32) u78 78) u96 96),Z615,Z615⟩,⟨Z1775,(R (R Z7218 u30 30) u94 94),Z1775,Z1775⟩,(R u49 Z2529 49),Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3464,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z746 u16 16),(R (R Z5270 u32 32) u96 96),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1841,(R (R (R Z7344 u16 16) u30 30) u94 94),Z1841,Z1841⟩,(R u113 Z2603 113)⟩,⟨⟨Z187,Z3767,Z187,Z187⟩,⟨Z1018,(R (R Z5775 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1989,(R (R Z7603 u30 30) u94 94),Z1989,Z1989⟩,Z2777⟩,⟨⟨(R u87 Z340 87),Z4196,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u88 (R u87 Z1228 87) 88),(R (R Z6534 u30 30) u94 94),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,(R u43 Z2224 43),Z2963⟩,⟨⟨Z505,Z4743,Z505,Z505⟩,⟨(R (R Z1460 u91 91) u96 96),(R (R (R Z6923 u16 16) u30 30) u94 94),(R (R Z1460 u91 91) u96 96),(R (R Z1460 u91 91) u96 96)⟩,(R u45 Z2338 45),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3521,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z824 u78 78) u96 96),(R (R Z5380 u32 32) u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1878,(R Z7388 u16 16),Z1878,Z1878⟩,(R Z2653 u60 60)⟩,⟨⟨(R u65 Z231 65),Z3829,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1035,Z6034,Z1035,Z1035⟩,⟨Z2043,(R Z7754 u40 40),Z2043,Z2043⟩,Z2816⟩,⟨⟨(R u88 Z382 88),(R (R Z4330 u32 32) u96 96),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1302 u91 91),Z6610,(R Z1302 u91 91),(R Z1302 u91 91)⟩,(R u107 Z2241 107),(R u124 Z2986 124)⟩,⟨⟨(R u107 Z551 107),Z4881,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1585 27),(R Z7024 u40 40),(R u27 Z1585 27),(R u27 Z1585 27)⟩,(R (R (R Z2460 u16 16) u40 40) u64 64),(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3641,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z906,(R (R Z5611 u32 32) u96 96),Z906,Z906⟩,⟨(R u109 Z1918 109),(R (R Z7457 u30 30) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u49 Z2688 49)⟩,⟨⟨Z272,Z3875,Z272,Z272⟩,⟨Z1102,Z6206,Z1102,Z1102⟩,⟨(R Z2097 u112 112),(R (R Z7789 u30 30) u94 94),(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u88 Z399 88),(R (R Z4556 u32 32) u96 96),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨Z1336,Z6782,Z1336,Z1336⟩,(R u45 Z2301 45),(R u107 Z3042 107)⟩,⟨⟨Z599,(R (R Z5020 u32 32) u96 96),Z599,Z599⟩,⟨Z1745,(R Z7159 u40 40),Z1745,Z1745⟩,(R u113 Z2517 113),Z3339⟩⟩,⟨⟨⟨Z164,Z3713,Z164,Z164⟩,⟨(R u87 Z968 87),(R (R (R Z5756 u32 32) u96 96) u112 112),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1969 u40 40),(R (R Z7534 u30 30) u94 94),(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2747⟩,⟨⟨Z305,(R (R Z4081 u32 32) u96 96),Z305,Z305⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z6314 u30 30) u94 94),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,Z2177,(R u88 Z2882 88)⟩,⟨⟨Z470,(R (R Z4582 u32 32) u96 96),Z470,Z470⟩,⟨(R u27 Z1364 27),(R (R Z6848 u30 30) u94 94),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u109 Z2321 109),(R u45 Z3113 45)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1781,(R (R (R Z7259 u30 30) u40 40) u94 94),Z1781,Z1781⟩,(R u113 Z2549 113),Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3436,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u109 Z660 109),(R Z5170 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u43 Z1802 43),(R Z7297 u16 16),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2554 113)⟩,⟨⟨Z176,Z3735,Z176,Z176⟩,⟨Z992,(R (R Z5762 u32 32) u96 96),Z992,Z992⟩,⟨Z1976,(R Z7553 u40 40),Z1976,Z1976⟩,Z2754⟩,⟨⟨(R Z323 u23 23),(R Z4124 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z6368 u30 30) u94 94),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,Z2203,Z2893⟩,⟨⟨Z477,(R (R Z4588 u32 32) u96 96),Z477,Z477⟩,⟨(R u27 Z1373 27),(R (R Z6853 u30 30) u94 94),(R u27 Z1373 27),(R u27 Z1373 27)⟩,(R u109 Z2326 109),(R u109 Z3139 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3491,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z752,(R (R Z5276 u32 32) u96 96),Z752,Z752⟩,⟨(R Z1863 u40 40),(R (R (R Z7362 u16 16) u30 30) u94 94),(R Z1863 u40 40),(R Z1863 u40 40)⟩,(R u113 Z2617 113)⟩,⟨⟨Z192,Z3794,Z192,Z192⟩,⟨Z1024,(R (R (R Z5782 u32 32) u96 96) u112 112),Z1024,Z1024⟩,⟨Z1994,(R (R Z7700 u30 30) u94 94),Z1994,Z1994⟩,Z2782⟩,⟨⟨(R u87 Z345 87),(R (R Z4216 u32 32) u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u88 (R u87 Z1237 87) 88),(R (R Z6572 u30 30) u94 94),(R u88 (R u87 Z1237 87) 88),(R u88 (R u87 Z1237 87) 88)⟩,(R u107 Z2229 107),Z2971⟩,⟨⟨(R Z510 u78 78),(R (R Z4803 u32 32) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1491 u30 30),(R (R Z6950 u30 30) u94 94),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 (R u43 Z2383 43) 45),(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3589,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z5465 u32 32) u96 96),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨Z1883,Z7408,Z1883,Z1883⟩,(R u124 Z2665 124)⟩,⟨⟨Z247,Z3842,Z247,Z247⟩,⟨(R Z1065 u23 23),Z6072,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2076,(R (R Z7773 u30 30) u94 94),Z2076,Z2076⟩,(R u87 Z2823 87)⟩,⟨⟨(R u88 Z387 88),(R (R Z4429 u32 32) u96 96),(R u88 Z387 88),(R u88 Z387 88)⟩,⟨Z1309,(R (R Z6722 u30 30) u94 94),Z1309,Z1309⟩,(R u43 Z2247 43),Z2991⟩,⟨⟨(R Z586 u16 16),(R (R Z4942 u32 32) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1614,(R (R Z7062 u16 16) u40 40),Z1614,Z1614⟩,(R u49 Z2505 49),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨Z923,(R (R Z5708 u32 32) u96 96),Z923,Z923⟩,⟨(R u109 Z1936 109),(R Z7476 u40 40),(R u109 Z1936 109),(R u109 Z1936 109)⟩,(R u113 Z2714 113)⟩,⟨⟨Z286,Z3880,Z286,Z286⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z6256 u16 16),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R u45 (R u43 Z2103 43) 45),Z2869⟩,⟨⟨(R u65 Z434 65),(R (R Z4564 u32 32) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,Z6795,Z1347,Z1347⟩,(R u45 Z2310 45),(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z608,(R (R (R Z5092 u32 32) u78 78) u96 96),Z608,Z608⟩,⟨Z1768,(R Z7180 u16 16),Z1768,Z1768⟩,Z2522,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3454,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z692 u16 16) u30 30),(R Z5189 u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u107 Z1819 107),(R Z7303 u16 16),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2558 113)⟩,⟨⟨Z180,Z3759,Z180,Z180⟩,⟨Z999,(R (R Z5767 u32 32) u96 96),Z999,Z999⟩,⟨Z1982,(R (R Z7588 u30 30) u94 94),Z1982,Z1982⟩,Z2768⟩,⟨⟨Z330,(R Z4156 u78 78),Z330,Z330⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z6416 u30 30) u94 94),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,(R u43 Z2210 43),(R u113 Z2928 113)⟩,⟨⟨Z485,Z4644,Z485,Z485⟩,⟨(R u27 Z1415 27),Z6875,(R u27 Z1415 27),(R u27 Z1415 27)⟩,(R u45 Z2331 45),(R u109 Z3147 109)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z762,(R (R Z5363 u32 32) u96 96),Z762,Z762⟩,⟨Z1869,(R (R (R Z7366 u16 16) u30 30) u94 94),Z1869,Z1869⟩,Z2640⟩,⟨⟨(R u1 Z200 1),Z3813,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1028 88),Z5862,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z2018 u40 40),(R (R Z7733 u30 30) u94 94),(R Z2018 u40 40),(R Z2018 u40 40)⟩,Z2786⟩,⟨⟨Z354,Z4240,Z354,Z354⟩,⟨(R u27 Z1255 27),(R (R Z6582 u30 30) u94 94),(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u107 Z2234 107),(R u124 Z2976 124)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4860 u32 32) u96 96),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R Z1514 u94 94),(R (R Z7001 u30 30) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u109 (R u107 Z2419 107) 109),(R Z3232 u64 64)⟩⟩,⟨⟨⟨Z88,Z3613,Z88,Z88⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5469 u32 32) u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1887,(R (R Z7444 u30 30) u94 94),Z1887,Z1887⟩,(R u124 Z2671 124)⟩,⟨⟨Z258,Z3848,Z258,Z258⟩,⟨Z1076,(R Z6108 u16 16),Z1076,Z1076⟩,⟨Z2082,(R (R Z7779 u30 30) u94 94),Z2082,Z2082⟩,Z2830⟩,⟨⟨Z392,(R (R Z4513 u32 32) u96 96),Z392,Z392⟩,⟨Z1316,(R (R Z6755 u30 30) u94 94),Z1316,Z1316⟩,(R u124 (R u107 Z2271 107) 124),(R u43 (R u27 Z3015 27) 43)⟩,⟨⟨(R Z590 u16 16),(R (R Z5012 u32 32) u96 96),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7098 u30 30) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2509 113),Z3322⟩⟩,⟨⟨⟨Z151,Z3682,Z151,Z151⟩,⟨Z929,(R (R (R Z5712 u32 32) u96 96) u112 112),Z929,Z929⟩,⟨Z1953,Z7517,Z1953,Z1953⟩,(R u113 Z2726 113)⟩,⟨⟨(R Z295 u78 78),Z3884,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1127,(R Z6266 u16 16),Z1127,Z1127⟩,(R u109 (R u107 Z2129 107) 109),(R u128 Z2874 128)⟩,⟨⟨(R u65 Z449 65),(R (R Z4568 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1355 u94 94),Z6803,(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u109 Z2314 109),(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨Z612,(R Z5142 u78 78),Z612,Z612⟩,⟨Z1772,(R (R Z7193 u30 30) u94 94),Z1772,Z1772⟩,(R u49 Z2526 49),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3460,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z696 u30 30),(R (R Z5258 u32 32) u96 96),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1833,(R Z7315 u16 16),Z1833,Z1833⟩,(R u49 Z2587 49)⟩,⟨⟨Z184,Z3763,Z184,Z184⟩,⟨Z1009,(R (R Z5772 u32 32) u96 96),Z1009,Z1009⟩,⟨Z1986,(R (R Z7600 u30 30) u94 94),Z1986,Z1986⟩,Z2773⟩,⟨⟨(R u87 Z334 87),(R Z4176 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1192 87),(R (R Z6498 u30 30) u94 94),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u43 Z2216 43),Z2946⟩,⟨⟨Z499,Z4716,Z499,Z499⟩,⟨(R u124 Z1454 124),(R (R Z6908 u30 30) u94 94),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R u45 Z2335 45),Z3163⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3506,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z775,(R (R Z5376 u32 32) u96 96),Z775,Z775⟩,⟨Z1875,(R (R Z7383 u16 16) u40 40),Z1875,Z1875⟩,(R Z2650 u60 60)⟩,⟨⟨(R u65 Z225 65),Z3826,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 Z1032 88),(R (R Z5996 u30 30) u94 94),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z2028,(R (R Z7737 u30 30) u94 94),Z2028,Z2028⟩,Z2804⟩,⟨⟨(R (R (R Z378 u16 16) u24 24) u40 40),(R (R Z4274 u32 32) u96 96),(R (R (R Z378 u16 16) u24 24) u40 40),(R (R (R Z378 u16 16) u24 24) u40 40)⟩,⟨Z1287,(R (R Z6590 u30 30) u94 94),Z1287,Z1287⟩,(R u107 Z2238 107),(R u124 Z2983 124)⟩,⟨⟨(R u107 Z542 107),(R (R Z4864 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1518,(R (R Z7005 u30 30) u94 94),Z1518,Z1518⟩,(R (R Z2457 u16 16) u40 40),(R u128 Z3238 128)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3635,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z883,(R (R Z5608 u32 32) u96 96),Z883,Z883⟩,⟨(R u45 Z1892 45),(R (R Z7454 u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2677⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨Z1093,(R Z6172 u16 16),Z1093,Z1093⟩,⟨Z2091,(R (R (R Z7785 u30 30) u40 40) u94 94),Z2091,Z2091⟩,Z2834⟩,⟨⟨(R u88 Z396 88),Z4540,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1323,(R (R Z6773 u16 16) u40 40),Z1323,Z1323⟩,(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z3031 107) 124)⟩,⟨⟨Z594,(R (R (R Z5016 u32 32) u96 96) u112 112),Z594,Z594⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z7139 u30 30) u40 40) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2513 113),Z3327⟩⟩,⟨⟨⟨Z161,Z3707,Z161,Z161⟩,⟨Z933,(R (R Z5753 u32 32) u96 96),Z933,Z933⟩,⟨(R Z1966 u40 40),(R (R Z7531 u30 30) u94 94),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2742⟩,⟨⟨(R Z299 u78 78),(R (R Z4010 u32 32) u96 96),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u88 Z1137 88),(R Z6284 u16 16),(R u88 Z1137 88),(R u88 Z1137 88)⟩,Z2155,(R u88 Z2879 88)⟩,⟨⟨Z462,(R (R Z4574 u32 32) u96 96),Z462,Z462⟩,⟨(R Z1359 u94 94),(R (R Z6839 u30 30) u94 94),(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u109 Z2318 109),Z3105⟩,⟨⟨Z616,(R (R (R Z5151 u32 32) u78 78) u96 96),Z616,Z616⟩,⟨Z1778,(R (R Z7239 u30 30) u94 94),Z1778,Z1778⟩,(R u49 Z2530 49),Z3397⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3465,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z747 u16 16),(R (R Z5271 u32 32) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1853,(R (R Z7347 u16 16) u40 40),Z1853,Z1853⟩,(R u113 Z2604 113)⟩,⟨⟨Z188,Z3769,Z188,Z188⟩,⟨(R u88 Z1020 88),(R (R Z5777 u32 32) u96 96),(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨Z1990,(R (R Z7688 u30 30) u94 94),Z1990,Z1990⟩,Z2778⟩,⟨⟨Z341,Z4212,Z341,Z341⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R Z6536 u30 30) u94 94),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,(R u43 Z2225 43),Z2964⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4758 u32 32) u78 78) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1466,(R (R Z6926 u16 16) u40 40),Z1466,Z1466⟩,(R u45 Z2339 45),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3524,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z825 u78 78) u112 112),(R (R Z5381 u32 32) u96 96),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1879,Z7400,Z1879,Z1879⟩,(R Z2654 u60 60)⟩,⟨⟨(R u65 Z232 65),Z3830,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1039,(R Z6038 u16 16),Z1039,Z1039⟩,⟨Z2044,(R (R Z7769 u30 30) u94 94),Z2044,Z2044⟩,(R u87 Z2817 87)⟩,⟨⟨Z383,(R (R Z4331 u32 32) u96 96),Z383,Z383⟩,⟨(R Z1304 u91 91),Z6612,(R Z1304 u91 91),(R Z1304 u91 91)⟩,Z2242,(R u124 Z2987 124)⟩,⟨⟨(R u107 Z556 107),(R (R (R Z4911 u32 32) u78 78) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1588,(R Z7037 u16 16),Z1588,Z1588⟩,(R u49 Z2490 49),Z3263⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z907,(R (R (R Z5612 u32 32) u96 96) u112 112),Z907,Z907⟩,⟨(R u109 Z1924 109),(R (R Z7458 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R u49 Z2694 49)⟩,⟨⟨Z276,Z3876,Z276,Z276⟩,⟨Z1105,(R Z6234 u16 16),Z1105,Z1105⟩,⟨Z2098,(R (R Z7791 u30 30) u94 94),Z2098,Z2098⟩,(R (R (R Z2864 u24 24) u40 40) u64 64)⟩,⟨⟨Z401,(R (R Z4557 u32 32) u96 96),Z401,Z401⟩,⟨Z1337,(R (R Z6784 u30 30) u94 94),Z1337,Z1337⟩,(R u45 Z2306 45),(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨Z602,Z5023,Z602,Z602⟩,⟨Z1746,(R Z7160 u40 40),Z1746,Z1746⟩,(R u113 Z2518 113),Z3351⟩⟩,⟨⟨⟨Z165,Z3715,Z165,Z165⟩,⟨(R u87 Z969 87),(R (R Z5757 u32 32) u96 96),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1970,(R (R Z7535 u30 30) u94 94),Z1970,Z1970⟩,Z2748⟩,⟨⟨Z309,(R (R Z4082 u32 32) u96 96),Z309,Z309⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z6316 u30 30) u94 94),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,Z2178,(R u128 Z2883 128)⟩,⟨⟨Z471,(R (R Z4584 u32 32) u96 96),Z471,Z471⟩,⟨(R u27 Z1365 27),(R (R Z6849 u30 30) u94 94),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u109 Z2322 109),(R u45 Z3115 45)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1782,(R (R Z7260 u30 30) u94 94),Z1782,Z1782⟩,(R u113 Z2550 113),Z3417⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33794 ok33794)

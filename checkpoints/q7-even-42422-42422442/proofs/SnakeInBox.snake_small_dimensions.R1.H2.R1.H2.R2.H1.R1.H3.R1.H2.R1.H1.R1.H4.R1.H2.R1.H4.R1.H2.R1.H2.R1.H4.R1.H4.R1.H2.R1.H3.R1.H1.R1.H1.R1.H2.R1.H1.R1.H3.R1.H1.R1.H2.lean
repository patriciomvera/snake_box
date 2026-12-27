import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s24313 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326251) (lf 57349) (lf 57349)) (node (lf 123158188507288) (lf 6863008542915004121128) (lf 123158188507288) (lf 123158188507288)) (node (lf 35738356211743) (lf 6493992579054663139336) (lf 35738356211743) (lf 35738356211743)) (lf 1585320401457348688)) (node (node (lf 92919001325701) (lf 3375481) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521225897) (lf 138550545711156) (lf 128105521225897) (lf 128105521225897)) (node (lf 44535120437257) (lf 101165002326036) (lf 44535120437257) (lf 44535120437257)) (lf 7181262891)) (node (node (lf 1187857) (lf 9298077826646756917264) (lf 1187857) (lf 1187857)) (node (lf 32439284441139) (lf 138550545711156) (lf 32439284441139) (lf 32439284441139)) (node (lf 1712209) (lf 101167015591986) (lf 1712209) (lf 1712209)) (lf 1135041812513849524)) (node (node (lf 12282175639) (lf 6641584558137745408030) (lf 12282175639) (lf 12282175639)) (node (lf 135802505322675) (lf 14966439950) (lf 135802505322675) (lf 135802505322675)) (lf 1777753) (lf 17114833121))) (node (node (node (lf 1409392645) (lf 3506487) (lf 1409392645) (lf 1409392645)) (node (lf 810742502202318980) (lf 9371783751342576058408) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 140200551866551) (lf 8707664918298619166728) (lf 140200551866551) (lf 140200551866551)) (lf 1990887)) (node (node (lf 5033517067) (lf 3408255) (lf 5033517067) (lf 5033517067)) (node (lf 129205167022219) (lf 139650460008506) (lf 129205167022219) (lf 129205167022219)) (node (lf 8560262142083443753096) (lf 96768029491236) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 13429788191944442740780)) (node (node (lf 9731956873) (lf 7527028270378879615000) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376620331187) (lf 112162668904506) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 123709085556937) (lf 130857722298476) (lf 123709085556937) (lf 123709085556937)) (lf 1693418338862825560)) (node (node (lf 84122774184073) (lf 105563719991326) (lf 84122774184073) (lf 84122774184073)) (node (lf 31339772715033) (lf 1044957720103157796) (lf 31339772715033) (lf 31339772715033)) (lf 14564270233) (lf 3318163))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 126455112851590) (lf 139649252048936) (lf 126455112851590) (lf 126455112851590)) (node (lf 1581247) (lf 6789194529629104635916) (lf 1581247) (lf 1581247)) (lf 15638241445)) (node (node (lf 42334217707533) (lf 86871082516496) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 1687630) (lf 59926403915789) (lf 59926403915789)) (node (lf 100344827939109294114947084) (lf 97867675353126) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203773452495)) (node (node (lf 1677893651) (lf 109961363914776) (lf 1677893651) (lf 1677893651)) (node (lf 11363716797751741530132) (lf 9298167929425630068808) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 121510599237781) (lf 16980599019)) (node (node (lf 12550627475) (lf 8264979101420431556638) (lf 12550627475) (lf 12550627475)) (node (lf 106115288719513) (lf 14161412144) (lf 106115288719513) (lf 106115288719513)) (lf 2056395) (lf 3408153))) (node (node (node (lf 22541666230281) (lf 3318163) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833158153) (lf 109962706092076) (lf 31338833158153) (lf 31338833158153)) (node (lf 1026937276964864197) (lf 7674584203072756809742) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 16040911015)) (node (node (lf 17043571204107) (lf 138548129792016) (lf 17043571204107) (lf 17043571204107)) (node (lf 1450033) (lf 7084387492795500675124) (lf 1450033) (lf 1450033)) (node (lf 61028331806735) (lf 129753781469226) (lf 61028331806735) (lf 61028331806735)) (lf 8389566565)) (node (node (lf 810731505810817156) (lf 102264782405656) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 1004392885984198664) (lf 1499191) (lf 1499191)) (lf 103367511432038938879508502) (lf 16980549869)) (node (node (lf 10671546511) (lf 100066832859176) (lf 10671546511) (lf 10671546511)) (node (lf 11585104749883086422042) (lf 15973736558) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 14832804045) (lf 3522847)))) (node (node (node (node (lf 1161938600137375748) (lf 3162419) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 29140078370853) (lf 7600878305864728363048) (lf 29140078370853) (lf 29140078370853)) (node (lf 69823216705591) (lf 8707601867903835865096) (lf 69823216705591) (lf 69823216705591)) (lf 1843417)) (node (node (lf 110511187435657) (lf 3506553) (lf 110511187435657) (lf 110511187435657)) (node (lf 8560081976655523119240) (lf 112162400469046) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99135754527523827993837576) (lf 129752305074196) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906726059)) (node (node (lf 26939175854089) (lf 9372080975723843518480) (lf 26939175854089) (lf 26939175854089)) (node (lf 11289668611578937106450) (lf 7527136373262611120182) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 53331750412361) (lf 134152364916786) (lf 53331750412361) (lf 53331750412361)) (lf 2023543)) (node (node (lf 12282224791) (lf 7527028273677414498334) (lf 12282224791) (lf 12282224791)) (node (lf 9076653869361651925158) (lf 1062972117136277518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 5973385241) (lf 17047716064))) (node (node (node (lf 4630814725) (lf 3506491) (lf 4630814725) (lf 4630814725)) (node (lf 1026919682631049348) (lf 109962437656616) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1144019871287689398) (lf 127552476479496) (lf 1144019871287689398) (lf 1144019871287689398)) (lf 7315726437)) (node (node (lf 13624254603) (lf 5829855753602429288464) (lf 13624254603) (lf 13624254603)) (node (lf 1053944578930204810) (lf 123158187999296) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 13758980235) (lf 8707664933691781955620) (lf 13758980235) (lf 13758980235)) (lf 139104127590605)) (node (node (lf 11879456909) (lf 9371702677753190219800) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 9298167921729048674362) (lf 1482805) (lf 1482805)) (lf 1008921229322158224) (lf 1693417238545760312)) (node (node (lf 12416393353) (lf 1294366) (lf 12416393353) (lf 12416393353)) (node (lf 4362543157) (lf 14966636582) (lf 4362543157) (lf 4362543157)) (lf 614427) (lf 3211529))) (node (node (node (lf 4764852231) (lf 3457353) (lf 4764852231) (lf 4764852231)) (node (lf 31338833174565) (lf 105564659515436) (lf 31338833174565) (lf 31338833174565)) (node (lf 1613893) (lf 9002812825677532119052) (lf 1613893) (lf 1613893)) (lf 16443547845)) (node (node (lf 95117487743115) (lf 8264898028930557345808) (lf 95117487743115) (lf 95117487743115)) (node (lf 95119232770189) (lf 138552693194836) (lf 95119232770189) (lf 95119232770189)) (node (lf 130305886871693) (lf 8560226090190170095654) (lf 130305886871693) (lf 130305886871693)) (lf 139654017630414)) (node (node (lf 5704458261) (lf 139648178307096) (lf 5704458261) (lf 5704458261)) (node (lf 134702591025331) (lf 123158993305676) (lf 134702591025331) (lf 134702591025331)) (lf 134704470204565) (lf 17114816699)) (node (node (lf 1279072873453092876) (lf 9298023791147809767454) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 101716973658265) (lf 14966734898) (lf 101716973658265) (lf 101716973658265)) (lf 6510321749) (lf 3522841))) (node (node (node (lf 79791760533807327459983364) (lf 3490145) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728186064937) (lf 8265096202707324796972) (lf 57728186064937) (lf 57728186064937)) (node (lf 1026937276964839556) (lf 129751902421006) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 1908841)) (node (node (lf 87420906365067) (lf 7084360451406527102992) (lf 87420906365067) (lf 87420906365067)) (node (lf 11215908654132547092496) (lf 102266661453876) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 114912858300559) (lf 9002812845468741419056) (lf 114912858300559) (lf 114912858300559)) (lf 7852433461)) (node (node (lf 954862087250813060) (lf 8265006119719660945432) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307680295) (lf 1004407179635572744) (lf 34638307680295) (lf 34638307680295)) (lf 2023641) (lf 2089087)) (node (node (lf 10671562897) (lf 113260972589096) (lf 10671562897) (lf 10671562897)) (node (lf 102816351084699) (lf 1044957721847988286) (lf 102816351084699) (lf 102816351084699)) (lf 1826911) (lf 3309861)))) (node (node (node (node (lf 1138823) (lf 3309875) (lf 1138823) (lf 1138823)) (node (lf 10773348927599370608644) (lf 9371765736944066543656) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11732696719070832541726) (lf 6789149491433807593480) (lf 11732696719070832541726) (lf 11732696719070832541726)) (lf 942181)) (node (node (lf 7379382255801213173892) (lf 3375485) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1400875) (lf 138550679928886) (lf 1400875) (lf 1400875)) (node (lf 128107132035269) (lf 6567788577942053109796) (lf 128107132035269) (lf 128107132035269)) (lf 16846250155)) (node (node (lf 44531361882121) (lf 6641539518842936737816) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619602099) (lf 9298167919530025418806) (lf 102816619602099) (lf 102816619602099)) (node (lf 53331750395921) (lf 127555697705016) (lf 53331750395921) (lf 53331750395921)) (lf 8523800631)) (node (node (lf 31337759301641) (lf 9297915704756752678942) (lf 31337759301641) (lf 31337759301641)) (node (lf 9076653868811560468630) (lf 1004407180440879124) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 729161) (lf 17047486656))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 1324114368224616454) (lf 9371873823335123632168) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1441187619047669808) (lf 6567707499954620760076) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852630117)) (node (node (lf 11476885643) (lf 8264825971336519286800) (lf 11476885643) (lf 11476885643)) (node (lf 26941055131661) (lf 1638472) (lf 26941055131661) (lf 26941055131661)) (node (lf 1679437) (lf 114360215797796) (lf 1679437) (lf 1679437)) (lf 1135037413930598604)) (node (node (lf 3422724115) (lf 7527046284777389129752) (lf 3422724115) (lf 3422724115)) (node (lf 29140480991253) (lf 112163071557696) (lf 29140480991253) (lf 29140480991253)) (lf 1990867) (lf 8389615723)) (node (node (lf 1269787) (lf 7822230222052832739358) (lf 1269787) (lf 1269787)) (node (lf 4362543145) (lf 14161362986) (lf 4362543145) (lf 4362543145)) (lf 1810635) (lf 3178765))) (node (node (node (lf 13355786375) (lf 3375445) (lf 13355786375) (lf 13355786375)) (node (lf 26940786663433) (lf 139649520484396) (lf 26940786663433) (lf 26940786663433)) (node (lf 11953940565911115702276) (lf 9002839847275296391180) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 7047274567)) (node (node (lf 112711552868493) (lf 98965710602256) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577765) (lf 139653010145376) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 8707664936990316838954) (lf 130305886822541) (lf 130305886822541)) (lf 16846332147)) (node (node (lf 83418980840614172431630340) (lf 6863008534118911098904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 101716973625493) (lf 123159530176596) (lf 101716973625493) (lf 101716973625493)) (lf 9002984002601856041108) (lf 2072701)) (node (node (lf 156136825323532) (lf 9371864810638310735902) (lf 156136825323532) (lf 156136825323532)) (node (lf 864792845495894168) (lf 1044957721445335096) (lf 864792845495894168) (lf 864792845495894168)) (lf 8389369941) (lf 3473693))) (node (node (node (lf 79791760605869320014209028) (lf 3178861) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 101716168335525) (lf 100067638165556) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 6789167512429386874900) (lf 15503794375) (lf 15503794375)) (lf 128108541542600)) (node (node (lf 113810124972175) (lf 7084369458605781860368) (lf 113810124972175) (lf 113810124972175)) (node (lf 106114751766697) (lf 109963242962996) (lf 106114751766697) (lf 106114751766697)) (node (lf 113813078204559) (lf 9002839867066505691184) (lf 113813078204559) (lf 113813078204559)) (lf 139104664576181)) (node (node (lf 1677910023) (lf 8265096191712208519192) (lf 1677910023) (lf 1677910023)) (node (lf 65425170161703) (lf 14161117196) (lf 65425170161703) (lf 65425170161703)) (lf 1728663) (lf 14093884494345342271550)) (node (node (lf 15100797073) (lf 139649252048936) (lf 15100797073) (lf 15100797073)) (node (lf 1126004372998078618) (lf 1062972120760156228) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 778271) (lf 3227943)))) (node (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 99517145063557) (lf 7822257249148155150376) (lf 99517145063557) (lf 99517145063557)) (node (lf 106115691372703) (lf 8707628889501600137224) (lf 106115691372703) (lf 106115691372703)) (lf 1892581)) (node (node (lf 1006739467) (lf 3506557) (lf 1006739467) (lf 1006739467)) (node (lf 10994736881380184383498) (lf 116560715481146) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 7969930299079227113608) (lf 93469494558756) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 68726792233005)) (node (node (lf 10035389073414974177288) (lf 9297870665461944008728) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133603213615283) (lf 8265006138411358617658) (lf 133603213615283) (lf 133603213615283)) (node (lf 114912858316945) (lf 129755123646526) (lf 114912858316945) (lf 114912858316945)) (lf 17114783927)) (node (node (lf 10330573028832560988180) (lf 94568603549726) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3825655861) (lf 1004403882979688484) (lf 3825655861) (lf 3825655861)) (lf 14564368585) (lf 3252619))) (node (node (node (lf 11074183301) (lf 3506497) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774343) (lf 9371900844932887904296) (lf 127004935774343) (lf 127004935774343)) (node (lf 175926222979120) (lf 90169349013516) (lf 175926222979120) (lf 175926222979120)) (lf 6778560549)) (node (node (lf 1140957195) (lf 6198817656675055681552) (lf 1140957195) (lf 1140957195)) (node (lf 59926403964941) (lf 123158993305676) (lf 59926403964941) (lf 59926403964941)) (node (lf 59929625501773) (lf 6567806593440074252326) (lf 59929625501773) (lf 59929625501773)) (lf 9298226494919463764140)) (node (node (lf 12013723795) (lf 9371720692151699734552) (lf 12013723795) (lf 12013723795)) (node (lf 64325255864357) (lf 9372081002112122585152) (lf 64325255864357) (lf 64325255864357)) (lf 102762974726248130400632900) (lf 8523833403)) (node (node (lf 3959676955) (lf 8264961087021922041886) (lf 3959676955) (lf 3959676955)) (node (lf 106115288719541) (lf 1044957720505810986) (lf 106115288719541) (lf 106115288719541)) (lf 1826971) (lf 3457297))) (node (node (node (lf 11208417415) (lf 3539285) (lf 11208417415) (lf 11208417415)) (node (lf 57727112241161) (lf 102266124582956) (lf 57727112241161) (lf 57727112241161)) (node (lf 117111478853765) (lf 127552744914956) (lf 117111478853765) (lf 117111478853765)) (lf 16577798375)) (node (node (lf 918828891648401546) (lf 112159850332176) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1062946280693907620) (lf 7822239241346715402292) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707800064226900869260) (lf 9002839863767970807850) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 9224480056519836713138)) (node (node (lf 99516071190661) (lf 9297978751853001097240) (lf 99516071190661) (lf 99516071190661)) (node (lf 828761849185206420) (lf 9372081019704308629600) (lf 828761849185206420) (lf 828761849185206420)) (lf 778263) (lf 1711436586065690716)) (node (node (lf 10551960982613777399822) (lf 138549069316126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 11584834533905444192282) (lf 14966980688) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 1024093) (lf 3408159))) (node (node (node (lf 110511187370119) (lf 3285391) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104984289447) (lf 112162266251316) (lf 128104984289447) (lf 128104984289447)) (node (lf 15503777927) (lf 6789194534027151147028) (lf 15503777927) (lf 15503777927)) (lf 1925227)) (node (node (lf 927820697673220230) (lf 102264245534736) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318323159184) (lf 8265096207105371308084) (lf 97318323159184) (lf 97318323159184)) (node (lf 8191291231262545068174) (lf 127555160834096) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 139104664330421)) (node (node (lf 3691241495) (lf 138548666662936) (lf 3691241495) (lf 3691241495)) (node (lf 101717107957927) (lf 1004410478438940684) (lf 101717107957927) (lf 101717107957927)) (lf 2023623) (lf 17114783935)) (node (node (lf 15101075609) (lf 8264952085320225423400) (lf 15101075609) (lf 15101075609)) (node (lf 1564735) (lf 76974940848136) (lf 1564735) (lf 1564735)) (lf 1826975) (lf 3195179))))) (node (node (node (node (node (lf 90117) (lf 3178801) (lf 90117) (lf 90117)) (node (lf 123158188507280) (lf 7084369471799921393704) (lf 123158188507280) (lf 123158188507280)) (node (lf 69823350956087) (lf 6567779555349635563528) (lf 69823350956087) (lf 69823350956087)) (lf 1585320401457315920)) (node (node (lf 110511187370117) (lf 3408249) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289417) (lf 139650057355316) (lf 128104984289417) (lf 128104984289417)) (node (lf 57729259970569) (lf 107762072190996) (lf 57729259970569) (lf 57729259970569)) (lf 16040960235)) (node (node (lf 9346855575561) (lf 9298167898639304491024) (lf 9346855575561) (lf 9346855575561)) (node (lf 30240126951443) (lf 139650057355316) (lf 30240126951443) (lf 30240126951443)) (node (lf 44535523156041) (lf 8707691962986127622194) (lf 44535523156041) (lf 44535523156041)) (lf 1103514964915290292)) (node (node (lf 10671546515) (lf 6715371534432717832222) (lf 10671546515) (lf 10671546515)) (node (lf 100617327796375) (lf 1004407180038225934) (lf 100617327796375) (lf 100617327796375)) (lf 6510288981) (lf 17114833089))) (node (node (node (lf 2483134469) (lf 3277113) (lf 2483134469) (lf 2483134469)) (node (lf 1026919682631073957) (lf 8265006128515753967656) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 140200551866527) (lf 101164197019656) (lf 140200551866527) (lf 140200551866527)) (lf 1990891)) (node (node (lf 9597722763) (lf 3441023) (lf 9597722763) (lf 9597722763)) (node (lf 102266125508746) (lf 109964048269376) (lf 102266125508746) (lf 102266125508746)) (node (lf 5302231115) (lf 8560081973902582349860) (lf 5302231115) (lf 5302231115)) (lf 139104127639757)) (node (node (lf 11879456911) (lf 8264898033328603856920) (lf 11879456911) (lf 11879456911)) (node (lf 1089971177462849682) (lf 113262180548666) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 114912724066449) (lf 134156257230956) (lf 114912724066449) (lf 114912724066449)) (lf 1693418338862825528)) (node (node (lf 10268893321) (lf 112160789856286) (lf 10268893321) (lf 10268893321)) (node (lf 3825655849) (lf 1004396186532397094) (lf 3825655849) (lf 3825655849)) (lf 1007709) (lf 3350935))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 126456052375686) (lf 98967589650476) (lf 126456052375686) (lf 126456052375686)) (node (lf 12953526449) (lf 96766418878476) (lf 12953526449) (lf 12953526449)) (lf 16443613413)) (node (node (lf 3020005381) (lf 92368640737296) (lf 3020005381) (lf 3020005381)) (node (lf 97318390292645) (lf 139651802185806) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939107644646129676) (lf 101166210285606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 139654017663206)) (node (node (lf 5704425491) (lf 123155503644696) (lf 5704425491) (lf 5704425491)) (node (lf 11363716797751741415444) (lf 138551887888456) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 134704738771141) (lf 16980598971)) (node (node (lf 12550627467) (lf 9297996769550045495326) (lf 12550627467) (lf 12550627467)) (node (lf 101717107875993) (lf 14966718512) (lf 101717107875993) (lf 101717107875993)) (lf 1663131) (lf 3424537))) (node (node (node (lf 40133852274697) (lf 3375457) (lf 40133852274697) (lf 40133852274697)) (node (lf 57728185999397) (lf 7600977387255553949740) (lf 57728185999397) (lf 57728185999397)) (node (lf 954875284611965060) (lf 96766553096206) (lf 954875284611965060) (lf 954875284611965060)) (lf 16577781927)) (node (node (lf 43432789811215) (lf 139647641436176) (lf 43432789811215) (lf 43432789811215)) (node (lf 35737416605737) (lf 7527109350565335220276) (lf 35737416605737) (lf 35737416605737)) (node (lf 100949364644900102929465414) (lf 134151828045866) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 8389566549)) (node (node (lf 954846693886673028) (lf 9297996766251510611992) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930803) (lf 1004399483054063624) (lf 34638441930803) (lf 34638441930803)) (lf 1777875) (lf 16980549853)) (node (node (lf 12819095695) (lf 102265856147496) (lf 12819095695) (lf 12819095695)) (node (lf 105015911276699) (lf 16376291444) (lf 105015911276699) (lf 105015911276699)) (lf 16980353237) (lf 3178789)))) (node (node (node (node (lf 1106053) (lf 3195187) (lf 1106053) (lf 1106053)) (node (lf 10773132750418941878276) (lf 7822239234749645635624) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 69823216705567) (lf 6272640657369000624136) (lf 69823216705567) (lf 69823216705567)) (lf 1843409)) (node (node (lf 110512261177481) (lf 3539321) (lf 110512261177481) (lf 110512261177481)) (node (lf 8560118005452542083208) (lf 116560447045686) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 99135754527527676485877768) (lf 134150351650836) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846282987)) (node (node (lf 44531361898505) (lf 6198817661073102192664) (lf 44531361898505) (lf 44531361898505)) (node (lf 11289920815357227335731) (lf 8265096208204882935862) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 53331750412305) (lf 104465953177656) (lf 53331750412305) (lf 53331750412305)) (lf 1040503)) (node (node (lf 12282159239) (lf 7600815249972386922526) (lf 12282159239) (lf 12282159239)) (node (lf 9076653869361651925142) (lf 1004396185324437524) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510288969) (lf 17047716032))) (node (node (node (lf 9463472261) (lf 3522875) (lf 9463472261) (lf 9463472261)) (node (lf 1368103) (lf 8265060171711282511912) (lf 1368103) (lf 1368103)) (node (lf 1144019871287689374) (lf 129751499767816) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 7852597349)) (node (node (lf 10403045515) (lf 83572547584016) (lf 10403045515) (lf 10403045515)) (node (lf 128655344099466) (lf 1572928) (lf 128655344099466) (lf 128655344099466)) (node (lf 15772278987) (lf 101166076067876) (lf 15772278987) (lf 15772278987)) (lf 139104127590573)) (node (node (lf 14026940557) (lf 94568200896536) (lf 14026940557) (lf 14026940557)) (node (lf 31339638579237) (lf 138550948364346) (lf 31339638579237) (lf 31339638579237)) (lf 1008921229187940496) (lf 2056315)) (node (node (lf 14563877001) (lf 138549069316126) (lf 14563877001) (lf 14563877001)) (node (lf 31339638497305) (lf 1004407181648838694) (lf 31339638497305) (lf 31339638497305)) (lf 1007643) (lf 3227913))) (node (node (node (lf 9597689991) (lf 3391821) (lf 9597689991) (lf 9597689991)) (node (lf 22542605918217) (lf 116559775957036) (lf 22542605918217) (lf 22542605918217)) (node (lf 46734412161093) (lf 101164465455116) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813)) (node (node (lf 112709673787531) (lf 9371702673355143708688) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125925) (lf 139652204838996) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 6789194546121779052586) (lf 130306155323589) (lf 130306155323589)) (lf 1144045712696983758)) (node (node (lf 46732801155093) (lf 6715425574329711493144) (lf 46732801155093) (lf 46732801155093)) (node (lf 99517816152213) (lf 139651667968076) (lf 99517816152213) (lf 99517816152213)) (lf 9003002018649834406084) (lf 16846315707)) (node (node (lf 156136825372692) (lf 109961766567966) (lf 156136825372692) (lf 156136825372692)) (node (lf 864792845495992488) (lf 14161477688) (lf 864792845495992488) (lf 864792845495992488)) (lf 6510321741) (lf 3375389))) (node (node (node (lf 79791760605864921497911300) (lf 3514795) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 116559775957036) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 90169885884436) (lf 1630279) (lf 1630279)) (lf 7047028777)) (node (node (lf 113809185431691) (lf 8264952072126085890064) (lf 113809185431691) (lf 113809185431691)) (node (lf 1369129474381414440) (lf 9371783757939645825076) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 131405666967751) (lf 101166881374256) (lf 131405666967751) (lf 131405666967751)) (lf 68727329169461)) (node (node (lf 1237015) (lf 109961363914776) (lf 1237015) (lf 1237015)) (node (lf 34638307680279) (lf 1044957718224109576) (lf 34638307680279) (lf 34638307680279)) (lf 1777815) (lf 14093884496544902529118)) (node (node (lf 12953313433) (lf 123156577386536) (lf 12953313433) (lf 12953313433)) (node (lf 138001260109995) (lf 1071979319612260414) (lf 138001260109995) (lf 138001260109995)) (lf 794719) (lf 3326245)))) (node (node (node (node (lf 1204359) (lf 3326259) (lf 1204359) (lf 1204359)) (node (lf 99517413531813) (lf 7084387486198430908456) (lf 99517413531813) (lf 99517413531813)) (node (lf 106115691405495) (lf 8560036922513145774088) (lf 106115691405495) (lf 106115691405495)) (lf 876647)) (node (node (lf 7379454317793297612932) (lf 3391869) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342104577746755594) (lf 139650191573046) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 114912455598217) (lf 6789149506826970382372) (lf 114912455598217) (lf 114912455598217)) (lf 15772246187)) (node (node (lf 44533509398541) (lf 6715326495137909162008) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617462112403) (lf 9372080996614564446262) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750363153) (lf 129754720993336) (lf 53331750363153) (lf 53331750363153)) (lf 17114783987)) (node (node (lf 31337759285257) (lf 9371702681051725103134) (lf 31337759285257) (lf 31337759285257)) (node (lf 1515577) (lf 1062972117538930708) (lf 1515577) (lf 1515577)) (lf 5973286937) (lf 16913268928))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 10847144912192706764806) (lf 8265096200508301541416) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 175926223028280) (lf 6789068428839538032652) (lf 175926223028280) (lf 175926223028280)) (lf 7315693637)) (node (node (lf 13624500363) (lf 83572547584016) (lf 13624500363) (lf 13624500363)) (node (lf 59926672416811) (lf 139651399532616) (lf 59926672416811) (lf 59926672416811)) (node (lf 59928820162635) (lf 127554355527716) (lf 59928820162635) (lf 59928820162635)) (lf 1135037413930598572)) (node (node (lf 10134659219) (lf 7822194189957278826520) (lf 10134659219) (lf 10134659219)) (node (lf 64324987412517) (lf 9371864829330008408128) (lf 64324987412517) (lf 64324987412517)) (lf 1728659) (lf 8389615675)) (node (node (lf 253979) (lf 8264952079822667284510) (lf 253979) (lf 253979)) (node (lf 4362543129) (lf 14966669354) (lf 4362543129) (lf 4362543129)) (lf 2056413) (lf 3244303))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 57727649128487) (lf 7527082324569524437036) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747322053) (lf 104463000387596) (lf 117111747322053) (lf 117111747322053)) (lf 7047274535)) (node (node (lf 112711552835717) (lf 100065222246416) (lf 112711552835717) (lf 112711552835717)) (node (lf 130304007577741) (lf 2064508) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960629901) (lf 9002812842170206535722) (lf 130306960629901) (lf 130306960629901)) (lf 16443662515)) (node (node (lf 99516071190675) (lf 7084369463003828371480) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025317) (lf 9298167936022699835476) (lf 134702591025317) (lf 134702591025317)) (lf 9003002017000365523092) (lf 14020088513050675347548)) (node (node (lf 1302559) (lf 9371900839435329765406) (lf 1302559) (lf 1302559)) (node (lf 864792845361676440) (lf 14966833214) (lf 864792845361676440) (lf 864792845361676440)) (lf 761941) (lf 3490077))) (node (node (node (lf 92918464454791) (lf 3195245) (lf 92918464454791) (lf 92918464454791)) (node (lf 92919941079177) (lf 102266661453876) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 93468420816916) (lf 13490512007) (lf 13490512007)) (lf 128108541542568)) (node (node (lf 113810124955787) (lf 8264961079325340647440) (lf 113810124955787) (lf 113810124955787)) (node (lf 97318390276241) (lf 9298059832039456702516) (lf 97318390276241) (lf 97318390276241)) (node (lf 131405532717199) (lf 104465416306736) (lf 131405532717199) (lf 131405532717199)) (lf 134706483601589)) (node (node (lf 3691192343) (lf 116558433779736) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 14966423564) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 1827015) (lf 17114816759)) (node (node (lf 15101075615) (lf 6715425583125804515368) (lf 15101075615) (lf 15101075615)) (node (lf 1126004372998013082) (lf 1062977070374420584) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1843423) (lf 3260711)))) (node (node (node (node (lf 872488965) (lf 3522869) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 8264979106917989695528) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200686117047) (lf 6789194527430081380360) (lf 140200686117047) (lf 140200686117047)) (lf 1925349)) (node (node (lf 2885787659) (lf 3539325) (lf 2885787659) (lf 2885787659)) (node (lf 1342130966965346314) (lf 123157785346106) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 8560226109437932765320) (lf 7674611236765148987428) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13429788191944845590572)) (node (node (lf 10035389090457605750796) (lf 92369177608216) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 102816619585683) (lf 9298023806540972556346) (lf 102816619585683) (lf 102816619585683)) (node (lf 123709085573321) (lf 129755526299716) (lf 123709085573321) (lf 123709085573321)) (lf 16577781943)) (node (node (lf 10330573028832560988168) (lf 98966650126366) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35737953558569) (lf 14161313828) (lf 35737953558569) (lf 35737953558569)) (lf 14564368537) (lf 3260675))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 127005875298439) (lf 9298167911833444024360) (lf 127005875298439) (lf 127005875298439)) (node (lf 12953575609) (lf 6567788564747913576460) (lf 12953575609) (lf 12953575609)) (lf 15906709733)) (node (node (lf 3020005387) (lf 86871082516496) (lf 3020005387) (lf 3020005387)) (node (lf 26941055082509) (lf 1671244) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 6789194543922755797030) (lf 59928820162573) (lf 59928820162573)) (lf 1135037413527748780)) (node (node (lf 12013756563) (lf 98966247473176) (lf 12013756563) (lf 12013756563)) (node (lf 64325255864341) (lf 112163608428616) (lf 64325255864341) (lf 64325255864341)) (lf 102762089264516544363790356) (lf 8255332411)) (node (node (lf 10671579283) (lf 9297978755151535980574) (lf 10671579283) (lf 10671579283)) (node (lf 101717107974313) (lf 1099000916034355242) (lf 101717107974313) (lf 101717107974313)) (lf 1728715) (lf 3522833))) (node (node (node (lf 13356032135) (lf 3359063) (lf 13356032135) (lf 13356032135)) (node (lf 31339370061861) (lf 7527172396562072010796) (lf 31339370061861) (lf 31339370061861)) (node (lf 125908377247941) (lf 129751768203276) (lf 125908377247941) (lf 125908377247941)) (lf 15638257863)) (node (node (lf 918828891447050372) (lf 116557896908816) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1062946280693907596) (lf 8264961099116549947444) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707854109071898132620) (lf 104465013653546) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2007157)) (node (node (lf 117108257235077) (lf 7084387477402337886232) (lf 117108257235077) (lf 117108257235077)) (node (lf 1098979476296319140) (lf 139654889193596) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 974919) (lf 1711436585663037532)) (node (node (lf 10551960982613777367054) (lf 139648580960286) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11585104751532957909034) (lf 15571083368) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 15101305045) (lf 3440927))) (node (node (node (lf 110512261111943) (lf 3482023) (lf 110512261111943) (lf 110512261111943)) (node (lf 128104447402121) (lf 116560312827956) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035941177416278150) (lf 96766955749396) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 7449976939)) (node (node (lf 927828394321764490) (lf 9297996761853464100880) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 105564995944592) (lf 116560312827956) (lf 105564995944592) (lf 105564995944592)) (node (lf 8781650092566125297806) (lf 129754184122416) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 134705544077493)) (node (node (lf 10268893331) (lf 139648178307096) (lf 10268893331) (lf 10268893331)) (node (lf 105015777091751) (lf 1044957718492545036) (lf 105015777091751) (lf 105015777091751)) (lf 1630359) (lf 17114718399)) (node (node (lf 15101075601) (lf 98967321215016) (lf 15101075601) (lf 15101075601)) (node (lf 35738356244535) (lf 78074452492296) (lf 35738356244535) (lf 35738356244535)) (lf 1843297) (lf 3244331))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 155653) (lf 155653)) (node (lf 123158188458128) (lf 7379517376979811090472) (lf 123158188458128) (lf 123158188458128)) (node (lf 69823350956063) (lf 90169080578056) (lf 69823350956063) (lf 69823350956063)) (lf 15101305041)) (node (node (lf 110512261111941) (lf 3424633) (lf 110512261111941) (lf 110512261111941)) (node (lf 6789194545579406164104) (lf 102266795671606) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874249) (lf 114359142055956) (lf 57729796874249) (lf 57729796874249)) (lf 16846266603)) (node (node (lf 26939175854093) (lf 138548129792016) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439284424723) (lf 102266795671606) (lf 32439284424723) (lf 32439284424723)) (node (lf 53331750412365) (lf 104465550524466) (lf 53331750412365) (lf 53331750412365)) (lf 9298262528114529304756)) (node (node (lf 12282159251) (lf 6862945487022662680606) (lf 12282159251) (lf 12282159251)) (node (lf 135801968418983) (lf 1004410478573158414) (lf 135801968418983) (lf 135801968418983)) (lf 5973385289) (lf 17114603713))) (node (node (node (lf 4630618117) (lf 3359035) (lf 4630618117) (lf 4630618117)) (node (lf 1026915284316102788) (lf 9371810772940340330536) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 140200551833759) (lf 8560117987306438590472) (lf 140200551833759) (lf 140200551833759)) (lf 133056612319460)) (node (node (lf 10403029131) (lf 3506559) (lf 10403029131) (lf 10403029131)) (node (lf 128655344107691) (lf 112163071557696) (lf 128655344107691) (lf 128655344107691)) (node (lf 13893214411) (lf 6789203550022498926628) (lf 13893214411) (lf 13893214411)) (lf 139104127639725)) (node (node (lf 14026940559) (lf 92369177608216) (lf 14026940559) (lf 14026940559)) (node (lf 1089973376486105234) (lf 8265096210403906191418) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 123709085556881) (lf 1693418338862694456)) (node (node (lf 10268876937) (lf 116558836432926) (lf 10268876937) (lf 10268876937)) (node (lf 3825655833) (lf 1004399485067329574) (lf 3825655833) (lf 3825655833)) (lf 761883) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3342661) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 100067101294636) (lf 1384489) (lf 1384489)) (node (lf 1581241) (lf 6789203536828359393292) (lf 1581241) (lf 1581241)) (lf 15906676933)) (node (node (lf 5167751181) (lf 6715371526736136437776) (lf 5167751181) (lf 5167751181)) (node (lf 97318390292621) (lf 123159530176596) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871749) (lf 8560118003799113007142) (lf 130305886871749) (lf 130305886871749)) (lf 131407344877774)) (node (node (lf 1677893637) (lf 1245208) (lf 1677893637) (lf 1677893637)) (node (lf 101716973740197) (lf 139651399532616) (lf 101716973740197) (lf 101716973740197)) (lf 134704738771093) (lf 17114816755)) (node (node (lf 837756402512576650) (lf 9371783745845017919518) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115288703145) (lf 1004407182319927344) (lf 106115288703145) (lf 106115288703145)) (lf 2056347) (lf 3473689))) (node (node (node (lf 40134926016521) (lf 3408225) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112224777) (lf 8265060173910305767468) (lf 57727112224777) (lf 57727112224777)) (node (lf 1026932878649892996) (lf 101164599672846) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 15503777959)) (node (node (lf 9961376916589078724614) (lf 6715425569931664982032) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416605713) (lf 7600896326860307644468) (lf 35737416605713) (lf 35737416605713)) (node (lf 100948774286038799349235726) (lf 6789203556619568693296) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8389566517)) (node (node (lf 954862087250813074) (lf 9371783742546483036184) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772796967) (lf 1004403881100640264) (lf 31339772796967) (lf 31339772796967)) (lf 1827033) (lf 16980484317)) (node (node (lf 105014032031887) (lf 109962437656616) (lf 105014032031887) (lf 105014032031887)) (node (lf 105015911211163) (lf 16376389748) (lf 105015911211163) (lf 105015911211163)) (lf 16980353229) (lf 3195173)))) (node (node (node (node (lf 1138821) (lf 3227955) (lf 1138821) (lf 1138821)) (node (lf 10773348927599370633253) (lf 8264961092519480180776) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 69823216672799) (lf 6494001586253917896712) (lf 69823216672799) (lf 69823216672799)) (lf 843877)) (node (node (lf 110512261243017) (lf 3187075) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123400) (lf 123157516910646) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 99135754527527676485861384) (lf 6272640672762163413028) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16040943819)) (node (node (lf 44533509398543) (lf 6346391613663047041048) (lf 44533509398543) (lf 44533509398543)) (node (lf 11289920813158069854226) (lf 9298113876334496874550) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 53331750395977) (lf 107764488110136) (lf 53331750395977) (lf 53331750395977)) (lf 974951)) (node (node (lf 6715326495144419672198) (lf 8264898036627138740254) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076626847213796245654) (lf 14161182740) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 794713) (lf 139654889996480))) (node (node (node (lf 10000343173) (lf 3244351) (lf 10000343173) (lf 10000343173)) (node (lf 1324087979945549830) (lf 9371864816135868874792) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1144019871287656606) (lf 8560226073697495678984) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7047258181)) (node (node (lf 11476787339) (lf 6641512492847125954576) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 138551351017536) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 8560118002699601379364) (lf 13893197963) (lf 13893197963)) (lf 130307497500845)) (node (node (lf 14026940553) (lf 6641602569237720039448) (lf 14026940553) (lf 14026940553)) (node (lf 31339638579221) (lf 139650460008506) (lf 31339638579221) (lf 31339638579221)) (lf 696403) (lf 8523849851)) (node (node (lf 14564139161) (lf 139648580960286) (lf 14564139161) (lf 14564139161)) (node (lf 3825639465) (lf 1062972118746890278) (lf 3825639465) (lf 3825639465)) (lf 104576584825608356753915930) (lf 3293449))) (node (node (node (lf 10134560903) (lf 3457357) (lf 10134560903) (lf 10134560903)) (node (lf 57727112241189) (lf 1409068) (lf 57727112241189) (lf 57727112241189)) (node (lf 11953940561512800755716) (lf 7674674273965792755724) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15369543845)) (node (node (lf 95117487743109) (lf 94567664025616) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739125901) (lf 1835104) (lf 130303739125901) (lf 130303739125901)) (node (lf 130306155323533) (lf 96768432144426) (lf 130306155323533) (lf 130306155323533)) (lf 7852679219)) (node (node (lf 5704425477) (lf 8264952076524132401176) (lf 5704425477) (lf 5704425477)) (node (lf 134702322573477) (lf 123159127523406) (lf 134702322573477) (lf 134702322573477)) (lf 8117540287063797563540) (lf 16846250171)) (node (node (lf 156136825372684) (lf 9371846796239801221150) (lf 156136825372684) (lf 156136825372684)) (node (lf 864792845495992472) (lf 14966784056) (lf 864792845495992472) (lf 864792845495992472)) (lf 8389402717) (lf 3391773))) (node (node (node (lf 79791760605869319544422404) (lf 3539297) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57728185999369) (lf 123156845821996) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 91269397528596) (lf 5302198343) (lf 5302198343)) (lf 128108608430249)) (node (node (lf 87420906365063) (lf 98965710602256) (lf 87420906365063) (lf 87420906365063)) (node (lf 1369121227708629008) (lf 105565196386356) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 131405666967695) (lf 8560118009296671146032) (lf 131405666967695) (lf 131405666967695)) (lf 112434676543674628493180980)) (node (node (lf 1677910035) (lf 112160387203096) (lf 1677910035) (lf 1677910035)) (node (lf 65425170161715) (lf 1062972116733624328) (lf 65425170161715) (lf 65425170161715)) (lf 1728711) (lf 14093884496544902398014)) (node (node (lf 15100797081) (lf 1376296) (lf 15100797081) (lf 15100797081)) (node (lf 855786745484361882) (lf 1099000917376532542) (lf 855786745484361882) (lf 855786745484361882)) (lf 778319) (lf 3162407)))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 1204363) (lf 1204363)) (node (lf 95119098552453) (lf 7527109343968265453608) (lf 95119098552453) (lf 95119098552453)) (node (lf 106115691405471) (lf 8707610875103090622472) (lf 106115691405471) (lf 106115691405471)) (lf 942183)) (node (node (lf 7379454317793767399558) (lf 3416479) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1342130966965354539) (lf 105565599039546) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 128106595131529) (lf 8560036937906308562980) (lf 128106595131529) (lf 128106595131529)) (lf 9224444023324234301610)) (node (node (lf 44533509398537) (lf 6862900447727854010392) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945179827) (lf 7527136375461634375738) (lf 133602945179827) (lf 133602945179827)) (node (lf 114912858317001) (lf 134152767569976) (lf 114912858317001) (lf 114912858317001)) (lf 16577880247)) (node (node (lf 10330428896601853558792) (lf 6641602572536254922782) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953558581) (lf 1004393987374891044) (lf 35737953558581) (lf 35737953558581)) (lf 729113) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 116559507521576) (lf 100616656707719) (lf 100616656707719)) (node (lf 175926223028272) (lf 81373255860236) (lf 175926223028272) (lf 175926223028272)) (lf 7315693605)) (node (node (lf 7453250302387237781643) (lf 9297843639466133225488) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 113263388508236) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 129753378816036) (lf 59928551710733) (lf 59928551710733)) (lf 1067481769849749676)) (node (node (lf 10403094675) (lf 8264916047727113371672) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 9298113881832055013440) (lf 64324987412501) (lf 64324987412501)) (lf 1744981) (lf 8523833459)) (node (node (lf 221195) (lf 98966650126366) (lf 221195) (lf 221195)) (node (lf 3825541145) (lf 1004407181917274154) (lf 3825541145) (lf 3825541145)) (lf 1810587) (lf 3293455))) (node (node (node (lf 11208351879) (lf 3424597) (lf 11208351879) (lf 11208351879)) (node (lf 31338833174537) (lf 98967589650476) (lf 31338833174537) (lf 31338833174537)) (node (lf 112713432342661) (lf 107761535320076) (lf 112713432342661) (lf 112713432342661)) (lf 7449927719)) (node (node (lf 774698310208405636) (lf 102264245534736) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130303739076749) (lf 2080894) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898132676) (lf 101166478721066) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16577880243)) (node (node (lf 117108257235091) (lf 7527091320773662916632) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702591025301) (lf 138552693194836) (lf 134702591025301) (lf 134702591025301)) (lf 974937) (lf 1711436586065756268)) (node (node (lf 10551960965571011592206) (lf 123155906297886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1531963) (lf 14161576004) (lf 1531963) (lf 1531963)) (lf 8389369933) (lf 3522845))) (node (node (node (lf 110510650499207) (lf 3244397) (lf 110510650499207) (lf 110510650499207)) (node (lf 128104447402149) (lf 105565196386356) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 9002776801278559600660) (lf 15503843527) (lf 15503843527)) (lf 128108541313192)) (node (node (lf 711647915559436422) (lf 9297978747454954586128) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 106114751766673) (lf 112162266251316) (lf 106114751766673) (lf 106114751766673)) (node (lf 131405532684431) (lf 107763951239216) (lf 131405532684431) (lf 131405532684431)) (lf 139104664461525)) (node (node (lf 2080563219) (lf 123155503644696) (lf 2080563219) (lf 2080563219)) (node (lf 93696104703966975552176150) (lf 950363984375562252) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 2023647) (lf 17114816703)) (node (node (lf 12953264273) (lf 6862999535715749363752) (lf 12953264273) (lf 12953264273)) (node (lf 1126002723126591642) (lf 1071986468652433516) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 1827023) (lf 3309863)))) (node (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 99517413499013) (lf 102265856147496) (lf 99517413499013) (lf 99517413499013)) (node (lf 140200686117023) (lf 96766150443016) (lf 140200686117023) (lf 140200686117023)) (lf 1990885)) (node (node (lf 2885804043) (lf 3359103) (lf 2885804043) (lf 2885804043)) (node (lf 102815948431499) (lf 1523770) (lf 102815948431499) (lf 102815948431499)) (node (lf 8560262138234951729288) (lf 8707628904894762926116) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 13429720636300764741676)) (node (node (lf 9731956877) (lf 6715371531134182948888) (lf 9731956877) (lf 9731956877)) (node (lf 133603213631667) (lf 109963645616186) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912858284177) (lf 129756331606096) (lf 114912858284177) (lf 114912858284177)) (lf 1144050111280365750)) (node (node (lf 10330573028832560971784) (lf 100066161770526) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35737953558553) (lf 14966620196) (lf 35737953558553) (lf 35737953558553)) (lf 15101272265) (lf 3285391))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 100066833784966) (lf 9371954888128416448552) (lf 100066833784966) (lf 100066833784966)) (node (lf 12953575601) (lf 6789167508031340363788) (lf 12953575601) (lf 12953575601)) (lf 16443580645)) (node (node (lf 3020038157) (lf 6641539514444890226704) (lf 3020038157) (lf 3020038157)) (node (lf 59926672416805) (lf 138552156323916) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 96768163708966) (lf 59928551661581) (lf 59928551661581)) (lf 1957999)) (node (node (lf 7748434236364146507923) (lf 100065759117336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 113263120072776) (lf 64324987297813) (lf 64324987297813)) (lf 102762974726248130400632852) (lf 17114833147)) (node (node (lf 10671579275) (lf 7084387480700872769566) (lf 10671579275) (lf 10671579275)) (node (lf 101717107974297) (lf 1004403883784994864) (lf 101717107974297) (lf 101717107974297)) (lf 2056403) (lf 3293461))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 26940786647049) (lf 7600959372857044434988) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747289221) (lf 134149814779916) (lf 117111747289221) (lf 117111747289221)) (lf 15638257831)) (node (node (lf 918828891648401540) (lf 123154966773776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1062944631225090188) (lf 9297978767246163886132) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 107763548586026) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566579)) (node (node (lf 117110136316053) (lf 7822257240352062128152) (lf 117110136316053) (lf 117110136316053)) (node (lf 1098979476296319124) (lf 122605076635662) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 581655) (lf 16980599029)) (node (node (lf 86441664369572064459407374) (lf 94569274638376) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11585104751532957909018) (lf 15839420524) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15101305037) (lf 3473695))) (node (node (node (lf 92918464454789) (lf 3178869) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318121808009) (lf 123157382692916) (lf 97318121808009) (lf 97318121808009)) (node (lf 1646665) (lf 9002803822876323872788) (lf 1646665) (lf 1646665)) (lf 7315742763)) (node (node (lf 927828394321764486) (lf 105562780467216) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 105564995911824) (lf 123157382692916) (lf 105564995911824) (lf 105564995911824)) (node (lf 8781650092566125265038) (lf 134152230699056) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1135041812513980628)) (node (node (lf 10671562903) (lf 9372080980121890029592) (lf 10671562903) (lf 10671562903)) (node (lf 101717107859607) (lf 1099000914021089292) (lf 101717107859607) (lf 101717107859607)) (lf 2023575) (lf 140204310388927)) (node (node (lf 105563720712336) (lf 9297969753449839362088) (lf 105563720712336) (lf 105563720712336)) (node (lf 35738356244511) (lf 81372987424776) (lf 35738356244511) (lf 35738356244511)) (lf 12986944728738600517712) (lf 3260715))))) (node (node (node (node (node (lf 155659) (lf 3244337) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 7527091329569755938856) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 8560027915313891016712) (lf 34638576148511) (lf 34638576148511)) (lf 1843421)) (node (node (lf 92919001391241) (lf 3449251) (lf 92919001391241) (lf 92919001391241)) (node (lf 8560118009301034123428) (lf 105565330604086) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 99135164195684672269221896) (lf 127553281785876) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15906726091)) (node (node (lf 44531361898509) (lf 139647641436176) (lf 44531361898509) (lf 44531361898509)) (node (lf 63225878470707) (lf 9297996782744185028662) (lf 63225878470707) (lf 63225878470707)) (node (lf 44535523155985) (lf 129754318340146) (lf 44535523155985) (lf 44535523155985)) (lf 1135041811574325428)) (node (node (lf 10671546503) (lf 7084306415907579953182) (lf 10671546503) (lf 10671546503)) (node (lf 7010591510958326464662) (lf 1004417075643023374) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 729173) (lf 16980385985))) (node (node (node (lf 2483200005) (lf 3391803) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682362613892) (lf 7527172394363048755240) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 864796144299327646) (lf 114358336749576) (lf 864796144299327646) (lf 864796144299327646)) (lf 1876069)) (node (node (lf 11476770955) (lf 3539327) (lf 11476770955) (lf 11476770955)) (node (lf 128654404575370) (lf 116561118134336) (lf 128654404575370) (lf 128654404575370)) (node (lf 15772262603) (lf 97867541135396) (lf 15772262603) (lf 15772262603)) (lf 130307900154029)) (node (node (lf 9731940489) (lf 9297915701458217795608) (lf 9731940489) (lf 9731940489)) (node (lf 1089973376620322962) (lf 9298113878533520130106) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1008921229322190992) (lf 1693418338057388088)) (node (node (lf 12416393365) (lf 123155906297886) (lf 12416393365) (lf 12416393365)) (node (lf 35737953542169) (lf 1004403883113906214) (lf 35737953542169) (lf 35737953542169)) (lf 1007691) (lf 3178761))) (node (node (node (lf 2617368583) (lf 3424585) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663461) (lf 102266124582956) (lf 26940786663461) (lf 26940786663461)) (node (lf 1581233) (lf 97865930522636) (lf 1581233) (lf 1581233)) (lf 15906676901)) (node (node (lf 81000834017446539126980612) (lf 6862945479326081286160) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577771) (lf 1736788) (lf 130304007577771) (lf 130304007577771)) (node (lf 112713566560397) (lf 129753513033766) (lf 112713566560397) (lf 112713566560397)) (lf 139654017663182)) (node (node (lf 3556974613) (lf 138548666662936) (lf 3556974613) (lf 3556974613)) (node (lf 101716973740181) (lf 113263388508236) (lf 101716973740181) (lf 101716973740181)) (lf 121510330671253) (lf 17114816747)) (node (node (lf 156132396138508) (lf 105563719991326) (lf 156132396138508) (lf 156132396138508)) (node (lf 106115288703129) (lf 1044957720908464176) (lf 106115288703129) (lf 106115288703129)) (lf 9224371956932425629850) (lf 3490073))) (node (node (node (lf 40134926082057) (lf 3440993) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061833) (lf 8265069181109560524844) (lf 31339370061833) (lf 31339370061833)) (node (lf 1026937276696404100) (lf 114358739402766) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 9076870068535266164902)) (node (node (lf 9961593089371192508422) (lf 6862999522521609830416) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416572945) (lf 8264979113515059462196) (lf 35737416572945) (lf 35737416572945)) (node (lf 100949364644899552838074382) (lf 97868346441776) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 7852564565)) (node (node (lf 954862087049461892) (lf 7822284261949826400280) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 34638441930791) (lf 14966390792) (lf 34638441930791) (lf 34638441930791)) (lf 1777863) (lf 1139548161054703836)) (node (node (lf 8191210140077751713934) (lf 112161460944936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138001528610987) (lf 1004410481794383934) (lf 138001528610987) (lf 138001528610987)) (lf 1135030266232471756) (lf 3227941)))) (node (node (node (node (lf 1204357) (lf 3277107) (lf 1204357) (lf 1204357)) (node (lf 10773348923201055662084) (lf 9297978760649094119464) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 11732696719620923932726) (lf 6567788562548890320904) (lf 11732696719620923932726) (lf 11732696719620923932726)) (lf 876645)) (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560118009301034107016) (lf 1490998) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 6494001601647080685604) (lf 128106595147913) (lf 128106595147913)) (lf 16040943787)) (node (node (lf 26939175837705) (lf 86871619387416) (lf 26939175837705) (lf 26939175837705)) (node (lf 11289920815357093109778) (lf 123157516910646) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 44535388905489) (lf 114361557975096) (lf 44535388905489) (lf 44535388905489)) (lf 974903)) (node (node (lf 1253401) (lf 92369580261406) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651826838) (lf 14966489108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510288921) (lf 139654889996480))) (node (node (node (lf 11074084997) (lf 3277119) (lf 11074084997) (lf 11074084997)) (node (lf 1324114369164148775) (lf 9298086847040151207976) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1581121) (lf 78074720927756) (lf 1581121) (lf 1581121)) (lf 7047258149)) (node (node (lf 13624270987) (lf 6862873421732043227152) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 139650862661696) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053955576194228362) (lf 107763145932836) (lf 1053955576194228362) (lf 1053955576194228362)) (lf 139104127393965)) (node (node (lf 7674638247921714299016) (lf 6715389545532692463640) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64325255864371) (lf 109964048269376) (lf 64325255864371) (lf 64325255864371)) (lf 1745107) (lf 8389615731)) (node (node (lf 7969822186296669536392) (lf 7379508364282998194206) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3825639449) (lf 1004403883382341674) (lf 3825639449) (lf 3825639449)) (lf 1827037) (lf 3326217))) (node (node (node (lf 11208302727) (lf 3359055) (lf 11208302727) (lf 11208302727)) (node (lf 31339370061863) (lf 138550008840236) (lf 31339370061863) (lf 31339370061863)) (node (lf 11953940565910847266820) (lf 8707691942095406694412) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 7449944167)) (node (node (lf 112709673787525) (lf 94567664025616) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318390243469) (lf 138553498501216) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 6789203553321033809962) (lf 130306960629957) (lf 130306960629957)) (lf 16577896691)) (node (node (lf 5704687637) (lf 98966247473176) (lf 5704687637) (lf 5704687637)) (node (lf 134702322573461) (lf 139651802185806) (lf 134702322573461) (lf 134702322573461)) (lf 9003002018649834406036) (lf 9372081034555501134010)) (node (node (lf 1279072873453092876) (lf 112160789856286) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 833265998702641304) (lf 1004407182856798264) (lf 833265998702641304) (lf 833265998702641304)) (lf 794717) (lf 3440925))) (node (node (node (lf 79791760605869320014209030) (lf 3309923) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318121824421) (lf 138550008840236) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 6567806583544469602324) (lf 13893181639) (lf 13893181639)) (lf 128108474212521)) (node (node (lf 113809185431687) (lf 9371756716550672252944) (lf 113809185431687) (lf 113809185431687)) (node (lf 1369129474381414416) (lf 9371810779537410097204) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 131405532717255) (lf 8707691961886615994416) (lf 131405532717255) (lf 131405532717255)) (lf 139104664576213)) (node (node (lf 2080579607) (lf 113259898847256) (lf 2080579607) (lf 2080579607)) (node (lf 34638307581975) (lf 1004384090159480844) (lf 34638307581975) (lf 34638307581975)) (lf 2023635) (lf 14093884496544365527102)) (node (node (lf 12953313425) (lf 138549740404776) (lf 12953313425) (lf 12953313425)) (node (lf 1126004372998078634) (lf 950373883738456132) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1040479) (lf 3211559)))) (node (node (node (node (lf 80273610948740) (lf 3424565) (lf 80273610948740) (lf 80273610948740)) (node (lf 125905692598437) (lf 7600896320263237877800) (lf 125905692598437) (lf 125905692598437)) (node (lf 140200686117051) (lf 6567806576947399835656) (lf 140200686117051) (lf 140200686117051)) (lf 1594336947366314084)) (node (node (lf 7379454317793767399556) (lf 3441021) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1342130966025822218) (lf 113262180548666) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 8560262142083443769540) (lf 6567806592340562624548) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1941613)) (node (node (lf 10035244958226898321416) (lf 86871619387416) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 102816485367955) (lf 7822284280641524072506) (lf 102816485367955) (lf 102816485367955)) (node (lf 123709085573325) (lf 8560226100085774745656) (lf 123709085573325) (lf 123709085573325)) (lf 17114783975)) (node (node (lf 10330573011789929414664) (lf 7527046288075924013086) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 31339772813337) (lf 1004399484933111844) (lf 31339772813337) (lf 31339772813337)) (lf 15101272277) (lf 3227907))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 9298113868637915480104) (lf 127005875314855) (lf 127005875314855)) (node (lf 1441187619047669808) (lf 9002677717688710758412) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7852564517)) (node (node (lf 1155085) (lf 9371630615761105649680) (lf 1155085) (lf 1155085)) (node (lf 59926403964965) (lf 116561923440716) (lf 59926403964965) (lf 59926403964965)) (node (lf 59928820162629) (lf 134151425392676) (lf 59928820162629) (lf 59928820162629)) (lf 1135037413930401964)) (node (node (lf 12013707411) (lf 94568200896536) (lf 12013707411) (lf 12013707411)) (node (lf 31339638464533) (lf 139650862661696) (lf 31339638464533) (lf 31339638464533)) (lf 64327135043605) (lf 8523833451)) (node (node (lf 483355) (lf 6863008537417445982238) (lf 483355) (lf 483355)) (node (lf 94298575369917379513745432) (lf 1004410480452206634) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 2056415) (lf 3375377))) (node (node (node (lf 13355835527) (lf 3490133) (lf 13355835527) (lf 13355835527)) (node (lf 57728185999399) (lf 100067101294636) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377215173) (lf 114358605185036) (lf 125908377215173) (lf 125908377215173)) (lf 16040927463)) (node (node (lf 918813498284261508) (lf 109960827043856) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 792728653582860428) (lf 139654889193596) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 8117504253868195217548) (lf 8707691958588081111082) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16846315699)) (node (node (lf 117110136283283) (lf 7822239225953552613400) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 138553498501216) (lf 134702322458773) (lf 134702322458773)) (lf 729111) (lf 1711436586065756252)) (node (node (lf 10551960982613777399830) (lf 9298167906335885885470) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 34638576115755) (lf 14966882372) (lf 34638576115755) (lf 34638576115755)) (lf 761933) (lf 3359007))) (node (node (node (lf 92919001325703) (lf 3342701) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716705222823) (lf 109963242962996) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893165191) (lf 6567833605142233874452) (lf 13893165191) (lf 13893165191)) (lf 128108407095464)) (node (node (lf 7600770206283894702214) (lf 8264979093723850162192) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 106114751733905) (lf 9298077846437966217268) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092566125297862) (lf 114361021104176) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104664461493)) (node (node (lf 2080563207) (lf 9298167903037351002136) (lf 2080563207) (lf 2080563207)) (node (lf 93696104730989123407757334) (lf 1004407179904008204) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1826967) (lf 17114783983)) (node (node (lf 15100747921) (lf 7084360464600666636328) (lf 15100747921) (lf 15100747921)) (node (lf 9224227823600260169882) (lf 1099008066416705644) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2089183) (lf 3162411)))) (node (node (node (node (lf 4630585349) (lf 3424567) (lf 4630585349) (lf 4630585349)) (node (lf 125906229502117) (lf 9297996775047603634216) (lf 125906229502117) (lf 125906229502117)) (node (lf 105015911309471) (lf 8560081958509419560968) (lf 105015911309471) (lf 105015911309471)) (lf 1925351)) (node (node (lf 5033287691) (lf 3383707) (lf 5033287691) (lf 5033287691)) (node (lf 129205167038635) (lf 138550948364346) (lf 129205167038635) (lf 129205167038635)) (node (lf 8560262142083443769480) (lf 6789194542823244169252) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 110016824868412175078228012)) (node (node (lf 97316511015053) (lf 7084306412609045069848) (lf 97316511015053) (lf 97316511015053)) (node (lf 133603213598867) (lf 9298059835337991585850) (lf 133603213598867) (lf 133603213598867)) (node (lf 123709085573265) (lf 129757942218856) (lf 123709085573265) (lf 123709085573265)) (lf 7852597305)) (node (node (lf 10268893333) (lf 102265185058846) (lf 10268893333) (lf 10268893333)) (node (lf 4362543159) (lf 1004407181514620964) (lf 4362543159) (lf 4362543159)) (lf 15101272217) (lf 3293443))) (node (node (node (lf 7231862348606289805445) (lf 3178821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 126456052383911) (lf 138549740404776) (lf 126456052383911) (lf 126456052383911)) (node (lf 12953575601) (lf 93467883945996) (lf 12953575601) (lf 12953575601)) (lf 15638241477)) (node (node (lf 5167521805) (lf 8264852992934283558928) (lf 5167521805) (lf 5167521805)) (node (lf 59926672416781) (lf 139651667968076) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344237589254090412032012) (lf 8560081975002093977638) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203773485263)) (node (node (lf 1220629) (lf 102264782405656) (lf 1220629) (lf 1220629)) (node (lf 11363446580124630417428) (lf 123158724870216) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 134705007239381) (lf 16980599027)) (node (node (lf 12550660251) (lf 7822257243650597011486) (lf 12550660251) (lf 12550660251)) (node (lf 106115288719529) (lf 11811840048) (lf 106115288719529) (lf 106115288719529)) (lf 1728667) (lf 3375385))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 57727649128485) (lf 8265042159511796252716) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377182341) (lf 7674728317161321299980) (lf 125908377182341) (lf 125908377182341)) (lf 16040911047)) (node (node (lf 1171471) (lf 1179664) (lf 1171471) (lf 1171471)) (node (lf 1062946280693858444) (lf 9371765743541136310324) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898083468) (lf 127554758180906) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7852679253)) (node (node (lf 117110136283269) (lf 8264979098121896673304) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296204436) (lf 1004379691844468744) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 974871) (lf 16980599021)) (node (node (lf 10671579279) (lf 98967321215016) (lf 10671579279) (lf 10671579279)) (node (lf 11585104751532957843482) (lf 15839518828) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 16980386013) (lf 3490079))) (node (node (node (lf 110510650499205) (lf 3252619) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104984289445) (lf 1474612) (lf 128104984289445) (lf 128104984289445)) (node (lf 40136939708425) (lf 97866467393556) (lf 40136939708425) (lf 40136939708425)) (lf 7449960491)) (node (node (lf 927828394254614662) (lf 112159850332176) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 9298167918430513791028) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 8560226095687728234544) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135041812513980596)) (node (node (lf 10268893319) (lf 92369580261406) (lf 10268893319) (lf 10268893319)) (node (lf 135802102669479) (lf 1004399483456716814) (lf 135802102669479) (lf 135802102669479)) (lf 9076798002143725928598) (lf 9408965512754617893054)) (node (node (lf 123155906756752) (lf 9371756729744811786280) (lf 123155906756752) (lf 123155906756752)) (node (lf 69823350956091) (lf 6125057697579801018376) (lf 69823350956091) (lf 69823350956091)) (lf 1585320401457348696) (lf 3309867))))))
set_option maxRecDepth 524288 in
private def p24313 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16342e785fe9ccb1db473285fe9d4b36441f94ea387f610ca750c3011a853a7e0ae854e9d3b0c441c64e9b8a62171a74cc72d1cb53a5e0a381ca9c7319041114e1b83661cb420581cb1c3638e26a3c72d1a8e34ba74ac5cf1cb137c62978df09d2739640b7886d03ae1f8641e87e0903f221c40f4e918b9e163c72c81991d1f219c737c8870f85351e6a38e5a9c5338a40eb4e558806395472e4e259c4a22723ebce6f0fad3a363a387450c493a2e0198161002a036a733c5310e8a1b623efc7df1cce10d2744c5f70e92108c3bf4e878a5e17842a74e858a5e153a741c4530a953a0631d86b29cff14bc2a54e7d90d621a273dc1b7039539e60e58e778f9a1f0270fc1b302de387c0eb40979a9a066204ac0950016025a71bc52d1c6d39d618883ec9ce71ccc3ab4d0586023412738c31107e139b62f78e6c9cdf227c4314e398bde38e2736c5ff10c6227c71cc7d7113a38e271dc5d91c7538f62c4852d1c7939ae2198e6990d2399e43588389ccb218c731c89f11393986188838a9cbf040c0e44e5d8bde1c44201876c9cb717bc388840d0ed938ee2028e3a9cb3163c2ff4e578eda395644e889f1ca720cc2194e5183721ccc727c5f102f20c0420383dd104e22543ec81d69c9b11bc24f4e4b9aba1d5a724c8951125391e2f883fd0372075a722c89710aa14f2721c7571aba34c242ac88710a9390629685830a7a359c6984e3f8bde1cb4710876d112622544504e3d8a7a0664429c853112a1f0271dc5ef0e5a388444988950fb2228471cc1d70abe1db271bc53d10aa221c3e781ca9c6b1d5c2ff8d5d9aba224a719c6db0ead38c643587de9c5f0fe40eb47cd912a1f32716c86910d62222715c4011a6638a62198e278fae389644f88329c47060438c838a9c431cb43ab4e1f839638763eb8e1b913e1f2a70cc029041d385e2f084530a9938561d9859503351b0e05386ba8cc71994331857e87971a3c361437f87960dfc6f7c57f0cca37ba709c62302760c92708c61f1c1f013c1204e0d8066036a705c8890f8f21ac3e34e09814e0352703c8090fc5381632485490e0d380e18480050421380634480a7059a0aa26f6c3670caa37b206ec65d1b9d02c605885c681b3036400680dc9b3f19843478d9f048537fe34482a49bfb004412043818cb21b541c087790e3937ee32486fe9beb19fc6fa4df98cba09e43ca4df7815e13c407a80530afd37d604e82969be710fc17e4df18bb6153a6f7c05b048137b6124822e9bd702b41534451897a11426f4c6d30645379e3f687e29bcb132426985c69bc704dc6f0c03302c1377e05382a29bbb0b14154469b88e6005a33dc67b0d35376e2cc857e9bb318ec3394dd7807615240b34dd58c7a19ca6e9c6830d6537460e181c1002d373e02a82429b9b19f414b4dcb820a0ba26e4c1c107e136de32b8db69b8f191c3594dc590fe21d26cec4d108d122362cc854e90ef133c26285c69013223440447c983361e963d287c890e3016c2bf479580aa090234ec69d10e21e546ce47a38f4621da3f6c88d0fd9370e01e864d044d1fc632b86728f331e643f84dc1806a08a26dfc2ad0d7536f601c8dbb8c9608a26dcc05709ea197c23d4db78ef61b0a3fbc7f70f2a200c1754db58d6236ce34286870b8d36c631280170476189400b871b1b5f062c1c74dad8c8e08a26d5c64b0da608a400783229b531b4c37f47f9911e1fe26d0c26f1b4e089430c861b1b41369e005800d0482187c153480f8d120a9a3cec79d101d1ec66d287b08f7b00f432684648f4300f4326846682a305443d087bc9b4b22343fb4da38d121ad2405c88f101536861208d9f80220a9a26fc56b071d136626f85b109b136763fb82969b371b4c1924d99807a19341124d9790ea1f9e43f87e69b2b1a4c05982a89b2704dc1924d91815a1aee34782a68d6f1adc30d86ba9b1f011c11847b78f6e363644f87d69b17195c69e40fd8c7e19c207dc0fb002203f26c4c6d3069a1c0a6c3c3b1073e0ecc48e495387460ed44a94d85808a194c1184a35947e1b8c51a4d83851a0a1432086709b0319c413f863b05b935fe05985c69afb1b4c31e86fc9af71a241554d79886e35de4428887106d19de33b89ca909321ec4244d758c92119a33bc66b131d19d633b86190ce935ce2f9852f0b2e15fa603c253048e301a6b8c0d70bba080a6abc5f51aad35be34786c496eb2dd45bb857e9adb1a441534d6b8e9a1d2c312468d9a7e079c0de8016894311c42398242893712842b3849a8d171a3434585c69ad316840d74d6790ca359644a88529ac7072442a88870f9d35862e781c90bfa357e3e68d5d912a219225fc4a3097d356e2fb857f0ee6171a6acc3c902ba06ba2acc55f0ab21db228ac5f508de129428a84f89aaf11bc27e4d558e861d9a6a9c7490dae0c926a8cc0d1836095c60f46c98d1e0aaa363c6c90c3e1b1a6a7c19b1a9b1f5c44f87be9a9717c40dc873903b235263b68d478fbe21ac4524d458afe1c6c3124d43836e0f721f7c6930b8d0fb61f785c507d9350600682a69a7f060c0dd81e69a7b18f43384d3b875210ca351c6a30d521892699c5f1036634ca69cc6a50d56189269bc30106e534d62ca83a50e4934ce2008d2e9a6317ac2c185c90bfd34be0bc81d69a5b172c28884be9a57029405485c69a5300e41144d27826e0c8a692c03301ad) (q (ReplayFast.packedGroup 6 0x171a6acc18b1ab122964528e3103b53de67b988509e4f3a0c2298f269ac717640a48d631d7d3dde0b781b303a93dd62e785ff0366218c7b9cd8d03a93dc66b288650bfd3dbe29d8d651edb21942fe41838306005a7b5c70b1ed31cb42f74e3d9e061d5a383c64908c91c06383861d0e01216e2c486e30ba214f471e8d650abe216a7b3c739080e35227b2c3f903cd3cce2a987bd06bd185e3cf86169e4b17647394ef38b2a052475f885390a6065a753c12100fa1a326d7c2351b5d3a4601e864d0451390e6c688630bd9138e25184e29c831f3443c4e2186220e1a70fc13f1d0d386e01680310a9938660c58d8580a215fa6c0c6db027e15426b0c0390aa135660c280169a97360433a4c07874e3cca4a9c5d31e49227e2e68e42912b176470d488f8bd63a42443c5f11c3d1a362fc868c910b17ac6b0487f83723bca43dc5c91c8121e62ec8e9690e7102c6a5486f8c723862435c5d91c4121862f58ea68cf718a433d44518c66114242fc3b112a520f61288c068edb09646c246038b3635620ecc5f103b117b62f5860289cb17b4272453d8a5a14f229cc52d0a7118062f586008bdf17bc3b641dd8be207720eac5f103a9076e2f881da8edf17bc3b7476b8bde1daa273c5ed09cd138e2f684e2905720f4415481b907a206a3e9c86b0fa51e5e43f87968f5721fc3d547e5911e1f9242ec88f10e5213643d884c8f7321ec3dc484b910e221240bc887102d1e6e44a879a908b22544254815912a20522d6c89f0b59209644f8824906320c442247b590c21ed23d6c8610f5920be43c882e904721e4411461790de185a2d6c85d0b591e6e42f85ac80131e6c00447978f2e0022773c73903723b9a7b1c17903af17c40eb45fd8bd617f2741c5990bc23a0a3b8c5ef0ee134d63878d348a97178c2a54d898c9636226d5c34d1b553b6e3308d6e8db314c436c413d8a6604f22a9c52f0aa51536297854c8aa314bc2a844f98bea13e227dc5f509f513de2fa84f689fb17d427e44ff8bea13fa3bfc5f70efd399e20f8eda9b431c4c73342c38586368269fc5f91a7d079e2fc81e69ec311c42bf4f5f894a136a3e4c7c910d9152e29786f50a953d762fa846f0afd371619d833d195521a63758868908337144204f5b8bb239ea7acc6eb1eb139660d98d4690d314b42ec88689c8b215c44c48698eae053c72247c38bd63964434886710d6221c44487c31e553a562f58e949d7f16542ec8ebe9e5716541da80670cd63caa7acc5d91e4917fe2f585fe9eaf0e8c38787249eab1ccc71a4f539cf20652779c16f1de5224e385872d0bb21b9444987569ea3220c3904f4f8be205bc0eb4f4d8ba6052473d4a6b926e05245354ef78bd63bda712c13f1d0910c671284308e831d0439f86249e9716d42e28766908f221c4234f499d1e06523eac83d0fa93cae795819a94cb140c5324ebd8bde1ce475e489d913e17bc44e876c901b21fc4064f478f9e39bc0ca4f458e7217bc20487110ed93d0e2e787391cdb06dc2058e6d0aae3d062aa8d489e7f1ce42048ea09e7b04ac26a4f3b87463ce638787269d3f166c74f4f37819e005a29dc52d0a753cd605f81cc9e67051c798cf0108713cbe0a385d30dd238f2796c1491c793cae2af87269e531f3441a4a618cd62982768c5d71da138de2e98e369e4f1d8426c4f25829e38da791c03902c53c860a781ca9e3f16d43b34f0786b63c1c1ae4f1d866a072a78dc8110f3f0024430879e9df3108477c4f198b9e06cc749c5f11d253a7e37c8e9e9e2f070c35d4f1582de0662755c52f0bc63aaa717c5f11c5d3c4e25485c69c5f1c242af8e2f07153c4605b812e9e1f01840cd4f0d827e072a785c31106b534be2f8840d1a5d3c26296813f0a793c1e01c822490af21ac42b47bb907a1eea427c89f109d3c163a18e70833b00ac06a4195833a155c0ca4f038b56168c0e54f0183323bfe73788369dfb14b42c3814f0dd2174c29e4e838a5e3a0a70bc52f1c2d3bee41d84389cd317ac7538e691a753be61888eee9d5f17ac757454b88ae152a446c52f0bc61be44464ea58e323a947444ea98b123aa274fc52f0bc63a7a6a8ccbf04da354277bcea71deb21a4435883908713abe7578ea69de71ccc3858ee69de305240e54e298be238a2777c3bd1c453bb62978e9e91271c941c4c3891125389e1fe816f0866389c7234eeb9c9220d2774c5d9028e3a5c73b81989d4b1d2421081bf1d4a3b6a773c40b1a9317bc6a44ee5875e051c3728ecd8b2a3b32771c5950bb214b40a486e30a7a3b8675a87249caf17bc72b4edf8e5a3b6275fc52d02923afa76ec15f02ae005a76dc5f9031206fc0f34ed98dca38d276bc1b71d2d3b562bd857907153b4e2f187669da302fc0e44ecf894a171a732c5eb0b9a1cb47324ecd8332382c3924ecb829e174c3748e36871322544414387870e15f41c44ec98fa621ac44c4ec78e663b1637287569a9335240eb4ec38b6616d41f84ec18a5a3afe371853c8a9f14bc37c854e9d7b1c2c1ff8e569d77389421a4eb98b363a1a75bc4211cc13ad66b288829c7f1c2c71f4e358bd616342e68e34904f22544134eb38a5a112c29c481d913e207242dc8830e49158644f885b0ac13ac638987170c493abe73484369d5b16ac72d4eab8b36153a41dc83d10753aa60a481989a8f17c42068d469a6f1c3c1cc8d369d4f) (ReplayFast.packedGroup 6 0x3d2855c21b0dee0d6a854c6470449429e0018298a14b1eec43650a38c96088a1a1c6e906853f3e1608c989a0700d411043cfa0fe0f3a652cfcf03a9311615782b3056232946819031188942866958fa49edb357c0e6481b8f9a3db21a1cefd029e216440d8342a13f1a3c152509d80ee005a84dc259191d42668068ed684fb09f41105097802a059a84acd2b20c60352849d093074a0e6449d5093927a0ebc5384ecb8b0e3b2a848c6470445373e019816683a319846e741c7838e16940e8508f8b9617f2836c06320d9423605380d6a117163c28980630bda3a3c7c150898072154a843c039007a1532842c61b0d89420e12187170cc21dfa814c1790e1e16342069029201340242ff507d909639bc83e4e178b323a0c70b86db027e408a840c595033141f62ca907d1a6941fe1e28a7ea0fb38940cc50778b2e176c83a86d31a4e41da811c70f204541ee32186fea0e739fc8398e84a0f306fc0ff50778dfe19242a650759d0a39fc09b907380760582838c5b30b6a0fca837c663048541b605f850f023141ae29490650a4d41a669f906903ce1a342e1847709f141a62bd818709f2419e2568016a0cb166470b5063806600dc2a650619ffa19c282fc07d00e6005a818c0352061417605180f890b7052442d43758eda0dd282dc58f0bfd416605382d8a0af10540df83f0a0ab34d47168e949ef305bc7bc505388ee03bc27c47038c461c0a828c6eb10f53dc62e48f70a09f05bc34e504d90ca3a52825c173111d412601580d69dc31b6c7664d378b0e3b82410cd3710423f0a7a2c1c10645060e0c381829e7f3cfc41388a11e89408681083409e5b174c0b98f2ca08f1a5c3ac504583663d3a821c59500c63e0a820c149129d34de0bc8d36904338c4410503f8dca3d5269bc4071a6d206629e8819068140f634c875895f31b943718af8a06f40dc81f903d199940fe15782bb187d40f615a8c42a06f328481b8c98a0770abc15e8ce0a0730adc67d5037856230e20c6c13303191026204899d08162a12204c409081a267a4b8c58d12e1025e0b780971e9d40d601d846892e3161c2ca89708cb7196c32c857ea06722742fe50318c8e0b54114502f82e60662816c595109639bc393855f03310a4e04e8292a0570b3440750298b4a168c6a4502785e20b7a812c29f0c49408e0b98ecca043206c445481990ae2062805c6e315b91fe63fc88049faf06dc2ec81cc9dcf173c2c68fe29ac7173c7eb4a4b8b9e21846af8fd6919f233c525469d828e223a318c67d0c621a72524c1472015233e467892a9267104c1888ec2919f2924467893294df1c2c0b78ee6919f07cc0fd88cf1332358c3c38a6e913b22744314d679ace3bf280fc3b502d301840ca416582d2003c0b24f798292223a535c6e30e49295e32e8242926724cc2e98a49088a11047bc893714d629b4698886510ce1f346b28e6f1dfa14f47de8a550db6295c7918e7b14b1404e37187569ef324dc536901314dd3bce7928e490fb1397e0b781b30b1205242e988530a7a214442c8d8d0faa397c0ea4d4d9c921d5a697cd4d1a5d358e0b781b31ac63afc77981031ef140760a383af111d406e0a39019872e223a80bc03501a9405605680169f3310647cc501182924042809cd3110ca359475f4f1786221d247fd871907da3c5c3bf4dc78d12371a808c3a510b5403e7ad900d9abe3a52805c39703313c3e1da8f0ea0133ab44314fbb8dca3eea803c64b0df940162e485fca00736347e150018d2602cc1534e618ad615a42098e609e0b06fc7824f2386223c141ae835b026a3c8a7ffc70b0e493ff6336866f0c493fee1888ff98e920fc2534c0e303a924d64338e6f10c620740b98199033604fc02f835d051a0bfc1158374926724d4499858f14d124d62c4858312693fde41887ea9feb1b0435f86249fe719142324d2f836634ba7f8c1b303ad3fbe23d857e9ecf05e47b34eb59d6a1c827f6c7330b593fae38086eb029e322a62fc44b18bd3fa631e8d3d1fcf188437f482b87ba20ac44d4fe59fae3f8e6af85fe9fc339f42ff4fdf8da21bfa7eec0a301a93f6e1cc87249fb31d243bf4e3d8f9a392471e44c18b4e13027ebc1b30395138e2e184da88db11b42714fd581de005a7b8cf710a793f4e233864509b53f463358f3a9f9f1f5c2fe4fcd8362079a7e5c31d0db13f262b3857b035d3f1e32684689afb0d646be835e9f8b112424e4fc3880e06e47b14fc188de149a7dfc04f050d3ef60b983a51d513eee1d787249f1f00dc23247539c8a1d4a429c8530a7912362c986db0aa611242468f8f090d3ee62ae819a9f6f170426e4fb58e3210943bf4f6783723d9a7d9c04b01213ec60488faf802605827d6c72d11493eae3a085c69e131b6c7844fa9875e06647d3c55f0e493e9601980d49dc33bf43748ee09f471c5418a86d89f4316ac2f74f9f810a116424c4ead9b1a398c7568d2e9f3b1b6c7424f9b9142392479248938b2a224a7ccc1bf0622399c1f883ed0e9a37aa449c3af11253e5e396870b0ed53e560df81e69f2700b40484f91802a058272dc6210df9382e7c18e0b1a69229620688a51cb53e3e2ae871f03353e3639c8f8b8e1617ba712c6db1c493e2634584f3095d3ce61d28f389f0f11bc27c4f858952135a7c1c173074a066a7c0c03108c53dfe2b581e69efb190c3594f7b894e))) (q (ReplayFast.packedGroup 6 0x80225cc5b90b6e39c2259cb9d1786091c5d441a1834215dc25c8bbd049209842594577834209145cb8b99049e099c5ca802716c112e6122824704b609745d3802716c912ce12281a1174a009c5b1443f847e08f432e804f16d50bae027823c859f093c5d44119848a2f0c5e6826704d22d9c5ed8027809e197412040238046110413c4023859e084c5ce8279059e0bc41568027085e084c05b82d7078a046419480230fca20141758dcb178504660568118859f16e42db84b907e20c445e985f9059e25fc20689e085db1c447b341198bea17e4866811905090bae1758b7e85d31f8c404830a847708ec1c642d38bee17e454a89a108162aba166c5d90e6639b2118c04504610a5e022823284f317dc2f98790823f10bc3c84119809603fa013c2ad05d204645b98329004e047c15682e902322dcc194802705d610bc2f985f90405047e08082ec804f0ab440388030fce3694437820b041a000c00e80270c4e183c31786370c6a047c1668297176e2e2c5dd84d10a9240d208fc7f717e504662b985750bee17cc2bb856502322f0c08f82c516ea10fc3c8411f86520ba45e182d30fc6369408c82ad0bea17e413c8b77176a43445f58df5023e2e0a13cc43f0bee17e4259842c823304642dc85b707f209e41f983f106222f0c16382c50bee17e42f48613135a25fc20187f88c27103420086128bd317dc2fc89e1152626748138405150d09e608c827917860b1c16285f70cf62a843f5867b080a2a5481385e88fd719ec2fc899e8cf717dc2fc867b0fd60ffc2f487f9a04e26823f5c5f70cf617e44d6467b88160ff4309c9f1204e2aba2a7c407154109e65e182e9055a0ca42fa85f90c260b4c3f187eb0fda36943d1854f04f237d42f48b8105e603ea13cc2ad0bee17cc13c8bb90cf61b2e3a8878884f317a41408279175e37b45d145e98bee17e44f189f1081625fa169c2ad10de082c106801d004e18bc31b86350bd21fdc1698b7916be2dbc3658b7c8fef2db45c98bf717e21b2e2a484948c2743445f045e997e60b4c5bd454f97be0b4c5b9411f823e03ea25cd0d313c508c632a8230896717a421540e3935a2b0c07188e2881317e420443d78d4e189207bc0a301ed0ba608c8b9c859f17dc4f8411982320b245b9411982322dca0edc1b30b9e072208cc2cf1786084c2fa82e90232076c25c83d70a9e12cc38588730bd2231c09580d1023a28545c38505142d17a62dc85b71139153e1eb902909710f5e2fa85f71462232c09580d1023a0f5c51644b98bea17e44c588b90256034408e83d7131112ce2fa88c5141204ac068811d140e0f5e2828b8683b7046417482d50426087c10e85e90bee17cc2fc85af0aca28f44c688c90256034408e8a2b17122d745c384b7096612e40d98b8508d21c2c0ed8a0d081a3d8c3ec87cd0f360724396813f0a9e28ea0edc5f90be626342fb8a3d0b7216dc439889d143504661748bb30426184c0ed81190e1621ca08cc1b90bea17dc2f985770aca28f4518850b0d9628443fb886310da36343dd81d903aa04641fe83d702de017c5128bc912520ee41a581ae8fef17dc2f98a3d0b1a17b2365c5f70be628f40dc84070b1a17dc2f98a3d0bea2d1c51841db842617d42dc85b70bee17cc2d7856503b628f45188a210a160fd41f9831106960d341fc8a111d0a05e43fb8a3883b70b5410985b90b6e17cc2d781db14360fd4188834d141a1d9c0bc8fad1475076e16a82130b7216dc0ed83f907e6278a0edc5f50b7216dc365855f0e22076c6c688630ff2285c504889d86220fd23fcc5550a1617b2365c5f50d96285c28587f9143e1734396889d0c011fe62fa8a170a1616dc2d787670df228642c685c9168e16ac81946cb8bea16e42db85af0aca0fd4188834b069a1d9c74286cb145e283c51b850b02f21fde2c190050fae076a365c72d1cca155c2c188a51415184e2fc821312fd0ba610982e9024e230c2fa85f912fe038c4f442e99766027416a82ad0bea17dc513842f0fee04043fc82e90cf2184c33e867f100e2fd43cc8d8f175a198436547f79766289c217809d05aa084c15688c302122db433e87f7052d289e2f985f904060b54109821f0b6e17dc2f985f90b5e04ac0688201144e0d4c3b3878c944f15cc2bb8565035e057481a849917be2d9c5ec8bd7090212dc51350d38bee17cc2fc90d28ff31fe417450d393e225fc7a189eaa1a317d42fb86c6a19f19843ca40238046082a866c5f50bf202b402a80fe834306845e88bbd04be2e625e3c337196d06860d08bc704c62e5a0d0c25b04d22e820c6c1a10319432e1ad854906b1432600e820e9c87026c72150c78f7a1194018828e9c8719fc17687f98ff20a5a035c06b10621eba5a3c0e30a16390c0ec4b3d967a2cec2848b46967b14142868b3ca18b1a0c35850c388b613527d5c5e51f55125624a863f0062119a860c58b0bd942fe02a9082a17b173c73585fea177310c65082c119f542e615282ab014e0b7a85bc2c9006a036a85ac5e30bca11a284dc12d0a4d3036606825f04a609ac5ff4c0da13609941268c0ca137426c60050b399be32cc1578cf898b332cc62c82bb19f142c646f80bf1575298653089dc9f9f0d7c09b8326856b0ad47e78c3f056e30e27e7c2b91f9d0ad662d8cb5056a3382857c00d002a058a856c00b0026058a0efc1df0156) (q (ReplayFast.packedGroup 6 0x3bae01c8dac9d9b084c1af4ec19f9e0d6a75bc71b0e2a34e2738cbd300f60a3a736c4770afd08f611e823f00b2198a732c5971be21c1c3ad4e61848201641c54e5394de2caa727c0b30555390e2398a309c7701cc11a82849c630a3c7fe8e0a9c571be45da4e0b851e0a1432e8d3c9c0f084c8134df5826e0fc26f6c5871d811a1e32286870d6124b61da892c9bbb191c1134ddb8d121ac26e5c5690ad60e2a3a7c6d10e9d36f6239807b0939368630d86230dfd3676606907a9b1f05bc1d7870b1d9935fe30d86230df9345e399872d1441343e1c3838f030a0c9267fccff05b12ebe1438baf051d33fe30d90b897d330345f44cc982de29a2627c5650b8d31063698bba987b190c3228552981b187431186b096fb17c45be4a1b9ca2286a5fbc6e5179d2fd6282908e81d703ac7ea4bf3853a0fca5f8c69705b52fb6325822697d72b442058a9a97d3190c37e4be7874a1c3c425881f1a6a0dcc5f2c6db05fe0d725f0c5f508de28c25e9cbd3051d2f7e1d6890a97b7357473944df8ad2137a5ebc8c504262f4e7df809097a3102c7c64bcf8b1a17fc433884b1cde3ea25e6c3a520452f2624e8fc109352f1e2378806978b1c3c7ed4bbb8c961bfa5dcc4fb09fe11bc2954bb78bee1d246bf83f295f71b8c3728afa976b3a142cc8f32975f013c12147038c361c0a5d6c6e90a792eae10d835e87130e243914ba9886638a441a85ab1c923b125d3ceeb08692e96005800d01e92e8e2ce851b1c992e767758438972f10145ce8d8d1cc62e5a5d0c2e508712e7e2028e290b56395a260c5a309812e761d98e5297331c6c23a8d72972f10147c585ab1e9d2e563058d1c9727363473181d90b563e2a5c8c69916552e3e2ca83b30e4d2e2e3058d0e97130eec1098284970f0aa430d8228970b0324066801697070c5c0bdc17b02792dfe0bf805c8e5333d467e853718f501c6239805c80df127c24c863f08d10006037800100e11c8e39185550e512df60dc8fec8ea7161c3a94b7b86be0d64369832696f314747c349998d3226625bbc5cf20112dd60dc8e4e96df175c79a4a4982e629225b6c5951e1d2dae2ca8e0a913f1bac44f48c5878a23125b4c33b178d2d9e157903896cb16647cf4b6388423fea5b0c5951e712d7e2ca8f8296bb06cc71d43db8c920f6a0c6c04d03192d1e05390b684fb00bc13e4acb815a0a8a562c3b91cc11b5e20f8f0488a3009422846d58daa188c31086c50dae1dfa561c5830b923dba3adc5970eb52a561ab8dbc8a9716642a54a878e720ffc7c54a3d8632368251cc2ff07c20a4416d4a37873e38aa505c587144d20a60a78a1887bb0f7441488271c62228450547df8fbe076227ec4fd09f611dc83348a58622086c10c88a4946314bc6ed44ef89de1b12517c5c7015e3e22516c7191d6d28ae0c0808d0c051fe63fc835e944f3d642d58868944b06fc2fc87430bca171a50cc5c90b063f9250bc2a707e528562cb85db1cfd20f668b8cff049e33223a9c6e30ea5092e606824b107a325412e8c12941706e42f7c40b0bde27a62af81d693170f942e34989a1720b62464c7191191232e6208c4f056630f2125cc0d183e328c1258cbe919306042bf48c783120e3a462c21305e20a3a15bc2bd056e0b046758cd51896029c6ee48b987664202452c387046a08dc6e88d6b07e12276109835a900f03ac25684f88ea717443a9853c8eb7176c2a643db8a92119a1ecc3db0b560f623aac7550b461d6a13cc27900462932402c35f0c861fe61ac86d30df909e613c86270876029c815860e8c4f2f0c3138bb28fef00dc3228d9c8fd72e3c5f2853717ad09e622382788fd30d2c1f847e385460a9400685b68f1f0a9c1fa467b814e40aa317c04f011d189e1578b9c8c1f2f7c5e182bd173917a601a90a88b6f186c11245af8c8215de01a82248967048c07d44958d9a0c3a21dcb7308762e7221fc25f0576277221dc2bb178510263d587fa86f706e47a74353805e08921a8c31108590b4e3d687e8859f187c35a4119885e09e2013c2b11c85008e08c80230bf217dc220842c8047008c1678627004e046416982e10b7216dc2d785e9081218bc1f883f3069a0b2c3b342d385a616e42db85f70be617e42d78565068a0d4c1a88e8506f60fc42048bab17da2e44128825316d22fa424a8be70a6e269454c8acb1e862b121bdc5f70bf20dea169c2450bee17e411f823d0cba013c2a7834505a60dee21d842c85a716e42db860e82330b4c011862705c20ee408c42d385a60ef42bb42d38c4e0b8408c8022804f189c170802309660914013823f047a197402782d3174209ac5b042d3848a097c12e843e804f0b840d0824507720dec25c82d3173e097c12e802684230c247038210804f2fa40138b688c4f189c13c46378cc208fa317c5f70bf22b5c4d5840d1521189e2238bc28c270d141f842cf8c4e0b3a307c3f10812183a2a7c54f0c262daa307cb6904d62fa22a7c26b04ce2f42169c54f0bee17e455782d30972183a313c7510bee17cc223878e8c1f183c4d084031339183e202840d150d153e2fb85f90a9e2a84202899e8a9f17dc2fc83fd07fe26b2204c5f70bf210244d6854f15250b3e011860f023304645e182cf1799184e134826b16c917a61228bc5179e093c13382690bd1183e3a885f70be611143c645e9887e2eaa2bbc5f30bf2) (ReplayFast.packedGroup 6 0x3bb286ec59921b91bce20988a506220fb41c3835906b608dc11a8edd0df61bcc1508624914b104c452519d8d220aa28cdcd09196e0cac68a51999df207f28cbc59507661c928cac5d90f9a39247ad91251ce5464e3e588911eb63c94892c13f22494646344868507e5463e27b84fb08ee03d26fecdfd0d75463664f8cad04a6324a85dd18d21760aec62d518d85820af46214c39996a30e485d4fef8cc63fba8c5c71106ed3aee34882a48b97172c2888600950f3aec5435189826a05821e7c3cf0799461e38c877ea30b006c31484bd2307120c2265181859636b28bfc14f1869254e0db89529bd71a246f5517d8292025a8bdc16f20391f5e7e187d721b514a6294835ca2f3173c2ff4e358dc638d2730c3870c421c54730517783160e2a8bac149110d45ce0dc83fd03b13f2e22283cc9c4f0e9c713417b838205ea727c7151f951a1e26286868d271a4c727507d874a41f284ac52f21293ea62ca8fa89c2f0e9470b48538b12214a5edc5cd17b6423a382c34d0da61c128b8c5cd1ab917be0dc8e631b1a1ce42f74d4982f235228b7c0ad21c145b609f887aa183144c860476f9b1a398c3b787710b5627a28b5c64b0e0945a616d8ddd05ad30e615f8c389d1f3a3c0cb51678d121aca8b2ca951dd61d9a878cdbb21e208a28b1c72d0eb145863958756a2bf14cc298832297570f145d543a180c20e826a4c7111a910e861d0819a8b9316342e4514f8792453a5e3c51d178d45761098358a2b7294410989f0a2b3116c7465007834a0a32294d00706b1124e249886289b3137426c84a50a51455e6918ce3056633f28aac0771fd905ee18d817aa2a701e46b45151894a13ea5d6c6af0ecd17262e48bac917305bc45c4d5d9aba1d622d2c3fd0b4944762998531064d252e4a5911d0b49453e0468d68a29b017c0d74ecf8bea3b3a8a5c45d0a993b868328e83027e3b828a4c447051d451e25382a6a28b0424632514380be3fb274dc6251ad63a6a8a0c3b5074a281a09ec31b02793f8e77c87909d6b173c7f181da8a7b3ad429e513f88ea15fa6b3cd671a6144f60a4853c9e5f05bc1d78f2ea27734ac06d51398db63ffa89bce850aa616643de414b8b92052c3748bcea26b0e9450151339cae44c65828432a25f04dc01c816687b700ec1ed512d8bf61e427f0c13f1cf51c1e2a687071d0920e67f0883888030ff42004ef787623bda5c1c6a30ecd054e0a98b82a257218c6c68d33151d44a62d0815b21b92c1641a87cd1e0510062008b04a24f1be45aa51258db62d5287dcab90f9a43ea891c1b31c5144863778fcaa23f087416b511d880224f288dcff50efd3b4e37c8ed29c57178c71551198dca445e4258bc4a22b414c6e851138e3210847ec83911db60fda888c6450c8639fa887c03302c5443673b8f14a2171b6c2a85109a01a3f5a883c61f0d6539f64448e7d21b5332e34b88cb05720afc665510588ba135a6a7c16f1a9e0752881c6e31ea93a66291845309ad353674c8d4d114144063798fa29d2717347494a6b8b0e29aa7e8c5911fa143fe21a8f29039943f60b7817912b12e0e0e08b829fa73f4c26b50fb8bae072a39dc5d7018a07322dbc035014e0b242db82a687b31e7c1ef83d910221cec18650f987fa42f23dbc7b703b143de2e886e31ce5141e2838432a1eb212c36d8fa682a304c40a850f38df643c622d85528db31bcc36c50ef894a146426d50ed8e3e1d52875c29d07e905460a88810a1d30b9421a50e78ed240d2717cd8d1c5d43961dd8a2ca1c702f40e650d187fa4342870c05501e9437e83180d6a1bb116470d9063210e00fa236c50308d9436e2c6908e9bdb17446f650d985ce10e286bc4530b321a6c03a8498a1ab0ecc04b50d3827e292a868c733174e1d5a789cd591ba23c4a866c3b3127542de22d8a14a1531c042e085b31fbe116c32184d4a11f17342ff506788022a4277dcefb11152ea641d88588b4b1b941d48433106e212c7d38ba90b4a38a27d3c5571f4d141e2838e28a07b17dc38c81811fb213ac2bf4dfb8a9a37ec7424fc59d920732235c46b1f8940e67b38da10d89141e41b85570a0d40d6217878aa06710bc3c9502b9cf222e2478c5870dd206cc4a948e9873e0ea41d9894a89cb23a41cc88f08947128c272502787923b32811c17f1c853d8638d8f60a00b386c0d74ffb8e3210847ec4fed83020f0c0d74fe7830202341e18d68893b1a6c24e4fe58baa40f27edc6f70de218927eac3a91d793efe3de8fbf08c935e66bc87249f430fcc257c693095d37c6188889c8a0f212c7d344e58a0e1392261cfa109852d562cb8df095f72d5457d8b009f9f1b9453f4fc78b3a11bc28d84989f830b945284fbf8c8a0b627d6c3bb1b5d3c3e1d985950e16101478747b78f6e046a28fc51f20a53e8622486db14293e7e387839f0e493e360458f8b8c7619c2077c0ef002d0c3e3f7880b061d0d461fa835107e53e2638b877e9f0f1bd47424d578a3a355a077cd59046a01cc077847700b93e0e14882d69edf00d45f64f678c323f9a7b1c3b31c4d3d666558d0106623202415c82b1ce52d5657d86e916a93d3e32d867081bb0a1406e828e9e73012c07a44939cc61dc2231c49309220a3c230c03d1f8d00c623184610f7a00c431f828e9e6b186c30f86729e6700e41134f0f8e4a22046c68e631f423d3a782c08b0519)))) (q (q (ReplayFast.packedGroup 6 0x3092126c249183609646764249849e095c12a8c1e848f0924123918d049e095c65142498492297c12d8263197d09266498c8f04d23252123c247049a0922618c2230442186c00682a895b330cc61b832f1861255e4ab8ad91f9605940a38c809def3b6456c42e385c63bda44ec311113a0a9a6bec2131af947c63ad8355142947be73f83570a9947b61a5834d0aa547ae0b085529f9b051c5e74f7182923dc26c0cfcd0399300669a8d81033107660d981d88f6309a41318c008b17162c236884f0f61453609f914ca05f05248174e419c8221928f4c5371911479e09f86db1ce547961738ef6a3c7084c144500da01a3d32739c5d91eb61f5444d8e72a3c328dc54751df8b3623228eec1491c8946d63ad8a951429466e21291b49ea31d5c7248f5097eb111c51c47b190c62fd2199c3332335031e39985d91fae3d6c3ac80210136031c3d88dcca3b739e478a51d98b3615322d3c58d0b4d3c5e2cd8f16896f16541d784b6a21b44340e351d78bc639fa7cdc12b01b11c16325870493cb078c79c49419ed62b1a032c0651236018c4f2406580c201944a04f6b9ed61b8c7cd51d58f0e2b4a8e9c5fb0f111b5636a832294af0a1452b828ea3a3090c6c1501b82e6406a8e7ce9512551cfe0a391cc8493092467646f18de21cfa8e6c70b075244ca8e5c3b31d7946c62e184d4a31f0f4c867838ea3071c5418e838aa2fb45f42e54d5f817e172c6af81c69e2f05742a84a87882e3c5a1ffc3ff150d216e1d9885a9fdf421c6dd4e5f8db6397a52dc3b314b53bc62e98ef090e321c47f74e1d8366358c70e81d6a2fb357c5b743ef87de0fda8bac6d323613ec673b81969e0b0bfc40a83409dd300b47d84ea9873a05cc7a68e771d51007e00f91829a0b0bdc78247b7817e1eda043c0870405299620d838e94bf331412f8cba94b706cc2c4917c925f163c52443a18b1e05cc1d0490d925e05e4486476d8ba645d2270c3fb1a0912de0d9816f1dd10a6e0d9809683cb07942848a6483cb297c2828a5a81f7079405580e7a31e03ea04ec09d09c2039c14d44818fda1db2034c043003e18cc24084b7021601a28e4c59b1cfd0d960988364a0fb17848444ff78022035224ac131092923fe06288fe9c8f0ab435b48a1855a0362437c3a70d391ce66cc85508c7305cc83e455991421f6439c85591c8d113e31c844f1fee21ba844c03d2111471e102820302fa3e527d1c1830afd3a8e1e08719071d1ece1cf8ea28e7f1cfc7d1411b8b9e02f4172811a8a77052429d449389263a52072c7970f6603922d3c6e31ee1130e3e887d5109a226c3ac87550b4e130a89ec73b0b563f925fbc5d9028e2fda327c64f0c2d3bfe2e9913c9113051c1d38889038e1f3c3e68e6f106a065408a84389113044c08884391dfe065222ac8831112222c3e687c71076051c1d381c708aa06527a3cf47038d47160af90dc891b174c0a481c88323123409f8195032e1c7c0c850d78bc6171a764cec910d53a6604081ae8237046c30040838426020a291c2bf185511560878438811311542e185b50a46419474c8089026a462406590d71db911562e185b50a46115406784d69b53192c1f6834d1b513cce3258f32a30718b48c14f89837e1d2421183f28ee31c2c3b84637847e18dc7c451c38c761ac28e0c5e108a613527a4cf490bfd3c2e4528f0a9b2b365434480b1055139ae7358e94a37f04fc5aa49b1814a035a225c9af089626c28a1c5310649446e17189eca20f02bc07c4831880226741fd899e8f5f3a3488d406990621ebc03448c98bee23226c2c17f1b0940ee30c91069da335fc7be4cb5830205f42134c99817e3b4408b813f22852d9e64c903b16ce333264ccca1196a0acc64c4e458dc63c947228deca37b351c5674dc59b8a3202199c333065e0ce4653433399560ccc6804dc59b8a34528ddc27f1c71020e17888c5050e013e027908280f301e40418f21802e2fce6e88bf29c07174c7904de789ea03ea259c1e3096508466f387fb0532000c00382109bcf1f9c4068e02841f007414b8de7041d0df61be823ca3730a7400b4f83836e3f5c1ef80b71f050f7639c81b908160f72807c147201d350e3998d42a36f0e542194f7b9ef618928a8c51722a11ffe87287fe9cab1c44201913290571ccc415419982e60e940cc4d09873a3952404c0a7202d1ffe8c38719219e0e423dac7490e320fcc6d78dd08d9b30f42a98e8509a216647c744b7896e1204226437f855a1ad21bec37d06fd0cf6320865d0ce50cc61988c7f0666322a198c33d06623422047c011001a023a186c6cd0619039e07387b50ffd0d961b28808a36b06248c385c503cd40be1ce902e9f0b168434d801700f21262044c0890b42178422990650a4644a424c81550d36032c7c251b38c923e3a8d8c34f1a4d46be31e86fea35b004c00a80f8961f1c3c58751ab826a07128d4c58d1d69076e2e781db234f1f344328600994b06cc2c685cf194942962c68f748237429408d4e339c662d52404c7ed10120a5c30a830c9bbb377416d8220a34b1c2c3878adea347357c7ad4e2d9c5a1c828d0c5330a5e059a8cfc9fb0cd62bc240dc6d3064107760dc8179080e07722eac5d5017e206c7eb4f3386ae3cca85dc0ad0555012e0258091001a03e261cd0bb1871122e84190bf030e079a0c8c5930aba06442454eed8b36) (q (ReplayFast.packedGroup 6 0x1b2168c3c306f90a6641a843481cb1cf45694019872a31946808c810606058400c8033005a312c61180990206010c0724297904a20ca14ac53322850a2e4f48f6885070ef40d7422d8a6214bc116428186be1d8440242338a6214bc37e422f857e2f72116c7610df9083e143824713b9083634186430ec21aca105c2731c1d080e32a822e83c742b412040fb805a32ea023c047045902be2b18c4e80df33ec62182b91999014e66588cb0562335a002cccb19dd000e0f18123087a001421683610006004e15682fa8007078c21e800508560f54009852f03c610f4002842d0856048c259800303fa080c305820f0c0e167c17d82fd00a612943c587430d5e3b3c6aa84d503be0f6c8aa405383c610f4002842d024607f417e80030966080c305820f174a39940ae82fb03022e64297842b0c0e167c2fa82e107f2037c3c587430bd234e46aa86db0dea189425580fb0506171c35e8709036202bc0378b3111fa271c02987b680df0ea40378d790b222d12057caf5041a26d2009c1e3087a001409184b3000607f4101860b0c0e082c009878a803b087c1ad4013885610b4107859f00262e942fa82e107f2037c3a18a4d05fa0f0c1458d55015a02ac05786ab0d5e0b441a885c701f611a40b386bd00da29e400e820d836607643ec87dd0fc21f343dc88a719321dc4477420b83c610f4002842d0856048c10181fd0b3e000c10587430ec2293417e83c30516028c05680ab041a36241fa420b83c6048c2598003087a07f4101860b041e00141fc82810db60b8406f85d7052a2abc10589cd13a610d45d48232852b175c14a8aa3052e08cc553429790a236340ec89a0852b2b4c5d3886a8503078c0918ba50966000c21e81fd0406182c10786db000a10b4303859f05c2037c17d82fd0516028c0578fd3052a0fe414b820b13a1001621e812303c6080c305860703fa167c25987790502001214bcb09162a10845994295954a2af45ae89a285170f0c0098ba51e7243847f6828b0426059a107c20f1be50a0e2bf85c700ae077a140c5f50b7637da07dc4f701f603d2002c1230ef603ec259877501ea1dec09181e30c1613dc2dd800484ff144c59d42338b0a3aca106c43d02460bec0f182dd22de0832108c50f18bd083e2d0808d1c99083621e812305fa0bec00182dd089e0a2a105c1b30fbd03d62fa856d09e2171a037c4310ee101b66e28b6918d60ce46454053965e143c47e40138026005407a4005800a12b407a400580a6015c3048004803b14bc22588bd135e143c5f740058bea1de42bf4003887a048c17e827f05020a0c17d84b303c607f4101859f000606bc2b8805303be03d405180ad015e0b7431d8cbf08e9000e213843d0246078c17e827f05f62e942598003014602b405580af05ba18ec65f84750b7a1a9c1a891a0800710f409181e303fa067c21382030b3e0bf41408df9096632d40ae80030ade1a9c74e842c8007078c09180f500ae109c21e81fd0406167c0c782fd05060bec5d284b30bea15fc32d80030b6218142ee8d7109ee01bc3be83cb1a95000e19480f500ae01041ea82fd04fe0a04141824505f60ab46fc8ba50bea13a43bc878b070210b43a88eb721561bc41b0851b0ce218941f3847d00de19e4258820d00060ba40028007193a32344c587ef0465001e00e820b05a601b2002ccd1192e32e431a820e8007084414a80050612001c3fd8299000601b43d387a90fda1f9414b820b1921001e3cc87ab052e01b400e8c90800b0014003806d08120a6214ac8110f3a1eb43fe90a700d9084614a860d1812305410882330c221fbc405830a8c1b262c3f7823317fe18d410842959842303c60186350d3e08cc3cc8874841b183430a829505d21e8c6108c030d3e365c10647a384220c2c60488130f461a7a174cc0b1832305c4c587ef04590a5630a860d052a21746468cb905d2083214ac2950c2a18343fd88010fce20343d190c9061632a242ec22d0fde1f9442e90c90d3e3272654c69f195132d607a805700260bf414182fb174a17d40b391a11ae6176c32d8cb50ef21e2c6aa8eb7085932d669e8dd71f8d146e2e084ab0c4a18f43b344e98bea13a428b851b07ce035c6a546a78b7615b421e812303c6080c66284b2884f10f409181e303fa080c2cf82fd04fe0bec2598427085632d4353856d0b7633163bd860b09ed1a9e38c85f511923d7432d80571f1603d405180ad05b911d610185f5198a1a9c28b85dd09ee171c3ba84751d3610aa662c2030bea181c2e38db50e861cf42154cbf8d0636da4c5c80b10ba0c2c308869e87cf0f9c4c54cbb826e058a2f6d1710bd932560df8ff88bab14442ea49e58b063dc20ccc5950331113e05689e4805300a42274c9383023a8a29dc5890a75323e1658dc6892b0cd424a4c378b123bfa52fc6cf235d17a63a58a5e895f0b542f440b3816612ba5f3c17317cd2f5e1788bd69867165486a453d8b0e14f260fc7492225306e210903c9827002c7384c118bc243c2231c5951f7500c62318030976f070c5db4a5f8e2a44820d4c28703520a224b9cef31f8521065b786a1838e16ac09f8e3288a306cc87142638e96393a12dc62d097a114442086a084af11141be81ad07a5094e5058972849b17848a54249849209346a8826904ce304a126c249182232ec1358cc484930924126825104a6) (ReplayFast.packedGroup 6 0xe260058fae870340fc4a1437d87123c921b0c15106160064395837d1db20df42d98785036e1d1439e836103c20e9a1bec78515fa06dc39e83810b360df486d43a79d962d421c0cafb1ea90df6184886486e308dc1c7436f801a3e421b5c871072100660a8830b00320dac57685d90e8a1cf42d98ec7141622643e98f5b027e0784553436b82a20c2c0db85d900321cac1b7837106d60ce40e5437186de054418580190e8a1cf42d985d91d8e282c44c87d31dae3d6c4b3813f04ad0dbe00c8aec86db198c1c8436b828e3b644b443398faa226c763432580c63d1a190c17320310c2e0a885d900321d1439e87490e5616cc1858ae10dca1d5c44c88970fa61f1c42b884b1dfa2c5c19089bd064a3b6458c43258e922b843a2873d0b66095c09f81ed1f52256a190cae10bb212dc0d9832512b50c2e3a48a7302a217643a2873d0e921cac2d9830b064207ac3c289c10dca06cc3ab88990fa6215c77e8b25064b3c340f04321861617643a4872b0dca1d5c44c88970f8e212c19081471f510c863c2895e86171cac76c42718b1a1b9473e8bc4832b062420d8719088a0e2a0a8c19502a207ac19041518e7a09c400c8151032a0c2c1928aac85a30b441c8432583661d1439e87490e5616cc3b987750f0a0ce40c083c10716364c0f08ecb16a50c2e39e89c90f0a275a138c73d04e226aa169c63f0c7a39fa138c19502a21d1439e87490b6609c43ba830b0e3206041e0838b1b26078439e858d22f221943e681b305a50c2e77387450e7a1d2439585b30366358c701813f03c22c9c5ba8b0c84e31cf400c8151032a1d142d98829166a434c0f0419584e206541b58151075e1cf43a485cf028e3a54447886502de1f3476b89c284e31cf41908785159d065600c830b003205441b581950f0a0c920cac1470e8a1cf43a485b30b9e41343e68d651dae2c6c20e83af0b922c9c74a88671cde24bc15b8195160e05ac38c81ef088a23ec1c580631b2609c458f436b8e7a251a19ccb2913ae2dd458843258e7a2b3a190c01906171cf455642d39c062b2215bc3af210109de2e7909884e316646fd41518e7a2a02098c3fb073e163485e40e5826200840a8830c803329fc00c80e50e560ea421988351c92176476242538dca3b1444c88970f8e212c7d440298e7a1e4a00cc3f900321c64169818900520adc072873d0e9210bc3a285bd0b6617dc3c9860904a6364c0b283910716198c746911104e209da129cdfb0e02094c57d8147191509de38c83f90e8e1d241c8838b04ee0c2a169c029056e1cf43a4842f0e8a1d1c10081fd0c160b4c5dd90a91b3a0c2c09482f3054a0ad4526430ba172262417d42d3885e0adc100860907f20064014871901ca1d243a385bd0b6617dc1698b5520ea41cc73f8015001e04cc1c8838b0cc609dc1388e8d055642dc22b86451f7e0bee5b38a4c85a705943728c8b028e094a014c2b701ca1cf401485350dd610bc1e987010641095e2cb8dfa80530adc072802907fa06cc3a483390bb21cac0e587d511363b12014c7450e920bec12b82d31b2610bc15b820100321c641fc873d0e921d143a385b302ca165c0b2842f07a60e2c0c2816120e600b436d83a900510b4e21782b705a6243a12bc2b700320fe421785c50312095c0f342d3874e0f4c64042578e8a1d242de82571b260b4a12bc7190bee095a17dc2b700321c641fc8749085e1d143a385c50b7a17dc09f8147121e06240f3830b040a42ec091811d05f637748b4903712550b4e38c87450e7a1d241e98d0f07161e541698d5286170adc072873d085e1d142d983d30c1237ec38086e506410ade00c871907f2039439e87490e8a1cac2d982b706161b940f0870119160c841c983c3029e26942ec81ed03d2236c76c8b2514663b1c1738b9c86430ea468a430b81ca1b941fe87490e8a0fe400c8719056e1cf42d981e10e02322c0a78380856f06046c981a7071507862cd8dfa80331d24072874506420fe400c84e10e56078419282b706150c963728325029e39ca192cef716150ade39e874901ca1d143a385b30a6a166c6fd81a7034a0ea437280299846345470286ff177618f43218d0d19563444689848304ca0adc01441e18e92078439e874901ca1d1419083f9003213842d983250b2e37ec1b0c13f0dca39ca192c8e9085e0f3438089570dd63452185c93d201e2a320f0c1ed106100661be8361064a0c2c3a4874506420fe439e842f0b8a16cc1ed81e103ce34fc0be8dfb079a006219cc147127d006609f801883c30394192839506c20df43a4874506421cf42d981e104560dbc1b883e71bf6069c19c41e186c20f6c0f087490e8a0c842de85f706d6330402a906e86d70394192839506c20df41ed81e10e7a1d243a285c50b8216f42d985f706da0dac6ad805703c237ec19c81a720de330a1f3cd0106d2330a1edc74910610df618580e50e920df44df872b0b0e21a21bec32501ca1d24395837d0702227c54d43818e922a621bec3950e9210bc0f6816506fa25740a383cd19010df60b280e50e7a3faa1b0c749085e03943a28321064a0e541b08581144e2a621b0c59b079a34041b6836b06733b9449f43258e922a12185c74908010c262ec872b0b661f3472481cb1c4a1d5a181c14718650bee007832504af0e2c12b839085d30b5c81b8a4e85a7186400782271ece))) (q (ReplayFast.packedGroup 6 0x2bac1fd8ade87370e6c86c48cb9f82238a463c03905bd22f636b8a9c8fbf06cc20287de914f056410e835e8f570e743d547df8fbe293244fcf0906b1227621b8a4c911f062c6ac8dd121d521f62c4902e872b0e5472a46ad9b1a45ca1ebc6ad07ad10b60ac842c868f0624212871910ea0d1c1c847ad884a06243d68e66807f033401f48758e32109446340298e321094014877e90d3147428a8bc701b604ba42ec2d91ede0b6a42bc6c31871162e5048a050b16281a428ce4b211d16f60be85f70b7a0e3a1b4cd0119860da468545bd90a23ed48cd85bd0cc61e52428c42502fa1984867824103ce016c2df88c8907339ec6b1899e90631ccc3e587d5104a226c8238a389057053c82845098a1225aa40fc3e110270ae406342538bb2051c12948118bb22e8479487dc901706dc0e646ed8846471a315c73d084a3ed4378880a89031af48a84307860e18ac376848110f9203639e80f110171b0435f81e71a723f6c78f480181ea15fa3ffc1d303f9033e76d86c508d2129c34180ce8ffb09ac79d47fb8e2a0e2a3fac08d14ad1fc61098e070fdf423416c45bb8b763f5a3f6c3c11c4505a61d581688a4f2ee429345c18b82170c1f847e79c921f3489e473b836e1cea3f2c87114c91f1e22087c685230a445f847e18d2e381a3efc0bd05ca43fa3eec1b721c503964318865104a1f3472480e48f8f111c67947b9884a1c646d7817d03ce1a342df808102b23f2446447b7875210e2069c0d3223d1eb618887490ffd1cd64329178819f374406784da8c27032c79b4431851a184c144430f888a33aa128c403073a163c21842318e6a094418782308f57100c2c784330f56342221bc0bd038d10c621884370f57168c41c47a9882e3fec1dc8e7516c60c44710868f053a170c0e0823f1db6417c44e88a516f2382a3d1c6970f3f28e41ae44bf8e663e0a251cd2f16bd03960db8d430bb23c947ad8fd71e3a0392218ce5d073a10c2235c4a308d612fa3cec2df05ae44446ed47999872083a3becddf18711dee61c8a4c8e3b21c4331871c8adb177476740f580ae15b42e380f5220d1de661a8c89057231ca3bac58f1e911dce65b8cfd057631723b8c52f20c644ea3b6c6cf0e391d16005801101b50fd63a183f4816b16c42da80b48dd733ac62582bf1a251b8618b8dc88dbb029c154467f9a820892286ccab19aa0abc67541e583ca299c531850d14b9027633f809c8d571e6441646a79d161b3234fcbeb134d1a0667e8c5d0562338a33ccbc317660ac45b9406f80de19e433e82b118b519f66708679857e0acc61f46558a5e435a329c59b0c6919468208a7a8c6b178c7488fef23ad18ce2f185528c5b0ac463b8c7d065e31e2029c05318e2336419a8cce80a7014c63a832d19a5014e19d832f18dd001602980048c2b3fbc73f461188161db2306c6630cb6091a302c015001e03522f6c5e321b916ee2f787ca8b4b003484b4593834a00b40b045718c9637022b7c5710ade0e2a2c2c02f0441158e1d781470b2a443229cd07f051d14ce30c8e5a8a63105c33987f10e2e3f6228dc41b192508fe11f838689ef38847fd8311047f198411f44f18e6617b226cc7450d9e1dfa24ac6631c1d0dee3a183758bca2eb2182c5c30382375c26e423f847e090438c9176844f1874113430185e227b214bc17f22a509863878b8e83bb1abc2f284d8837306e41308267194506e6676825d19590126024897e813f0fec7508297236d012602489e280131c3c82a83a516c205045af804300121e7c3ce87f5092a0dd2024c9e10ea2074c2788301146e288c2ec8407009228cc0dc8887124605744b986db1f86027c3ec82ff104e350a0dcca3714461c3c2ec840703721ccc0bc813f12e61b6c36e86e103ba22043df87cb11221d647e187d90fb6209c40f8d4307be0bfc182867d013e248c1d28b5f16c205147eb837701360114329861683bb3634412837b1a86248c17f809f878e0d72024c70f0bb2101c0dc873302f217c429685870dc639147928f51105605340a1889111320c1c6c6882516fa158442b81dd07be1a0404f80490ca214e4316861689e31f5c4f04301860213dc2784301860227f44f9898113ea06e428d8d4713fd146e4f98981146e1e144fb43018a620c045008985146e284c2ec86e50f0a345c6a68a2086030c044c185d91d8e22447318bd114221e142d28a02860339443728301036e176479f882b13260fec3c2898689e313c44fc44f789ee146c298ca1f13222084507451b8b1a1b948478bdb10ce446450044f7930227f44fa87d713e513c65068a3b14362632274cc3909c30b7c52644ab801641fc17b821914ad046e2e790e321d2046c0d884aa89670b8416f44ad8b56404a255c0df1ec911d62ec902a88d31d241fb444f9cde2f9c09f8198889b059465d835a854b0a9c80082a50386171a225cd2b1c1910f62f18f86885b0f2474c442b8bb238f2213c593108e39bc7dc84868813108c64a40f9869a2fb2012c633004a1132056c0ad01f110062008d87123d10066c39134859f186416743e78bca136a1edc5e11d9d04f66e88d5902790e0655d850d0a22235a1b0c5cf234e071a19cc6fb1d090c2e2c08dfb12e105462e085b32185006653f801902a20c2c2ec83391dad006600c878514fe0d840a8838106150f4e0db85d91f8a3c921d3c59720e5) (q (ReplayFast.packedGroup 6 0x12f620d87ec804b12f4012422d8c8608b2119c63d046516461a68c408a77174c29d41918b220642350c5951801020e1e280828d1710843da462987761bca1b2c3c517ad096e15f825a84ab09541b2455988161562228c5d908a1185e1cf8a8e8b27176c2cb82df05b2029c86f4557927a094c538451f8d36127a277c3b3087220d441b87cd1096227489291968987176c2cb86390fb634ca23ac4050e162e7c8998433027e20dc87a8b5488b71d2c880436da39629ca04bc59503663c3c20286db237e025a1b5c3a921990bce2ed85970be614bc83a83a704c642dc0e08185068d0b462ed85f30eb62d54168845b1ece3684179434787de1c6c1b642f3838612a474d42d18bb6165c2f9852f16aa095c12687150da635641b54057885e015c3c5428383020a0a067c4050752473469d9123027e20dc2ab8b55109644e202bcad3019e2a3c51b8057053307b44d440cf80ae07b40fb85db085e033c46f82d11dda1b6c4d48a9d23260ff414c83d31b1a04140ec42d183da26a416882f315390b461d48a7e83bf0e7c1d488e4819f1d240f681f70bb6165c2f9852f23323fec21087191192060432f82d1063a37ec0ad81a7071e016c6e885c70d1613ba02bc42f0f162514569805708ea176c2cb85d903be033c5478639106e1f3c44b87b3164202fc42040cf885e04040fe80cf0bb20ecc38c842503122a740db8811232a20d421c82e105ce2aec8588a4d13da2dbc1e983bb0426130c36d838b1b5e1a5c5aa883120b23b720efc057085e11d408081fd0bb6165c06781df151e18e441b87b31539077e2cb84770722176c2f9852f0e3210940c48d7303be37bc1a3887483bf062438c83bb10ea36bc11b868d1d1a077c07a4475928a11d40f888de88eb015c54e8f6313510bce8ca83fd12e502ce425902d224a1c8a02bd035085e02cc08081fd00ae2b4c2ed85f30a5e03fc54789450bb204042ed85970c7242c43e788970d420732067c25314fd015e0fe8057019d02ce21780b30f15050674891b4816702cc46f4057884606fc3a485db0a5e015c767898081ff06fc3a48e67145e3fea067c1fd019e41dc20440cf8e9206fc2ed85970be614bc733871903122002059c0b303e228dc4d440b38a3e2a3c0f8860b15a60bcc2f9852f0b2e033c4e9818b02d610843a483110e321b647fd89450bb206cc3a485db0b2e0ecc23a813f028a05045aa83390db63fd405981c31ba203fc70d9063025e0b8421c8833106a20dc6c687cd1c92212c7378f77039a38cc3aa91970e46385404c80430e5e1cc4314870d0c2d0bce2f9852f0b2e033c4e9818b0af605ac210874906221c6436c8ffb1356243c3a483b305e604fc23a81b10166201c76e42f38e92176c2cb8b5506721b6c7fa80b30386374407f8e1b20c6437409782e1087220d441b8e4910961d54391867705e626644e7451f93d2147c2c989470b2605bc0d98a81157a051c15b85d71cf1164e4a284b714fd147e4f4894b0a3e23a487e90672245147e3a4851f13ea04fc2c989470a4a05bc45c87bf0f8236343e68f7701be16541d98f31038e0b84788459386de176c2cb8e1b0b2646246ac831b183d252e4fb894b096e29c24fbc5d9036627d409f81cb0f9e39bc45c894493eb3fec3a4851f20722d524f4c1f1135607c4487899b04a70ecc3728253028e16ac215847511063e9a059c5db0a5e17cc2e380b307e515b63a1852f0be61be476988771429015e2f985db0a5e06fc3a485c7094e12a4211859708ee060c00b8f9500ae35cc75883918df642da1a4c2d30ce10d1e1c8834706922d5223bc15f049905ee309812e82ab05540bd429987fa465414c445d8ada11dc6e840cf8e92147c21085250bb6165c29785f313a6062c06784f723e2117478940cf86223fec21083bb1c4208dc06749d38622108438c90e51bde0e4228fc5250bb614bc252856d0a3e070430991051ba1274619c8624939b17d438d913e938703d425386f51a890a4e6d28292873b3a541ce8ef4930f3ac474447b98a5e166c4648719030217dc01484250cbe16f43c985e305a2261c36284f508ee34fc3468d9b02b63a12168c18105a20e2a2dec71903021094297859b119205741de81af0b7a02346dc87b8937f1bd46aa49bd9a723b4a04fc147013d269636d83409347175c8ed43ef9ad60fbc31249a18e820dd24c9c6db1c3d11a66e88017053a11a24c6c3ed1e8a0fca437c9b504ee245a39acd631c3a1f342ab87348e2305bc43744038e22100c1ce9132930346b469f47579302251a04fc3fb013e2c148db45cb8b96357c8be898b10ca04fc2d584491c92442c3ab498b817e172c8be88650b52211469649879c261a2a249c05709ea02b222ccd6b1ef5094622c855084633a544338e6f10c6398c40e858f0e22100c1ce817304a20e348c58e5d09260dcc0cd8141046115568988e570866157c2aa8f00930b051c1ca49838a5e44446da498184ee2a024b9c835086525a67488d6092cf115c2a8495da0ca479c741438d873a412a1a8cdb30d65045e8a681168007060418883bd02a6084c216823b06a239d46e88077046a0a141c680030af22dfa4adc56b1f29255e1dd8df0913f227c1ad491f862239d41c38dcb0ade0a7c331862484770a7c14e8625002e1c6c11d401d8dee0072043c0871fd923f60ac821d06b123ee72c893c91df) (ReplayFast.packedGroup 6 0x3ed41de88750cc21094777831302fa18ac35f80f31fb6229c00b42e785a619ca12dc7470b66166c0ae89d0823f000c08f424b80062b32108ce870f7907b636b878c8393000c3b4811e81c3005c10a8edb0cae0a2204bc0032065015e13889128007015c0e4800303ee2b1c12d840514b62512001c8df0392096c02b83030006025c1738a9c812f174c2eb8ab6800708440f680970de2072412d84050ed2074c02b842f0e860c4456385d304961f7c4a280e10b3e0ef41d8801d00050c0e0f681c90366096c202821100ae2b1c2e987df05ce092c04b8a9d0de210143b481d3085e1d0c1bd86db0dee2514283859f0762000e00189ec85cf0b9c1ff41eda3c2072612d89a903da2514192894500ae2b1c0a4809704221b5c0e44097812e29fa12dc25b04210b9e385855910e61f34082880a81c3161c20281b30e1644cc71485071cae10cc0a6814302ee1b7c3738737106620dc3b78b93109603843278726849705241d985548423439c5698211049607dc46f424b8606092a162c2991289084656983310496084417382c515390b9e21781010ffe025c8f08ef914fd08461258331058a084455042c58dc6174c87b90d107a6224408286ac8423025c541842f02021ffc0d98a3715260ef42c386e31c6e04fc188821105ce0b948ad8358842310bc08087ff012e2a0c0a981b3146e2a4c188859f0b0e1b8c71b813f05060ef40c085d3058a0ec44f8914f22aa020455980171ba20d0402b86070c160d0c55f8f81017e08421a1c4a91fa50d0605b80a721fe07341fc87d507ee226c8b042c588720b14717883286632b4c12582990607216c4a242c59df61c9204bc057012e23c4563424b80ae2b1a04bc3a900ae025c3858d37158d025e1d48057012e2b1c2c385d3029e1ba477e8ecb1032254c42c8855036216ac17f883b112e3b1412582c50e860fc41fc8d3a849707b44ec409787520ca402b842f02ca2b1c2c385d3029e1ba41a18ecb1032254c10381b105fe092c04b82c58f022cb204bc3290e863d641f88097083e0f32125c32902ca1c0419840cf90422a3a04bc7811359015e162809700ae092c74f89a9019e29fa125c1ed012d02ce3a089bc812f25141d982c5012e02cc4d441c988062a3a059c945058a472c54e824b058a25140598057224e04fc2ed85970dae2a3c0f886390f9e228c72e90b10b56168c0e4424b928a0b148e580570166092c54e42c580ae096e3c08ad4849706fc2b641fda04a0fca059c0b314fd06ee75b87668167015c05987810376092c0a382c48167096c0f881bb128a0c0c0fe80b3064b472c54e40b3828e0ea455f8907165a175c0db8ed71ea61f2c3e787d10f9a213c426883500be02fc2eb83a90b2e222405987b70cd204245d1846b169d0c0e4a281470b2a176c12d81f10752015c2a581bb0b2e14bc2f981bf0f020c0c39f898507f22a3c0c48f610bd20fbc17f90750db640847ff4303837e051c2ca83a90a9614bc55f8907017e071c3e788171cde29248408a8f02d63d8420f85e907de0bfc4d2907484b729fc12d8945028e06ec0fe82c5860616541d989db157e06cc4d1425b83e225140a383b303762ac446f90b1064907f63c0805683770dac02b81fd0f02096c0dd8a83012e26d20ddc1bb0a4a096c0fe82c506072e5c4d442c5828e015c3c085db13b606cc71385630606130c45c8b2d016e0fe454787c105e6205436d87610682136c17f85c08377015c0fe878103762304067890684b707f412d8475121d096e02b8781129107f60dd81f103fa0ea41d988ac83fb015c3c081bb03e223b40dd81f11156051c2ca81f10376015c2cb85db0a5e17cc48391cb0e7e261447c83f9151e06fc2f482f303121b6c37a8fff068e3c1444141bb80ae165c2ed852f0be610bc08081bb0a42152c8328e8308a607f4793836f0dde1d8426a9063094e060c31284710cb6125a0ddc42f020206ec0fe424b922e033c4bd41bb8496015c3c082c507660fd40dd8b031d7a2ba20ddc2c504960fd41d9818900ae1e042cb85db0a5e17cc444825b1cfe42dc1d3844903761154213842888ab12944e68faa88532d1475e8b1c884f04040318427106e10cc1fc898084b7115444481470b2a0ecc02b87510a6a1b6c3b08fa9232e3ffc3918fa7172a1f043e2855b180e1f3442481c7168a043c12d8486858b015c3c082c504960fd60c4810100ae165c2ed852f0be606fc3a18e67083e17a451289c305e5092e080842f03fa23a402b85db0f02092c16284ef0d5e0fd428b8f5f016e10a426343f580ae1e0412582c511d210a41fa80b7098f131c41b87cf0866071c0a388ee898f165c2ed8639151d0fd612580570f020fd416244299d7a2ba44c28a8e87eb015c3c0842f079a23a408085970bb610a44c090730db60fd475e8a9c87eb1cc462542c5929e25ec7ea89608497015c3c0842f079a23a408085970bb614bc2f981bf0e86289476784a9128a13bc1bd86ef0dea1d6c22c9063098e060c2a6871d0cb604fc8ba8ee907ea0b14164824b050a2904547839513f513be2ca80570f02293417284ef0abe301c8d2475b80ae1d6c3058c4d111229fa3adc5950f0202f4526837b0db61cc47ff845514fd1cc65c5888902222dac56f472f886635dc8cb470d87763c2a272c3bb1149077e0ef84e48de704747ee46d98e32299212ac32d04a9))))) (q (q (q (ReplayFast.packedGroup 6 0xdb404f402780362184436883b10ca1f344318e6310ce173c01083b30d3a39a40a3827701d21edc0b5855f07f21dd48168f03038e06c4170826b013e079c087876b016e2b2c0138a47206e31cc775867c8133092c4d48a7f037e17e4430886d1076219440a87cd10ce173c00d802107661a740a58e69028e1edc0b58ac707f21dd481681c705c2079c02f8669013240d43a1865520020fdc17f833f040e10fc1448379051d02661708021028e06fc2fc801b0766063c21783cd01321d0c32a900107ee0bfc19f820701ba10fa070c54b0b323d84059401b800600840c7842f00360802014cd5917c1006e0018021031e006c04b80e1049605b408f842f005203b435e8189084a1cf41ba886110ca1f34431884f0b9e1bc445e8f4d1cf62aec563813f101a2234560846d156103b6217820481c3025c00d81890006092c08f8425085e00a435e80ed0042063c0708a7f01e32184431884f00420ecc34e827701d215740d885a903ce037c07884e7152d03b6001842f0042063c10240e990c221943e685cf1d2e0082070c189084a1c6439e81bf1cce0fc47c480f101d204840768123231e0c6c14f80e10d89027e0108aa104ee2a0a00dc01b0682000c04b8a8d0ea2006c010859507661c3c04f81731d521ecc1fd872f106620dc40e884b1cde0dcc1bb8087060e2d7a0b6c02101e71b6c37c89e5158d006e04b801b023e092c547886110ce39bc425873d004216540c7842f071a4154079808710fa2d7c09f86db07f219a4563805f0c6622341ba8ed30f7a3fcc715800b07a2420c14482e10739006e010818f085e0f3404b83b3023e1da439e824b0b9e218473588650f9a05d4538869d0e22051c0b6817108221dd40e581c7105a006c0da879682eb00841d9886110da20ec21c82e110ce39bc4258595031e0e3482a808714922d7c09f86510db619a402f87fd0bc60dd489b828f13bd046e02f8073033605ac75340f3804221844338e6f16be017c2ca884b010e19a40b9870f10c620741d9818f085e3abc1bb844f05c208ac8f183d0813300840c7809901e6155c54840f390c2219c73780210b2a1eac5248a828133000c0108a7d04a6051c5ac83951621021e387839f0e4d008608d817d03d2092c43088650f9a03cc2e7817d03be20e408d81b3039a008404388631b1a34cc194886d107620940eb81d9086a05d40bb8099153a293415883d883bf05f408d81df03d30ff454e41df810e025c0ef8213128a3a7c0be83c9023606cc125886110da20ec43287cd0b9e03cc41c81cd086a04fc05b82810965077e0be811b0496163454e90f9076227b20bec945010e05f41de8181000610bc516879082f7129428c905302f5072610b82de810f29fc08d81b3128a05f4125886110da20ec43287cd0b9e03cc001842f11e21edc52581cd05c204fc05b8097158e166c2f18eab010e15346e1876122361382043c59b010d05f612588612256046e07989a8822f46ac2e340f3839203ca081cc1d0206318a079c94501e6092c0f4811711be2184436883b10ca1f3417185cf02fa02f408d82e50fba071c28987b715d204fc50e914f1639045e0f48003085e045c7f18308822f10bc17e800303be1bb406f83090786237c430886d0f7620ec43287cd02fa046c17281170a261edc2d08af08613237c430886d10760b9430b843883bf2184436883b055a232c0ef4117817a045c0e342fd90c221b441d82e305fa10e41cf87b706120cc43d68a8e86630b8c520430985c627ea17ec2e511850b763358b3e83bb1c7c67c41a781b2178484a41319fe60b7a079c94502fa000c217824b0b9e218443287cd034e047c0988a9d035a10940ee81e9077a3bbc18a88cd10ea0b74470873d005203cc17e42dd83d206dc72490f711b616f42cd83091f6907760f4886110ca3594001842f11a23bf43dc88da835b0d0454e413190c221943e685cf02fa000c217810106622a740db91e522fa04c42128719077a3bbc1c78315035a1cf401482fd149a03ce1de8719084a36bc0be838f0cc23bbc18a821301e60b720d6c33102fa040454e91e5036e45f40988003085e1ee4563910315a504c62e7886110ca1f3440580b71cf604fc0988003148a278454483c90426453c0d68a911d3e3b340ee8b7b001e35d20d6c86110ca1f342e78e7b027e04c472490f71eaa06b454542dd9ade34e416e80b720ba360217ec66105fa2934867824103ce00442da86c91a721d9c1a682d8866321844328d65000610bc54e83410f720cc21a0c131151d06b636d8eb8834f092c4a281a715aa21844328d65035a3fec73390cf07863be40f48f89092629fc1d48efd1796477c56341ad9ff63be473381e910c221946b28875035a3e2424988c90a5e0cc656383039dfa29fa0efc7b71505069e1258945023e07a446f81a7037e1d24211848b151e2184436883b10ce212c2c6870f073e0e6c393843913da19a452682e10605069e04b842f03d2000c376886110ce212c4328d650b1a069c0ef8331158e3bf446843318e9207a40df817d0bf214bc2cd85e301ea15fc20487090e261c946938f9c834f025c3a48423037e122c547886110da20ec433884b10ca35942c6870f073e3e7c1cd872708721b6c4f68a4d14fe19a4170837b1dfa06a40d38ac70bc644da192c5e11dd90c0e10981a8834f069c80340f38e7a) (q (ReplayFast.packedGroup 6 0x1ae2238790808b001401080870026007c0a38099008a31ec0a38ac704ae322403582bd057e0acc2f28c6b03fa45fa022c0050042021c0a38013003e011204cc2ad0bc6011463d824d055a0af415f8c6b186a3a442b88632808b1e4422182f719020eac4f5401f831e0ab42ef8787003e05941b780bf008a0a2405b81f1000608c2022c129055a063c0b2814106de0ab415a85df028e000c15181f11aaa2cdc4e386db1b1d007e2ef8147003e31ec0228ac704ae01ae1568c89057a0afc1598c6b22fe31cc01a8571014e35545c34045855a05045aa8c6b0ec20af4644401f8202051c04c8ac70252095c156917f04961de406180c51d2246ec13e82c31906321c5fe8c6d0906007c022825900d50266156814102520802009c021028e021c0c780050026081404c8165158e111c1294099800a00840c7808700260ab42f1809906de3e9413082891dd607a2144c2ad00de30e48b282818e864672130c0050042021c009818f088e081204cc5e3031e051c10282ad088e31ec04c824d99121d8431986cd1d2230d415d8c6a81330ab415e82bf056631ac1268c348027051c0c7809902ca2b1c009825398f6094c64482578ec21ba46454253855a0af415f82b318d645fc126c80918e502660a3818f055a050404c8201017e004c61c40bf8b2e14bc2ef85f30ebe1d848888a15074e04d443b80be80271e1c009420196aa1d84125402b80562f4a0fecb4718e507b634c8b48810f001401080870f1107a64079036810f021c0fd818f03d205945638701029207b20f4c087031e0ab42ed8597028207f41b78fa503d2111c0ba41e9855a063c04381fd06de3e9415681410b2e17cc223860b03d230e481b90b722cd07f615681410b2e176c29785f316aa37ec6d086d11efa425415282b4810f000c53a818f028e021c0b2870103db2bec6454087831e0ab42ed85970282021c0fd81fd0d6e036461c844303da063c0a382ad02821adc0fd80d904960dbc10082b483fb063c0fe8086849731ac64482c1186908c62b189c68457428c4b48220840f06846f74175855a05d2100cda1054d00860108acc83bf035405380a507e5046628c84a5222a3b3a010c021000a04643c382c503f224ec0fd81de83fb165c156814103f617742f98445088e182c0f481eda0ea0cca0f4c2ad1b4242a47be81a71871077e4bc81df116507864bc869912d9077e37281b59d9211420bacc39206e44446d1411982321e2a05fcdb30d6902662cb85df0be618140d3875d074d0086568802103f225ea002ca4d0236001404c81e9036a29f405f8787150102fe05f8175112a29ca0bac16f036604fc0a48ac703f605b45aa88e70db621ac44888991b1a398c3e98f7714d23e5c5b780df15ca1af48a88ae2817f06cc2ec80bf03961f5444d8fcf10d502fe0d98d470bb21d440c7813f02922b1c0fd8b550db621ac44888991b1a1f4c82281cd07f229c44688175017e29e20dac1df000a026408d81e9036a07b40a381d30d3e0ebc0f041ed959e051c0b781b31b1e0adc36d87c106f643ea0efc005096e02620dac4b703be06d43c38e52836b1e1c0fd8147036a05bc0c781b3075e363c15b81e10db61f041fc87cd11c22a445b782f3157907a654180050132046c56884b70f0e07ec48483af03d2111c18741e9836616542b18105021e353a0f0c16f0366221c14d85a31e81077e7978ac683b306cc8de8a8c837b11140de409981322b320e3c399151906f62208d0a836b06cc0da8ead0f963c0a04cc119013106d62068d4882eb17642ed85970a5e17cc17986db10d622643e981cb027e095c832824d0da21b3c18e82d1111e11742bf416d8bde464a002c0050236047e3c38acc800b001408f816d02ea29f20d6cd6b03f905f605b829082eb001408f816d02e3025c567416d83e626d40f980971355048e56381651fd5047e00280ed010f021c0018aef1672025e37281470856220c3e08fa8810f000c4498aac800b001408c811f012e001408c8086823f001408c89428237000c555411980061e1c55540f18b3606040f08e850e2a1b4c1c5409981322512076c00314e902660fc878a812f07ac4d3408780062aa2013c5d91c7d00860018aae800b1e2c4d481eb1289000e0018021031e10bc00281d30401001600289a8803733ac15d8caa800b009c01083b30496173c430886510da1f3441d8087013239ac21c83f905c206b40c480970de2446c54e83bb0e7603a400286a31575001600d80210766063c001842f01da06c40de81cd054602dc00240ed83ce0814565811d000903a638d8370810f2184436883b10ce00841d981bf01d239ac21c83f901da1d243d6848b05ca0b8488d8a8f010e237a076c1bf000610bc0f6886100420ecc73583f910ce39bc08c801b206a1d0c1f990010caa2b1c7de8a8e81d306fc43088671cde212c00d802101d2108c3a487ad091629141308b5f073a017c33482e104d610c44ee40e987aa0ca400d8021000610bc528823103da291204fc655158d021e0df85950766212c7378087023619a4218409980362932013c24b004e26a453f801910c221b441d88671cde173c00d80210766063c001842f0d3a39a40a3892f01d21edc0b583f90eea40b40d8805f0cd209ac10280991d4a461c35e80f081330b8421783cd09160a344f04027849602644d48021004e) (ReplayFast.packedGroup 6 0xf0e1e1806c87b30e7c05188d087a32a3c1388978879b14bc1ed43c993021b521e1c21703590ef62c688610db6445c43343bb9ace2b1a1d9ce9510ca35941d8c1470b922b1a1d0c50912dd0e361c6896c873f07bc08d4395953a09dc53f43779d2a21943e6827710f22caa18ace9510ce39bc7de41318f7a04c2070c0d101c1028e051811a85df0c543fd42b9876a0e9450740c79b3247b2059cb5f00be2d8433484450491026e10c835e8007173c3998e9510ca39243ac87cd10c620942c780e5027e0ddc36d9109036e17ac00180b306ba0bfc1f082b90136031c6e684b51b4a0c2440182ef177d02e643290da8167163c2e781b70e6617545ed8e9501ca442436d886310ca04fc05e80b906ba209472482ff0eb218c41f040a381661e0c56980b306520ec405181bf16c60e7c83f8395151d0e7e05980a3037e2d8c54783b1072a25140df8b63151e111c19f4395872a2512051c3b106522514051907f07722a3c1cace9510ce39bc1d040a3928a0e54059841d073e0bc41098e9510ca0cfc6b28a8f1d7e1c640c4838b1b5e0c4c18a80e9074e028c563439f928a0ec474a88671cde0e7c54783a1874227b21cfc945072a02cc20e871903120e2c1cf8a9c872b0ec44a281011d2a21943e685cf07290ec60f788de87533e4c52b4379867e2a42137cf89053e102418c8ffd04260d7c6be86fb1b16261a051c25706f2028c00b42578df6057c1af417d9fae1ccc3ac80b70fc1043e0db8fd70e661d640be83e08207040438c818910ea03a41378273021e040c83584ed17c21dfc295915904ad028e34680a305ad0e9e3128e8d230e1a3c34182d8873f06dc74a88651c92218c41285cf22121ccc05b87590d2e2fd219fce950b1e1c3c82a86db067d0e7660e819319d50cfe433884b074a2d843348934816717ec05943098bb20c22085c5cd067d010e0858042840309cc100439b9d3e194a061c4d1018500260048198860b16d418240ff8bf203fa07ac57301e90d1e3998e9510ca1f3443188250b1e06dc8848f5b09e202dc09f87a2861b08741af803305ad03861eb82de81671e244a281ef061a0e6c0f785f90dae10640c483b90de22a7446f81b701c227b4074821305e20d1c69c8cff0165038674a88671cde173c3e1901f156205240708ac6873707bc1cd830d951e3a544338e6f11be422c0cc8fbd061a2ac21cdce9510ca1f342e786d7072b293454e87dd11bd0e36282896e868f3a5443287cd158e123405b8d391c0d038629786f101c1027e800809e861b04fc4468ac6830f105410982f114ae03740c38f9482ef14b40a4853b0ac211fc0cb414d894a146487790530c25050e194807d095503968d1908e814306dc39985eb0e6a45e45ed886310ca03946c68825068e05340a18ff107be350c050830d02ee3c6a1bcd0150d190dde2e6885086e7108427b4371a0be0a3a1b6c14912850dae8bc83438686218a195c32b1eb50d1e29685d10f35031634c80c50bb217f443288451c9213047f2433182ba0cc2192c6db0dc60c92179c13f02ba0bca192c325158d0d0e8018a8e84a3057c2cc82508683440c563433f9aba436a19bc59912cd0cc62f090f28323436c7aa851300c6219c4238e6f03210cae73b8198861f184456343098e6606dc2d643078006272217ec2fd0121043608688da85fb01340288d7285e7391456342e5960e26ec5378b1285c716240a48fb11eb50b862fd8785000900a65e38028813b217c20040138292004a021c04301390b460b7858f1ee90b1621d865485831a2416586470cfd0aee59e8b3f1692140c5a642b7850e0a1432b8f8c82273374639853719c5041e61e86b2820b044c08281068227044c617410798c6041c67b41118d1204446ff41139886043462b41058226041463342b597362f0415d8b7082231d0c152410f856a044467b810f184d0446088811318390ad6621810f17f10aae61a8c550a6e317214dc6a301b10a4613a833c85131b3c5dd41cf839e33e4675826d183905060a08ca1183a099467c42818cc237f213fc00b1fed07b615682a6820707b4081427d88a603f2134c0a70592405a130c3a51299097e0178bec81ab0ab406a425d8b6a46c212cc2230442186c6a042578b663eda033c5b509c5019603280671155094e1298ca7065a31aa129c32b066e31fa126cab511b2142c55c41038206310a0d5c1ab034615fa125c011001a024a118c5e105a5060e2fc8fa2822b060c0f3410f822a043c62b402b80560a3a100c02f0c5d07f601a803d09b907b60f68bf9020a2fea0f6c109021e30ba0f4cbe317aa14dc5c641cf839e30a41338d10839f09ac1348c2282a30af468f4141828230141358cb28283097c12e8c288253237c2888acc815b0b24361405580aa02b2076c51104fd030e3228f8e813313b46b7406791ae019c461406b8d121a4c05882aa808b2d5c0f68a6c804302f40628900803f187431186b28027174c6f6885910aa1f5444b84ad039d0016043800514fa1e1c0764005800a00840438013003e0114035818f02ca178c15680990ebe1d8406186a7006613442649189015e475a061c045000a0ab40098021010e007c03580991dd6063c1b781e8817f05848c48df48133021c010818f02ca178c1b78005055a0a247458033231202648b28d290256054204cc2ad0c1e2d9c8a382810ca9))) (q (ReplayFast.packedGroup 6 0x9041058a2b06be1bec1ab4003953a000c067c7d7151d000e54e89450772111c00140298a3a11bc5b28028814302840dd8a9e81430644050825b1502033c12d82ff066203cc2f085cf0782106c078813f1dce39ea198c25b03221d5a17fc19106d602820c8c0f305fe0cc2050c10f133e043c4d580a105fe03ca050c25b014203cc2f0810f12ba40fc4d781911221096e0dd8b2b021e02840dd80f306622764080837704b60d0a1bbc10f13b20dae7a18b5a86870d0c43041bb81e60cc42cd81bb15390d5e2fb841b0e32232428d82831c3219943d7847a86630d5c05043158bf607fa174c9651cb22542050c2e907620282174c0f30142166c2c685cf06d63d0c8bc831510c621946c687cd1f8607d42f0890911ea106c1e0825b1fc203c212dc51b0b3614bc464866503020f0425e841b0bee17841988eed05de096c2c88447074e069c8c3909f05d10dae08789ab01e6028417fc59b0377163418a40a1953a2b4c0dd858d22f2218c6c68fc310ca39243e68825036e474c25880f30e663f5c18a903f0216028440983e105fe0dac2228dca8377043c4ec81bb0b1a12c47aa80e50db604fc1bb82ff088a0d721bbc1b70b9e218443287cd039a392443188250e66207c085431597b6264c0724303857e33da160c96106ee2ba2102ce411d2903ce56385830b9e17fc4328d650606028c1ca878301e604045638583021e173c2fd85ff10ca3594160831504090f0e1e3821305e20a5c3fa4395953a08140518f4306831e0c56a40a3958e028c4148ac7014620ac1ca40a394fe028c56942c79522402456b40a3840a0d041e180a31df21d2420b83c7151e03cc56385830b9e17fc43288670f9a212c22885a70dc63d5c526813f058e27b2051cad501462b1a1a0cad306822a721e1c0f306af17ec087810103fd053e2f28b8281e72b1c0798357029e29fa1abcac714320d5a1ddc0cd019204f45c2439f95060e4e5bb8a7086af03cc1dd839e81e703cc46f42c79afa020a160c1ff078e0c442098ac51c4212e44998e7503020f642b7889f0cc61e24160820b1aaa0d5c14140f383ea0b1c1e180f3158e081469888671096160c1ed8393078a3de44bd8925151e1e0c7ab86e312f10f6e16383c301e60f6c17b83df951e0cfc4a243db81e62b1c69888671cde212c547870f1f7a25ec4928783074629ac4bc40f3958e34c44328d650b06173c2fd8413077207d41ec83730f1225ec0798f2287b30ee418884e5113d0dce1dc837287870b1c10283c3158e160c5bb8a8e879f00bc016835e87871da42fd8413077207d43c48f2301e625121d9c5fb0d950c56547900915a90b1e18a82c7076307d446a42c7858e1e0c56383151a6221946b289611d7e2caa1cfc10f13350c561638ac7062a1e0c0fa910312090e5608789aa862b1e0c563900d158e440c4a340a187f2106c78c80a112b10b1e54e82051e862b52102c10f135106ee087886e832b043c48741598b36180c216909c8137056404d41698b9e172a087c065023503fe032912c81eb1fbc16f40a38e5a38d204cca8315ae09c4549406583d617ec1cf8205128a043c03287830b1e3a544338e6f14920264548810f17ee251204cc945021e051c051839f00ca006407a841d037e1e0c2fc81891ff61c647338195088a0c747c48ea510ea124c86786611db60f6c04c83cd0a5e28c407f857f07021504642410f87b2028c03289451d2a043c4338e6f10961e0c1cf85fb058e2b740dd817316c23ef45af870f074a19a4563805f1dc216645e4816915ed0b1e1ec89451d2a043c4338e6f109621946b280a3073e17ec75f8ac7151e424c0b9908b16c22d7c3878af10cd2017c770859917922bd40b4c4491315043e07a81bf014601943c18019128a0e7c0c48ffb0e32399c22280df10ea3e2476d88ed150221b43dd88651aca3afc56383cd17c22bd48368af081eb01943c1894501ea09dc5fb8b2a81eb251405180650f060e7c47680f5021e05a456341bba1162bca0b4c58f16022ba454785d502e61c3c845909315ea3b84578414b8ad21c4c6fd410f9d2a219c73789e51f7a402a07ac0a3073e2514032878311da3a544328e490f9a218c41285cf01ea065417f84471602043c57440f59d2a21943e685cf15d21f7452a4065928a3a544338e6f0b1e019452480f4813f11148a44065928a3a544338e6f10960e5420a81bf23a61d0c1f980650146027c0a583cf1f7a2d8469a8199158e19a436d813f0bc618e41bd86331aaa166432282c7218e467a0a5c065014629c204fc945072a10540df91d30e860fcc2fc80f5062a027a07aca8f00cb05a420c91d3037e1d0c1f8831d07e625141f7818901463a544328d6503760a7c03283bf01d20f7c563816513ca1b6c1e1406582d210640df91d30e860fcc1f789451d2a21946b2814703760a7c1f8831d1cce06241cf85f90b9e052c56385e307be03d438d8a31075e01943ba41bb883206fc3a183f3128a17e43a190010caa0ec20b4c419073e25141f791d30b9e028c0a382771d2a219c47c8169077e0fd4178818901d239bc42583b30bc60ebc7d4902d0eea1b6c334805f051e085c10a89a1226e058409b874103760e2a0b4ce9510ce39bc0a3816904ee28721face9510ca1f340a3843704ee29621f7c0a314fd0f7e2f18d39137e18921cac94501460e521edc1650e02) (q (ReplayFast.packedGroup 6 0x436c433884b007e01044f68fd1049201e4558404181e603c4547403f8cea14c430c803e800317ec08781ff088a000201fc5311baa0cda003c58f02de1f2482d4001809206cc001800107f2105c0dd40018092000c079852f0b9e17ec01f814305ee1e243a486e10002001c02f812d024e0484039808b002e37445db83f10bc20c6435b804109fa3fd437d821b175630e409f82cd126d01060d985cf0bf60aec30088650f9a055c52640078002000c2fd803f0f121d2437082f7009203cc003828d051e42fc841821b0022016c033804102f6431c038907123da0fb2038d0010d7613fa020c945009200fc00080070bf61e24001874905ee0a34841806704720044147821b217e17dc0a181b301e614bc2e7905b10ca1f3472480410bc229340e68d63016e04fc097839d057e1d5436d8a3d0aa60d7422c84cb07d201ba020c5fb0d6e036c15d804080cf0bdc146805b01e6173c2cc8dbd093e114c280812b0d6e18044328e490082293437581e121da347a020c5cf0c0221943e681b3149a1bac0e68d630326148c60e40078002000c2fd803f0f120bdc02480070082360c38b80518cae3f62020c74905ee09d4841865d002219c47c5861b054e0bea003c001000617ec01f87890e921b8417b8049028603cc08785cf0b3219b40208285000e037c092804d01d611cc24c827d05a20e343008ca510ca05e448687e712a9001e434866d0cde16643a485f7009a01c42be8fd90d8a35bc3119071000e47bc3b88491025d013637080171ba20fc41f9831905423ff2020c66d0cde000c2fd87890bee0bdc07982750486128402c8a310e26001c35b87450ef5001e29785e101121162000c0030bf600fc3c487490dc20bdc024814304260004093807323720b5a000c049000617ec01f87890e92020c10982f701e603741428a57047200043388e0b1f162eac703813f016e46a2000c04104260a1402d8059047219a415685fb0f1217dc122810106520f5423e85990cde390c75887090e261ddc14f80e11aae0b5c095849902fa04fc026838d184e000400387a719360a4c630404d86be1b6c2e7858f1c5a416a01fc447000601248e987490c6e03cc01f804d00a227b4124824704960d4c30d82a720e2031c1f640518e921b8431b852f0b320144093807500fe005c6e88bb707e2178435b879901f2042a028c24913ba246c2e7905b10ca1f9c4f08e1713cd013607986750a62166430d864105a618ec83882a7014e1dea01fc5fb000601248e987490c6e17dc079852f0b9e095c01f83ed0b820fc414f80c913da0924123805f025a049c0178093043e323c7589053009a01440338fd9057615fc35e8601107a16044338e6f04b60c22064c3ed053a3b0c3a486e10c6e4714064807508d1032634d85990492127c280860110ce246c31c89e0807f1d2437086370a5e03242b3856b0b02423c43188671b1a39bc19885450b2214fc2a18247176e246c01f805f033500fe01f8190866315a47ec86bd0b3216042b585670e921b8431b852f06620d7c123813f02be150448d8bb702de065c02f819086631d2437086370a5e0d2c10e83430bc22edc0c8805f025a04640cd891b07420cc20cdc16f03360ed45af89e0868717ec89b85b120e20a740c8805f025a024c82982bb04b6246c198c83d061319ac4b5425b82de066c1da83a50b150646124891b1eee037c02e801681930c643a486e10c6e17dc297825b0df645d42c8824705fe246c06485e108ee03442a682d707d20642064c5cf20b6219c737884b22ea0bfc3a48637048e0b04066812b019246cc38380170b6216d482981ad0e2e11e433386bd0d42162a17fd0650582033409580c90d36049c24f42c185ae0b7c14f86b084b71d2431b85cf058208441af813f04b6091c02f891b059b163c0b78e8f20b508461a582110aa10b063a486e11d060944160835f059a049c03a82d7053a3b72166c2cd0256032428f42cd85ae1e7414e854709390b061288e830e921b8431b834b226e41c414e801700ea096e12489ec84af1d2437086750a62166410f825705a618fc31d907105be0a7409581270d3612620edc2a107e506ee74988fb1291064623280d110ee0b7a0bec2d705b202dc09580d1023a1914862868703b63ad427d858f0719055e67b81cd057e3472085c34b0e71039673a829f053a0c4422d80cf06b20d6c0af81570df636c2067ce75053a12e410e821f1ab2247a050c4d50cf6135a024c00301e6474c314837280072b4c02480cf0006043c81f899a8093033c00180a101ca01240fa81b7021e06448be88c08093436c43287cd1fae219c737884b1c92218c399810b0bf606dc08785cf0bd606540c8917d096a266454788c1061205f45b08b5f05ea2efc135804881cb033c86d88650f9a3f5c05b8863104a1634072813f0e66042c34b8f550db606dc05080f307720d7c0dd859b1e2e0a0c3de845714560d4c223879e8377033c00180a10772436c43287cd1fae3d5436d8733021606dc0878195032245f425d899911820bd41a34191821e273a067c10f133e000e0678003207e29fa067c0f3019e166c0508b2103ea05a447c40cf800606cc16040038006033c54e4003800606cc05080f303ea03c454e82cd032245f44714191859a03cc55f80f182ba166c1418181078e14bc2fb87190836146c70c82ef0cc6) (ReplayFast.packedGroup 6 0x23e030809500c2023c4bf409583d60194491408f80c227ac4f0804104e2277a043c8eb012e240a030cad30132021c07c816d030a07cc222899f00c207cc0fc83b523ba308c5638095011e111c305895d1e72412408241858132021c07c816d0f0a05bc0308ad5153a0b8c0c2416d813207e44a380f9013207cc0fc8191127e243c0b6840b1281064604c81f903222522067c31101ca033c5638e5f06b5021e04c808703e623020d1c16d061d021e04c80f9032211142fd81f903e6021c17988e2810f22dc45488b5115e22542f7813f1122021c1ee8be51e4906463c2809881f3026407c84130f0a07e422280790352033c18880e51c420d6c0f18528830b05b4563410b92fa258c176891881f302643c28ad303f207cc07c810b00c22a3c4d484a315a9042e46988bb1cb2238a07cc94705d224f204cc09900ca2b3204ccacd03fe026407980e10006104c22280f301ca042c07c89da821711140778ad281f3042c4d540e18b3614bc070409981f2026400181908133111c07c819101f207fc22080f3088a21842c688671096026410e8a93133a2a440c281a2843b166c2978f3b043a19a4175854f04790266220809907460eb42c6899d030a29c204cc86110ce212c2c680f30b3614bc2228bbd047a08744ce858d030a026210ecf3b1eae19a436d825f048d03e613e8447082e1d2431b81ff01f2028c56640f98b3614bc20b87490bee111407c804d02ba1bec01f8249048e08746d48591053e0fc46e88eb11b0903e620b8251088a166c07c80d70462091a179ca6f11a9078e29981e285d3252472c890e85ab043c222890b00b2249a166cad1081a269a163c059128d0b060018a8c854f043c566429380062b3a141c2f3010d09f60018acc84bf013407c4231846214c212dc7491ba20fca12bc40d11a5094620b87490201093612489ee849703cc4eb421f828e063c10f832b16ad087e10f8b28848b09dc4bd423f843a00342cb85db047d090e1748914847f11dc07a422796aa2b1a10fc95f012e2b9a108c8f7120623ac45f8e5111e504c62e185b509ae0b5426a40c38e860dd42f191c91d563554061803b026104a6094824c84170e0446e420581e62b320ecc4b713bd06ee3c281a98bf6021a0d1c1b30e5a351c76c8a70833724bc4ce4191934e076456841858b9e0104163410b9dbe266a04cc86110ce212c2e7858d058e042c38580988217163439286e50b1a0e7a016c02d017d03e62cd810b01f10406008800d17e5035e07a80d7020105f607989ea82f7245c4ea89d917ee26d20b8cafd02e225d20abc4b7159d052e08780570b1e043c2e785ff10ce212c02b81470d3a412c2af84631375015e02b89188287043c2e78fcd121d046683a8dc920e503d686f879c81af178476190711bd20a7400780d701ea190c160410b9b863ccc5f6854d001e37a476141018b36178476181010aa2056c6938c0d01e90406080845f006e0b02080c0d701ea191416040f98b36370c8e485511d86056c1138d2681df03cc02c80eb8bf6166c297878901c306042fb87191bde146a068c9b11305032610b82150b220a247ef888f0715026e06882c920e244da03cc31d1cc10166001804101e6043c2fd91d3082e1d2403c82f103fe01641c480bf007200b40198a57051e0a1416b82df0e323fec11b8edb00523e2a02cc0f3000601048e980790bf6043c20b82f103fe17dc04d8f67019203845d78fe914be022c52b828500b2390a070cda11ece1d2429787191ff636bc36283bb00520b7c7058d9d00fa178408c40c99b423d9c3a481b3042a2eec2c884d907da0fc4362829d038203bc064409b8082026c06ec06d14fd026e001804123a601e420b81b30136032653f820507a102e638b8713029616d40d6409b842a1d2438c8daf01360e2c18d8f2081370614790407f8b221b4c7184079821e17ec0ff91d305ea01e404d8003082e1d2431b804101e600fc03f89450db606cc10280b9048e41544f940b98366081412f824913bd01fe4a287490c6e06cc2e7820520b6219c4258e6f00fe091c4ef4079800601048e9841705ea06cc2e785fb1ff608fc18e809b00f23d9c6d08bbb20f61b1416f80b702560eec82985b106163db4847409b827e358c3e680b880f3000c079804123a6105c7fd823f06360bd401f8079013601b449d409b81e6370c2a8856b0db2198410581cf124901e60d985cf040a416c433884b1cde01fc03c8599066e0bfa03fcdc30aa2166403cc9df1e5629da03ac2db05be0a7414f82150c4a35640744073878e05742cd831112660a0c1ac83390c520d4a026c15302ba166c776835f06ba16cc10e8211052e3c82020c001078e03cc0ae859b000601048e980f100e6111c0788749082e17dc1e3859b0a5e013437d8075010201dc0d1808d21063d3c0d485911ba20fc203ac04d0e9217dc29786030afa05fc7ec8a570b220fb4761868f054901363a4815d0b363c5c1af8e8701361ef414b808d21060134146407381e6019c36d8a8f0b1a436c433884b1eae27b2033c35f02160d72020c0010006474c033830121b6219c425858d01e6057420b874902a60f1c0208fd11eae2ac436d829704a23c82033c0f30002474c07880030e92105c01183c702ba166c29780670786409c10980831c161bec0d18f4e80cf105c1e380f301e21d240a9815d0c6e)))) (q (q (ReplayFast.packedGroup 6 0x8c178806a80971114030804d0056013c209831112ae39d44998e210c16457414e8237046a18a4042402b809a07cc015807f009a018402782130046012c17887850c12023402a852f011e034411f86fb01ea020c07d4055809602341728ac700c2013c1098445074a3ef479687a50db6222c1af8b61215a19a402a88c4811b042c4ac40839c2e0b92015c07f009a00ac027407f83f20136041808d009e01840258789009a01fa027c1bb009e02360258292809f020c3c4804f08260184222804b0e32388c1288daf0636020403f4083809607fc0328ace809f013c3c4808d0106012c04a80031622087c4bb4095803214bc03082f1088a105c12881ff20f2415c7c483c909160a7c05c404f8f12020c025804f05250236025809515fd013e03082f1088a105c128804e8107012c03fc0f3159d012e030808d04260bc4025807f010608fc068844101230e4410985db0b2e14bc2f982f1088a07e4305809901422f4c1a48f4f046e062c0488b8881433a0c229834f070e3b5424c827b092d0266297835f20ca382c5e9809103163d3a041c445011a012c3c280610426026403f85f305e2020c303844100d702842998d7f0e9e26244028be9045a0f5c857806b05de034c6ac40a184260bc4222835f00f242bc226910f061a35ec703409980fe012c03084450826181c305808d062238844ab8e7522ba08dc11a829d010b02147038be90c86028401d8098810b00cc69280990c92028203fc04b03e6012c042808d00fe023c36d80610be6165c10981f905e208fc068839101ea04fc3c280f881f7084c178844506ca3d3c0c68e0a81f339cc1218bcd1509023e03082f1047e111410981f9142a3b04047862101fa0d9207ac52f042611141ac8b7b20ca04e47a7836480ff012c0f9804b010a2b1c3c281f900fe04fc07a9011151d03d6722824280ff012c042808d03f2111403082130f0a2b1c2e882f106b20d7c40286db1afe01fc703805f016e0f4c121814910a605bc0b989b681af31ac6578537196d03462ed859701a2003407a40858096020c046802b80c2084c1788445010a00ac2cb85db047e0d941a486590cba0bf4142402b80c2084c178844501ae2314609802b1f26201470340d7842635f485683a8810b018410982f10b3a02142ed823f01a21484741906508a611048ba80a081a3176c2f9859301a21e72042c06104260bc422280d7118a02145d786190a6611343fc40d78426111417887851afa42b452b866d0b3a17cc2478085089a058c119876d026615fa050c5c101420fb204ccd6b1ba2005c1f8831f035902360dd804a810707e4025405580c2084c222835f06b60f3c7c9808f1975014612b88ba809709f402a80510f1210540f581bf00c2084c17884451f1209443a4840916c6020c0c3829f0632122c07c808d079a09bc7fe815f00960452046c0fb1af901463c4805500c2105c3a481ff1df2013456380a3088a020c3348d7d027e17643718b0f0a79013677c8749082e1114297859b02ba013404183c30df6014202ac0550f1101d60e4807480ab01540018a7d011a0154001844500c20bc404c81eb010d026620d80190e321dfc0ff8e23052a29f428d81810e3217dc3728a0b11ba2b1c2cd88c91bce2a6c73983d3027e02dc7f3810509d621c2043c09712850156046841b00321c643bf8061088a09440678099037e07ac7338f8910ea021c02a84f309ea29f40c4841b0e3200642fb8445024614bc2e3857f0a7e150403682cb0592040a04cc0cf08361c646d781ff1c460c6c04c80818a5e0202067c41b0e3236bc079810f0a5e07fc0aa80818b36005c464808102b63f22046c789012a02340b84087810e22c2046c095011a0fe40de81c714f9023604a80cf00320184178844503d608440468afd0dca2a3c1cc8ceb1a2a206c14483690efe09cc0e89145184502360468adb13662b9c7e184070fb21f3441384be811b1b9404680d707322a3a06bcd151036382c0d28f58811b02341478669151e1b941cc837d0e46308c67589c1110204240d981791ee5033e04a801900c20bc4222841704a2033c0ff907920ae3e248af83c9053e122c06b80b9879a03e410b8215017e02e47ec86c1026e360c2958fb320d104de2cc846f030503e614382852386412416f40d7958e048c57c8adb129a098479640cf80c20bc4222841704a202540278099958e282c53e409580c20bc4222800301e6043c20b825103fe013e2cd852f003217dc0278217042a0254028809903823c8403b817f051a016c067857e812b166c29780d7012a19b404c40d78bee07047909023019f1c4c758829f131902661f9829f0bee3ac47ec80990cc2197c0d5828c81330fcc1f881ad1ade0c7c790817f1cd901462fb8f4f0ce215f4028409587e60a7c1f885f70c4a3ac418f90231e41013e2cd80190bee035c2f0809501320a1c027828e8133166c2978fe905a63d3c0cf8e84812b0234741828f14ae297c811408f80c2084c17884451d823a0c60687f080f30d7c09b835a80c301844f78061011e02543c281f303f2246c461807912fe27c443f89e280f3263c222841300f2033c0ec40958132018404a4099811e01844f5844501de25fa047c06113de01844f0808f00c202640f9897f1cb227c204cc785011f0184047818f03fe025603289ea811f018404781f91235) (q (ReplayFast.packedGroup 6 0x6400081811c46146c18d82810cc20fcc0e1808f2122405c037408f96ce40dc6ec8dcf033a42cc0368d69233d023604080c71b9501561f6907106360152043c3e9200202ba042c0bd11fd013e61c8e0916cd0126032804f0ea2012203fc00100fd020e3be8b66810336648f7407f950e1e2202fc00100c1014618d841301d20bdc00085e100a2018474880558b2201fa028cf8b00be0dbc7758370809f013c0008051239e21943e68a4300aa051c495405f8d06041a02acd631e063b644ca405180aa01441df87510006104c02780010bf601642c08dcb211e0c6c43287e700be3a442c8807f0bc22bd45fb896c80ff42248f5405f877e104c3a880590ad603a42cc82f700021e2400c8ffb00c21adc7c586830bc2027c359802d1879016620982f70002017c3c480191ff6018474880591d8616442a88969017d01ae363869480b33a4430a4051888a0004027806b13ba01d402885990cea298468840518ea2000c2098001009e01ac4ee807500aa08ac02f83b30032111c02c80511a26266452a904f126d01667fd84130a5e00042f08231041e0a041f683f306360e0c044814d00b101d61d6892c80d7111402787510006104c2e68001076600647fd844700d6160426f908f0502219483883f30f9a06c40e681cb016e04fc81b806f187a088a035c0031ff6111c20980010456017c030c85716cd017e35b85e1003e40ec83d911120ea41cc3128d6b03821a241fb40598e3217dc3f24055809e0c52028c99714a612dc498404f83ea013c2cd8001076617dc0788019034e106c8c3851b0e32166c0c0852f0ea2000c0288f5d1db603840aa851b0a5e166c464805b0782106c0408de7016a2eda028c7510006106c8c3851b0a5e166c46487190bee060400088711b72306c22381051199013e2cd8181078214bc3a880010bf6000c2098073009e07d402883b300321c6428d8ffb019e3d740e18edb07e501463a8800308260f040c0804f0b3607d40aa800100e614bc1d985f700321c64464851b1ff6069c4388daf09d602040e183cd0d6e0e0468e8c57088e0c0a027c75101d5012e0ad9004803b0b34546400180021e1c566801d03de26a4028804b009d01461a08000809703cc2228051082603940258a7e80a3016407980010df20dec2f18445176a04fc02880551496243c74a88671cde06644ce405980960164028858d0726266a02cc0010f06015407985e30096111458186f906f62ed409f886110ce39bc4a48199152501460f7801c8097012c02a805f021e065413b899e809703cc00080550096178c2e7810f088a1c2c2c6886110ce212c02c84130bd2017c0288061032a051c80e8bcf02d61b6c0748d391aa9018633b8727075e2f7a028c5e9003a0bd422284130e161d0c1948599007e1b6c3b08fff0e420ebc1d6866900a2242a02fd17b00aa2512028c051046a341202cc86110ce39bc0258055021e01640cd890e80b340a48bd893c8097012c02a80010f060914087896522f62712025c00101e601543c1810f088a017c2f1886110ca1f3402c804b027e358c4ed405f86f6016636d8057828645ec4bd405583ea007201fc5e30e86110408c403b8bc24722000c01d03de00740fd8000800f0e9477140018f12015400080070076000a000c001000f1e14566400180aa015c0008445003a0bd4003833f1339001e000886110ce39bc42580030e92105c00e82f50c6e2a3c059898e800300740fa8001003a0bd4222837910c2219c73780030e92105c2e780a30b1a007417a8445057218dc78a8007027e017c01f824c80af015400e81f5121e00044a3403b803a0bd42228373145a0c4456282510f521c34109857b1ab24574090812500761264705405585c21e2402a805900ae000c53e40598f12015402b8003159e00740fa808680af015c53e801d088a07d44da80591501014602883bb00e9015e02b801d03ea05c202bc019003a0bd4222841b03ea461c38c886110ce212c02b86db1ece3684362806100d6020c03f40578146106c00e82f5088a07d402b806b02f645ec4bc4083875a3e9c80e897880ff0b548bd899080d711140778097122d018638081011b5e03240148e0b00fa417c016813c80af098c00c918700ae00b405f8051042a0adc341828f046e18ec830405784c601b404d821500ea0b2c3454055803a07d402a8a7d1286025c0ab89d680ab29fc00e81f500aa0ebc827814a80ab1114163805680a302fc06688c6805700ac105402380a2238a00ec0230f0e2b34032801d159a008c026c78315aa013c4d4401d809a07fc566858d088e03cc0aa859b0046178c2228413003a06048c18743020201ac02a85010ec21bd40308f211b62187c14f81ad05b20b6c42e89b1026215248aa406b81e605542cd85e3088a104c00e818123061d0c08080550ec21bd40308f211b62187c14f81ad05b6217405b9155027e06c44424061a10e418c16f405582aa178c0c091830e8604040618d550a9644a43528db0803b06048c183111cea054c00e88fd0475013602a8acd009a01940ff404d809a047c011404d83d626a40118783009a2a3a02ac7870045013e7a18a9c809b40a456a402b81da00aa025d13700d900ae59f850f1691008e025807f00c20134015804f0f0a11043038023088201340158061009e084c17880d1047e0242011c4450426) (ReplayFast.packedGroup 6 0x1b6c4238e6f23ba16545638e8316aa28544e5813f0892018c0cb8f530aba1c7c24440a383f622cc48381a31181009e04d800514fe2b340fd80a3120e23042058751004e0a0c7b586db044d028e0008a4d0ea207ec05e8055012a16ec1e98325169502860fd88de813707cc566408f800229342a8808e812b0a6415389a881172ec45e082af1735020e3948113056647a468d4081a2822482012c923074a2832007c001149a11140078a950c96428c37c8d8906a615dc19487870ec2111c3758083004a0afc6448081185500960008a4d0dd6366421787c719ce31ec67a8c1d06c6064c012883f108609544118cbd076e0cf40e7402599f646140128cf908fa19d2041c445001e1d84000864b0aee293422386eb0f0e428c1a98a95188630d45fc80818326099c0418080801f111c0008d99001e191c11280390c6600342578a4d158e203c048400f888e0004526800f0aee186c30c861d012a1b742d784450093022c8ab80490133344c04bc71f1a3d02563a18d55029e2d1c2209070801f3d2c00780011b3229342238441012a1d0c76987e9011d025600084470fc60142007c0012122340c0078c31088e0142007c0010442003c00682230c3a186c8488f4b0e8602541918413142d02563a180010f1d0246340872905560ac4639853719b9023e03e8ac68117455c0ee8cea81073a7c0be408192460084087891d12161e0c814892880fb1ca415582bf1912346c29b8d2280eb347465882bd19ed01ce347862480e319ac5a1406f9966054467c406b8002020c52640058652001202dc05300b6019200cc0190f1101a62f0907b0aa5016e19d833500b501963168ad880c32e44590405f8002377a02dcc4519c9016616c82fa80af186484240558962030434c86b701b2316a028c06f05b62932026c4a71b661352025c397209d01261598cdf19c61c7c66a403f8f06046a016cacd004302540328021009900a62f1852f206e2d9c31380cb0ec21d7c26481170d99008622280291ff600040248783149e2a1c01084130bf600b417b803f03ea01642b585991b96014435b80611d22015405686eb15020ebc4bc403f80521e0c051402d80521e0c0518447009200a43c18001150e03840388ffb004207bc209802d1b32161471c805505020922016c7830002293c0258b008053104c00091d30e86015c1df8029062239d425c89330ade04447698d5509ca2b1c36d80728053008402b83bf23a6104c17b81f50e8600040148e9101e6178c01691650aa61b6c52185cf1f9a24da016ce910e86178c31a91651b96154c04387610ae201ba014c02100ae0efc8e9841305ee07d43a18001085e38ec01f88cf0bc6290c016802900be016c433886080bf0ccc043811880b739bc425828f0cd217a42f18e3b0e861b6c7058e310542016c1f88dd121ba04fc2c68fa90e421c2c49c405b9cde212c2f1831b002e437409f8fa9125500a61428237051e17a42f1874307da0fcc18d83850b8600a43b390730b323e2a014c7611c1638c4014806a805b178c3a1807d011604b4093802d1ba201b41f883f30ec2021c80083e70e0d00fe02b802123a603cc1df82f71c76104c0fa800100be400402d8285051e08dc01f405b8e8601f40938dd1058900fe20981f50e8600042f1805f200200fc1a480871b95015e20991d30042000402b805b077207d45628e751c4224cc0408f230dee369c112405b80ae104c8e98001214642446aa825920e1015e8e9805707720c441ac835b027e1b6c37c887b158d015e22280f300b6474c209800100d2277403a8a43088e023c36d91cf10ce212c02b408f8002277403a8743011d01a68e985e30a5e016c3a1802108260004223805f200200fc034867513be467c0d0824703720a947088c2880d301a4048403f888e178c3a180010b3200fc3b08c390c1e04ac8e08770812319d40a089ec811f00fc0368599005a19d453081b9184901a63a18127005a30e43b0806c80bf178c1f6903716ce0c6c3b08de10d99016e0fa8020809701a41048cab075625e2010c04b012217ec0ff84470092012c3c18ffb0122025c0008a4f011e146c20983c10302460c3a48a8700be3a445dd8273031e01240008a4f0bee03cc297859b034e00ec2a888c9004204fc6f3805a812f000435b820d0d061acc322803b0145023e1e08001150e1e0c07082f9011d01ce8b683588097012c0008f990bf607fc000804b00e603ca038c10f13fa01a64c8917b124d016e1b08c5517f2316c0348c2e8097043c2fd804b03fd015e2c68fff00ad012e07985fb012a025c22383c10302178c025800107361d0c209918302aa166c02d80e900e2069403b843d1ba2005c0ed862480e3104c04f828506923ff411a8dd103b6005a02dc1810bc60e6c3a1859b0a5e27740d081a70c1a0b9c1078241040e1e5424a801100b60e140d785c107da0fc408883cb00e235542a483051792149c0f28a61037230b2025c59b0095025e079809508260f040c091830136111c0c083c101d200041cd859b012e06bc0ad8099009d026e079800108260f040c0918305f2178c000839b0782166c0c0852f012e06bc0ad804f0ec2472404c82cf0e3613441c7843b1bdd02662f1829b0d4605d204bc5e30736166c0d28e1b1d561d84027409580922b4a048c0011d49012602487510145023e20987011ff6))) (q (q (ReplayFast.packedGroup 6 0x196000810701ae1784297844709a2131421d85c707d6019202ac0190002039400d80dd01ae178473f856500020064344852f021d006e06e844700020154344867b003605ac081406d81ea079a02ac4450226111c0008019004e07bc0368109221e0152089c0dd01ae111c00081310eca134c01386890206044a098c447000204c4013814b01cb0fac072414b81ba04c422380270d12000421d82b5021d04c606e867b03d60062083c5c50b7216fc2da83e9020d037622280dc81d31d2407440dd888e01640bd83e907d613a4053800102a2183c06e8033026202f40fa844d0bc2052a06ec35f01b905ee223806a82930dbc01d85a4811b21dc0464029805205220bcc11500a105d6675832f19cd05ce7d085c682e31334723415f829e0d6453f415d806a02b20a7c2531eb104e646a840b1175047e5b8822f178103365d88b7105622f02032c0cd0001016e19d8c3480a7016c0298065023e0ac4674832d19e1047e02d811f18a1048e3c18002823f016c56c832d1891044e223801b80021dcc62c871f088a006c62540ad800202b41e280a281ff024456340d7800205ac72340d5882e0fb2038c0d101fd00b60ae91d8805309b43d84019888e009c0b880190ec2000472386270116190c03c80a509a2034c342811301f6012c6d080ed08821dfc2b4854d23560d3c1f64019888e000404580270c4e05c434b802902261114016811f11421334268803b158e035c0af80d50c761aa469590b30e5600641af813f034a027c24d875300e1035e2238001004e044c01980d6823f00a401681fe80f3044c6d9812d06fe1d7c6f2402d82e200a4016405586be29fa016c001088e009c08987871c8e07e42688a150212443c06b4029888e009c0b880010052044c06b402983ea111c0138033088a1134000850d024e04fc0fd808b0c4e05c402a8079005200b409c40798226391c3af812280ab00040b88447004e044c0fa8033088a11340ba807906b6143408e8127027e07ec05b808b0c4e0c6402a81390ebe047c2688e830c26053c73f858100ba197411c8178827300040b88447004e044c0b981fb03ea02dc723813909a23a0c73f8f8b0b0214e40bcd0b30cee3ad416e802482eb05cc53f41138eca134c72340d7804e1b340138001158e1fdc3948113055e035a0b9c1f5088e009c222806d86520ccc6f1806c82e3111c02c416d86b629fa0b5c783009505a601080051599058e0078c8e800b17ec3c2800480bb159c2b5805c82bf228406a84d3014a34ac3af812c8163191c01c80a28137038c07280b10135056e3448154826704cc30e8d26824b04940069180828b186c0a2408787d6021a0abc24b060d01c60388a3e80831d44020415583da0002013d037004d054e1a580ce82a32e6c5ee82bd178105366158c1d057a30120a5c0e30b8d01ce32b8072829306e40a48265193d052613581b8811b36cc322808c80c31a3c03040ef8c8203bc07580508027191c00941478c8e05020a2c61f094e3eaa07fc0f109a902ee6798c530562336a04ac70303d9012e08d8009800a173c0108a8f000202540d98179009640a44bd905b1e320b44431886510ce20743e6884b1cde358c0e681450176101c004404b812a012c53f811b000a03cc0108a8f1d3e01048148b5a812b046c00280ff1351012e08d800501fe0084547804b012a406c48b404b828e046c00280f300422a3c000804b0292052c5ad897b03ea166c483845102d21f345a5886520ca43045a2414b809606cc2e780011d5a39643e5897921c607d44824149823600140108a8f028e40a408d800501e60084547804b12f60ef475541478236001409f8a4b023600140108a8f027e0c8407f8095122d050e15681de82830ab46e9413d855a340a043c2ad010d013e156804e80cf0ab403340018002293209cc2ad207504de156827e808b0ab4022401f855a007a099c2ad1a5104c61568fa4825b0ab41a84125855a203a091c2ad227504861568744823f0ab42254119855a428208bc2ad23690456156857082230ab480b410f855a0a92085c2ad0c6904261568604820f0ab46ca4103855a3a02080c2ad1bbd03f615686f281f70ab410640f9855a3e6a07ac2ad1bd503c61568e9081df0ab48dd40ed855a3b42075c2ad1b8103a6156919c81cb0ab475d40e3855a4002070c2ad22c9036e1568c1081b30ab46dd40d3855a3df2068c2ad1b59033e1568eea819b0ab46ff40cb855a427a064c2ad1b21031e1568fdc81870ab454a40c1855a3c1a05fc2ad1d1502f61568e0c81730ab46cf40b5855a3662059c2ad1b5502be1568d6c815b0ab411440a3855a0892050c2ad05f1026e15682a2811b0ab435c4063855a036a030c2ad0551009e16b8a4c80270ab43594005959a47540028a7f159a009c0fc80a1000229342ec875103f6004c0f989a9036611440da8e590f961f545478d8d1cc6226c145916307f2018c03089611eee33247cb80df09022c8a031c3b90db6000438683111c4224cc02a8f0706b6190404682c30402073c51a4055882639d2009c97b165a004c0f989da802707ec0008a4d0ea201545a580bd03a605bc22887cb0f9e36347378f7701be038c28a8b4500262db48218ac7148218a45474027800229343a88acd03f6026c01380a300aa2b540008a4d017a06dc2ec85bb122e273c3ee83d30f9e) (ReplayFast.packedGroup 6 0xc6402680171fea13e410d856700cd005e000805702520aec01e80a280071e24220803b088e001c02883eb0efe1c5c2b4800b069a0d2c18c808f000619343124003800e000c01d800b062e111c0038051054211041f587890efe15a41a5834d011e000405a857d068a1bac18882051d0e056454783a503c1002e223800b002e0074563800101e21c14897809100aa01f200ec001001629fc00b8ac701e200740008003088a1c04020401d819e034400684450e02000400e8052802f007c005800101e200ec22286eb005e000c0258021063629fc2c88045002e41f4011404b803e000c0178001088a1bac059813314fe005e00b833b00b60afc63d402f803e000422286eb0006012c53f8041065a030c63d82bf1869007e005800101e2035c067801f00d1002e01d800100161104003812507d9002e007803b00020144222805f03863d2c04a8f4b01b200bc00585b50e86038402883e507d216e408f810b0bda372c087861f23a1017e028803b0e860004078805f08260fc4031912f00c1018e2f18087021501860008ac71b1201f202fc03b0e860004078844107e202cc6aa85e3158e44bc03e405b80b6005a009c01318e60acc63d404d80260c0c62b404b988e0afc673404780023b4c3b38ac7216a01f2021c00100061f1c15f8c5280831bac00b8175065e0afc623403f829e0064199403b807609f201ecffd1a0900ee01f804a8027046c001c001088e111468984411a32012c3c2800309d22b340108a8f06c60d9c6838cc701660a4404b8d228007012c223803b00b200d42208001000604dc12d8036800700ec67080131a42012c3c18785023a04ac0938c691a3a30ac0218acd07aa000a01dc001088234642228d13007a0d8c683801b0026012c05380e9230e02cc6918769088e10bc01d8291013100f6009804b0882000405380e9230e2a3a01dcd1919f63484663824f06ce080c08087f307aa20bc207401380961da42208d19088a344c2238cfb000210bc01d8cc7049e0d9c01e8013014e03240308c6907aa011c355840e802705a401e84451a26110468c803b198e0d9c223804b0f061e140008059006a013408881ef151a2a444ce8041002501363c2801104b60b0201ec4451a26110468c803b198e0d9c2238cfb049e012c3b48001085e01440648c69008e1fcc417840f07aa032a01dc04b0f0a110468c84451a26111c0008acd00422a3c05c836300b2341c14880b3009100de025878502462b3200bc0171a45009e15381fe8033030c00c8037004d00663b080c30c8619ec72380d3028205c4313808b09a2134c342804d023234ac01d80190f2500ee09a80c303f607dc6f0910f06aa02240f8850d0f1646ac0938ffb1c16027200cc1ef003100a6199816c8047058401d8166802b0054071809b015e07042e3401d8002056c03e401799fa0afc62e401380a2016401a80d901de0122003c0230276006c0098035014a005c00085c50362035c014815309a61b3426684d1206212bc05b8ac7026e07ec0fa905f007a07bc0e283e3000e03cc4a1848d0f9636344d3816f003a075a003cac700021e0c0a3877f0ad215e4384849901e625c44a180070be205bc24687cb0f9e39bc42a8177186e1b8c5a0400782ae001c4dc403d82760c440f781c48047004c000801b01ae00a40a984d30d9a134481884af0c8e008c189803d158e07a403c403d81ae134c36684cd09a2111c2ba803d08823eb201ec5f50bf2184c07b8bc30fd62e040868bd88047004c000801b01ae00a40a984d30d9a13443238ac703d201e42f985f70036000406b8029002619ec0a984d30d9a2b1c3c4875f0882035c00984d10002006c0a980290c8e0fcc88e87eb00f1004e0b5844101ae018c26784470002006c6478679002603346d98023007a017c189831109961e240fd81f3038a02ac05d81050272238a01ec0010026051c34291868047006c02f8345088e000403180b5007a035c26584c5099e0d2c0148013028e007c64786850cf21a04066808d036204ec19381c31ba206fc01187851fb215a474387a1158e0a5c03d81ff025e037c03286e302ae43f40ea87d90f9a3bc2032cac70dc6055c87e90a512ed008e00084470f1207ec07380230175018e02f801b0696000406b802900c6111c0008ac7191e0242011c1050045018e2f091ec80bf035c00d80010052034483e80cf01e2111c07f8055824a0002014c0c30da60d343b0916b01e201a200dc4470002006c014802709d200de344876101a500a60008055088e035c02c80a700c600dc4508127023a054430780f902421114220801b0da600a431e807300be38c470586911aae01ac52b83e902e60c443b186fe80bf3cd40f6405580361b4c223800100aa01643078151014e017c1f583e900ca07b2014c001088e01bc03a8445024e053404f849b090a00a45144065894e019202fc44700aa017c02c40658c36171c0a285e10df9015600d86d3088e00043b0864309a6015470086270032022c0f78109064e04b4700801903e6000407d8761088217148c3878880ab000402a8107037e006202ac01b0ec21104000919101a5006e06e80d7088e000400d852f0bc2110402a85f903de019401384d10d9a00cc08c8e7f018e17147bf406580aa110406e80d700361784000810700ca39fc2b5806c80ab006c06e801900aa)) (q (ReplayFast.packedGroup 5 0x36375800303ea2a3c1d28944800f002400080070b6e029c0f6861b02ba03ac00182f70012001401d84e503ea0f7c5664007800e003c002800d0f11003e00480050076000c000800f05ee11041f690711aaa0d340bc4007800a00ec0038020801b001401d80d5000e0004002803b082e002401a825b02421d241f9800320e2170c3c180d50b22111c222812702560474038825d069602d4009800d04ea01747438ac7000a000c0fa80f306d90036024800080130014223844100060034274812b0002054402c8009014e00ec13c800303ea0004222801b1d8617041ac80bd09aa432c00a910e801b0004222801b02be00640144009888200ec53f800303ea0004222801b1d86170401f8333029e13a40b285491e7a02fa001c00300360004222844702be00a400c84e90066013a001c001000602d400b8009095e044445080a90bba182c26a4009802e000400180b5022e2b1c0078009003a02d402880b101da0242004c01703f2000400180b5022e003c64780a1158e000405a800d00fa00e485780a30c360022006c00f0002192c6bf80a3001a002200bc003002e000405a800f0076007c008802302c6111c22284410f12047c7618409176e07fc01681ed0c3635fc06040238076008622083ec803f00ec001800f000200d413481370882096c3c4401d8002000c05040178002001409e800a801305540284003888200dc00484e5000600d400080fd04d20fb4838834b0166001400b8eed1d0a256c0ff4017888e0004001826907da001c00484e50166455c1a58ac7006a050c3a5874d088a020c3d08ffd009100260018035088e00040789031022a09a408888a122ae052406d8083158d000e2228447000200243c18785000600ec00583ed1d86170420487490432323c0ff83f10dc2010c0e18dd1002e05fc3018ac7003a140400f84dd08921e8414b813f15862b3200fc00b02fe180c0008445088e1bac01d84e5000614ac01885a1179209d4547808506ce0d8c61d401d89b601342308f850055005e82f807703fd0046005803b0006111c007821904360d2c3a1834d000e011a001c03b088e001c02883eb0002002c1a2811f06960c4418c87890bee000c34780b90eee36fc087800d0022178403080b50c9a119c3128073007a197c14681ab004d0046223800700a2000400187891b7e0034008811f0bee1a3c01d83eb021e002c18880b9068a1bac18c85e7002e007405180731fea426c146401d8a020d341a2834b00760c44000821b0c82193419b80671e2e024c2c08249004a020406289ee802f111c0038051000236fc00680e30192002c01d831101721a3c1a683450696) (ReplayFast.packedGroup 2 0x11b088200140048007002205ac01d800300023b0c1f685c1001e002c17b80b5191e1372005c00500760024003801107da05ac64780050076002400380111d86000400785c10016137405a84e50c9a07f4056800c801f0024002803b000e05ac005807f0002111c00380d7088a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24313 : (runProg 6 (evenMask 217) (s24313,get4 s24313 0) p24313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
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
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2194 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h56 h60 h64 h78 h80 h87 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4405 u23 23) u56 56) u87 87) u120 120)
  have u81 := (R (R (R (R Z4406 u23 23) u56 56) u87 87) u120 120)
  have u33 := (R (R (R (R Z4407 u23 23) u56 56) u87 87) u120 120)
  have u97 := (R (R (R (R Z4408 u23 23) u56 56) u87 87) u120 120)
  have u14 := (R (R (R (R (R Z5111 u23 23) u56 56) u78 78) u87 87) u120 120)
  have good : Claims4 f s24313 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3525,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 (R Z826 u78 78) 80),Z5352,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨Z1578,Z6781,Z1578,Z1578⟩,(R (R Z2459 u16 16) u64 64)⟩,⟨⟨Z181,Z3858,Z181,Z181⟩,⟨Z1033,(R (R Z5519 u23 23) u87 87),Z1033,Z1033⟩,⟨Z1850,(R (R Z7248 u30 30) u94 94),Z1850,Z1850⟩,(R u49 Z2700 49)⟩,⟨⟨Z353,Z4881,Z353,Z353⟩,⟨Z1255,(R (R Z5648 u56 56) u120 120),Z1255,Z1255⟩,⟨Z2049,(R (R Z7688 u30 30) u94 94),Z2049,Z2049⟩,(R Z2995 u124 124)⟩,⟨⟨(R u107 Z548 107),Z5195,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1399,(R (R Z6136 u30 30) u94 94),Z1399,Z1399⟩,Z2242,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3578,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z930 u81 81),Z5372,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1611,Z6835,Z1611,Z1611⟩,(R u113 Z2512 113)⟩,⟨⟨(R u1 Z213 1),Z3882,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1088,(R (R Z5541 u23 23) u87 87),Z1088,Z1088⟩,⟨Z1889,(R (R Z7425 u30 30) u94 94),Z1889,Z1889⟩,(R Z2760 u56 56)⟩,⟨⟨(R u80 Z384 80),Z4944,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1302 u81 81),(R (R Z5728 u56 56) u120 120),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨Z2086,(R (R Z7791 u30 30) u94 94),Z2086,Z2086⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z593,(R (R Z5225 u23 23) u87 87),Z593,Z593⟩,⟨Z1421,Z6332,Z1421,Z1421⟩,(R u107 Z2277 107),Z3326⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨(R (R Z985 u81 81) u87 87),(R (R Z5414 u56 56) u120 120),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R u128 (R u80 Z1661 80) 128),Z6972,(R u128 (R u80 Z1661 80) 128),(R u128 (R u80 Z1661 80) 128)⟩,(R u113 Z2552 113)⟩,⟨⟨Z263,(R (R Z4780 u56 56) u120 120),Z263,Z263⟩,⟨Z1114,(R (R (R (R Z5568 u23 23) u56 56) u87 87) u120 120),Z1114,Z1114⟩,⟨Z1967,(R (R Z7513 u30 30) u94 94),Z1967,Z1967⟩,Z2830⟩,⟨⟨(R u14 Z460 14),(R (R Z4970 u23 23) u87 87),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R Z1330 u30 30),Z5809,(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2194,(R u109 Z3139 109)⟩,⟨⟨(R u109 Z663 109),Z5263,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1445,(R (R Z6458 u30 30) u94 94),Z1445,Z1445⟩,(R u109 Z2325 109),Z3433⟩⟩,⟨⟨⟨Z158,Z3756,Z158,Z158⟩,⟨Z1003,(R (R Z5477 u56 56) u120 120),Z1003,Z1003⟩,⟨(R Z1778 u97 97),Z7076,(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2614 113)⟩,⟨⟨Z302,(R (R Z4824 u23 23) u87 87),Z302,Z302⟩,⟨Z1201,Z5598,Z1201,Z1201⟩,⟨Z2006,(R (R Z7601 u30 30) u94 94),Z2006,Z2006⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z506 u78 78),(R (R Z5008 u56 56) u120 120),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1360,Z5972,Z1360,Z1360⟩,(R u43 Z2225 43),(R u128 Z3195 128)⟩,⟨⟨(R u80 Z755 80),(R (R Z5328 u23 23) u87 87),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1491 u30 30),(R (R Z6592 u30 30) u94 94),(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u109 Z2360 109),Z3467⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3553,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z894,Z5356,Z894,Z894⟩,⟨Z1585,Z6789,Z1585,Z1585⟩,(R u128 (R u80 Z2480 80) 128)⟩,⟨⟨Z185,Z3863,Z185,Z185⟩,⟨Z1038,(R (R Z5524 u23 23) u87 87),Z1038,Z1038⟩,⟨Z1861,(R (R Z7261 u30 30) u94 94),Z1861,Z1861⟩,(R u113 Z2714 113)⟩,⟨⟨Z359,Z4903,Z359,Z359⟩,⟨(R Z1275 u17 17),Z5664,(R Z1275 u17 17),(R Z1275 u17 17)⟩,⟨Z2054,(R (R Z7703 u30 30) u94 94),Z2054,Z2054⟩,Z2999⟩,⟨⟨(R u107 Z557 107),Z5200,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1408,Z6156,Z1408,Z1408⟩,(R u43 Z2246 43),(R u128 (R (R Z3311 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3595,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z934 u81 81),(R (R Z5386 u56 56) u120 120),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1620 u87 87),(R (R Z6851 u30 30) u94 94),(R Z1620 u87 87),(R Z1620 u87 87)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u65 Z227 65),Z4734,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1093 u81 81),(R (R Z5546 u23 23) u87 87),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨(R u109 Z1925 109),Z7440,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2777⟩,⟨⟨(R u80 Z393 80),Z4951,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1307,Z5745,Z1307,Z1307⟩,(R Z2100 u120 120),(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u80 Z608 80),(R (R (R (R Z5231 u23 23) u56 56) u87 87) u120 120),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R u60 Z1426 60),(R (R Z6368 u30 30) u94 94),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2310 45),Z3352⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3656,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z991,(R (R Z5421 u23 23) u87 87),Z991,Z991⟩,⟨Z1731,Z6990,Z1731,Z1731⟩,(R u113 Z2556 113)⟩,⟨⟨Z276,Z4794,Z276,Z276⟩,⟨Z1127,(R (R Z5575 u23 23) u87 87),Z1127,Z1127⟩,⟨Z1979,Z7552,Z1979,Z1979⟩,(R (R Z2838 u87 87) u120 120)⟩,⟨⟨(R u14 Z472 14),(R (R Z4978 u23 23) u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1337,(R (R Z5828 u56 56) u120 120),Z1337,Z1337⟩,Z2201,(R u109 Z3147 109)⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z5275,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1453,(R (R Z6500 u30 30) u94 94),Z1453,Z1453⟩,(R u45 Z2330 45),Z3439⟩⟩,⟨⟨⟨Z163,Z3762,Z163,Z163⟩,⟨Z1007,Z5494,Z1007,Z1007⟩,⟨(R Z1782 u97 97),(R (R Z7141 u30 30) u94 94),(R Z1782 u97 97),(R Z1782 u97 97)⟩,Z2628⟩,⟨⟨Z328,Z4828,Z328,Z328⟩,⟨(R Z1222 u23 23),(R (R Z5604 u56 56) u120 120),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2026,Z7641,Z2026,Z2026⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z511 u78 78),Z5016,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1371,Z6000,Z1371,Z1371⟩,(R u107 Z2229 107),Z3211⟩,⟨⟨(R u80 Z808 80),(R (R Z5333 u23 23) u87 87),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1509,Z6612,Z1509,Z1509⟩,Z2382,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3560,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z908 u17 17),Z5362,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R Z1598 u23 23),Z6796,(R Z1598 u23 23),(R Z1598 u23 23)⟩,(R u49 Z2492 49)⟩,⟨⟨Z189,Z3873,Z189,Z189⟩,⟨Z1042,(R (R Z5530 u23 23) u87 87),Z1042,Z1042⟩,⟨Z1875,Z7400,Z1875,Z1875⟩,(R u113 Z2725 113)⟩,⟨⟨Z366,Z4924,Z366,Z366⟩,⟨Z1281,Z5700,Z1281,Z1281⟩,⟨Z2064,(R (R Z7736 u30 30) u94 94),Z2064,Z2064⟩,(R u43 Z3018 43)⟩,⟨⟨Z573,Z5206,Z573,Z573⟩,⟨Z1412,Z6204,Z1412,Z1412⟩,(R u60 (R u43 Z2250 43) 60),(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z959 u17 17) u23 23),Z5402,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R (R Z1647 u30 30) u64 64),Z6906,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,(R u49 Z2527 49)⟩,⟨⟨(R u65 Z237 65),Z4746,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1098,(R (R (R (R Z5555 u23 23) u56 56) u87 87) u120 120),Z1098,Z1098⟩,⟨Z1943,(R (R Z7455 u30 30) u94 94),Z1943,Z1943⟩,(R Z2781 u120 120)⟩,⟨⟨(R u1 Z414 1),Z4958,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1315,(R (R Z5764 u56 56) u120 120),Z1315,Z1315⟩,(R u109 (R u107 Z2140 107) 109),(R u45 Z3113 45)⟩,⟨⟨Z618,Z5241,Z618,Z618⟩,⟨(R u60 Z1431 60),(R (R Z6414 u30 30) u94 94),(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u109 Z2315 109),Z3372⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3707,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z995,(R (R Z5430 u23 23) u87 87),Z995,Z995⟩,⟨(R Z1756 u33 33),Z6999,(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u49 Z2578 49)⟩,⟨⟨Z289,(R (R Z4813 u23 23) u87 87),Z289,Z289⟩,⟨Z1134,(R (R Z5580 u23 23) u87 87),Z1134,Z1134⟩,⟨Z1988,Z7584,Z1988,Z1988⟩,(R u113 Z2924 113)⟩,⟨⟨Z483,Z4991,Z483,Z483⟩,⟨Z1347,(R (R Z5853 u56 56) u120 120),Z1347,Z1347⟩,Z2205,Z3158⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z5291,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R Z1464 u124 124),Z6552,(R Z1464 u124 124),(R Z1464 u124 124)⟩,(R u45 Z2335 45),Z3455⟩⟩,⟨⟨⟨Z167,Z3810,Z167,Z167⟩,⟨Z1017,(R (R Z5509 u23 23) u87 87),Z1017,Z1017⟩,⟨(R u107 Z1818 107),Z7217,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z335,Z4839,Z335,Z335⟩,⟨Z1238,(R (R Z5621 u56 56) u120 120),Z1238,Z1238⟩,⟨Z2035,Z7650,Z2035,Z2035⟩,Z2979⟩,⟨⟨(R u43 Z521 43),Z5042,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1378,(R (R Z6066 u30 30) u94 94),Z1378,Z1378⟩,(R u107 Z2234 107),(R Z3236 u64 64)⟩,⟨⟨(R u80 Z812 80),(R (R Z5339 u23 23) u87 87),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1515 u94 94),Z6640,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u45 (R u43 Z2395 43) 45),Z3501⟩⟩⟩,⟨⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨Z923,Z5367,Z923,Z923⟩,⟨Z1604,Z6814,Z1604,Z1604⟩,(R u113 Z2506 113)⟩,⟨⟨(R u1 Z195 1),Z3878,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1067 u17 17),(R (R Z5536 u23 23) u87 87),(R Z1067 u17 17),(R Z1067 u17 17)⟩,⟨Z1885,(R (R Z7414 u30 30) u94 94),Z1885,Z1885⟩,Z2754⟩,⟨⟨(R Z375 u16 16),Z4935,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1287,Z5712,Z1287,Z1287⟩,⟨Z2079,(R (R Z7772 u30 30) u94 94),Z2079,Z2079⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z588 u16 16),(R (R Z5218 u56 56) u120 120),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u60 Z1417 60),Z6312,(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u107 Z2270 107),Z3322⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3618,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z972,Z5407,Z972,Z972⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z6937 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2532 49)⟩,⟨⟨(R u14 Z249 14),Z4768,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1105,(R (R Z5561 u23 23) u87 87),Z1105,Z1105⟩,⟨Z1957,Z7490,Z1957,Z1957⟩,Z2785⟩,⟨⟨(R u65 Z446 65),Z4965,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1322,Z5788,Z1322,Z1322⟩,Z2176,(R u45 Z3121 45)⟩,⟨⟨(R u45 Z634 45),Z5253,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1440,Z6432,Z1440,Z1440⟩,(R u109 Z2321 109),Z3395⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3715,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z999,(R (R Z5460 u56 56) u120 120),Z999,Z999⟩,⟨Z1772,(R (R Z7004 u30 30) u94 94),Z1772,Z1772⟩,(R u113 Z2603 113)⟩,⟨⟨(R Z297 u78 78),(R (R Z4818 u23 23) u87 87),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1143 u94 94),Z5592,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1992,Z7595,Z1992,Z1992⟩,Z2942⟩,⟨⟨Z499,Z5000,Z499,Z499⟩,⟨(R Z1354 u94 94),Z5868,(R Z1354 u94 94),(R Z1354 u94 94)⟩,(R u43 Z2221 43),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R Z748 u16 16),(R (R Z5308 u56 56) u120 120),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1487 u30 30),(R (R Z6580 u30 30) u94 94),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u45 (R u14 Z2339 14) 45),Z3462⟩⟩,⟨⟨⟨Z176,Z3823,Z176,Z176⟩,⟨Z1022,(R (R Z5513 u23 23) u87 87),Z1022,Z1022⟩,⟨(R u107 Z1830 107),Z7228,(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2681⟩,⟨⟨(R Z349 u87 87),(R (R Z4855 u56 56) u120 120),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1250 u87 87) u120 120),Z5638,(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨Z2044,(R (R Z7655 u30 30) u94 94),Z2044,Z2044⟩,Z2991⟩,⟨⟨(R u43 Z531 43),(R (R Z5052 u56 56) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1388,Z6076,Z1388,Z1388⟩,(R u107 Z2238 107),(R u128 Z3244 128)⟩,⟨⟨(R u80 Z822 80),Z5347,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1572,(R (R Z6722 u30 30) u94 94),Z1572,Z1572⟩,(R u109 (R u107 Z2421 107) 109),Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3545,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R Z827 u78 78) 80),Z5353,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨Z1579,Z6782,Z1579,Z1579⟩,(R (R Z2460 u16 16) u64 64)⟩,⟨⟨Z182,Z3859,Z182,Z182⟩,⟨Z1034,(R (R Z5520 u23 23) u87 87),Z1034,Z1034⟩,⟨Z1853,(R (R Z7258 u30 30) u94 94),Z1853,Z1853⟩,(R u113 Z2708 113)⟩,⟨⟨Z354,Z4896,Z354,Z354⟩,⟨Z1257,(R (R Z5649 u56 56) u120 120),Z1257,Z1257⟩,⟨Z2050,Z7693,Z2050,Z2050⟩,(R Z2996 u124 124)⟩,⟨⟨(R u107 Z551 107),Z5196,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1400,Z6140,Z1400,Z1400⟩,(R u43 Z2243 43),(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3585,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z931 u81 81),Z5377,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1614,(R (R Z6839 u30 30) u94 94),Z1614,Z1614⟩,(R u113 Z2515 113)⟩,⟨⟨(R u65 Z221 65),Z3883,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1089 u81 81) u87 87),(R (R Z5542 u23 23) u87 87),(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨(R u45 Z1892 45),Z7429,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2768⟩,⟨⟨(R u80 Z387 80),Z4947,(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1304 u81 81),(R (R Z5734 u56 56) u120 120),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2088,(R (R Z7792 u30 30) u94 94),Z2088,Z2088⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u80 Z596 80),(R (R Z5227 u23 23) u87 87),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R u60 Z1422 60),Z6352,(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u45 Z2300 45),Z3328⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z988 u81 81) u87 87),(R (R Z5418 u23 23) u87 87),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u128 Z1669 128),(R (R Z6973 u30 30) u94 94),(R u128 Z1669 128),(R u128 Z1669 128)⟩,(R u113 Z2553 113)⟩,⟨⟨(R u14 Z264 14),(R (R Z4785 u23 23) u87 87),(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1122,(R (R Z5571 u23 23) u87 87),Z1122,Z1122⟩,⟨Z1968,(R (R Z7522 u30 30) u94 94),Z1968,Z1968⟩,(R (R Z2835 u87 87) u120 120)⟩,⟨⟨(R u14 Z466 14),(R (R Z4974 u23 23) u87 87),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1333 u30 30),(R (R Z5812 u56 56) u120 120),(R Z1333 u30 30),(R Z1333 u30 30)⟩,Z2195,(R u109 Z3141 109)⟩,⟨⟨(R u109 Z664 109),Z5266,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1447,(R (R Z6460 u30 30) u94 94),Z1447,Z1447⟩,(R u109 Z2326 109),Z3434⟩⟩,⟨⟨⟨Z159,Z3758,Z159,Z159⟩,⟨Z1004,Z5481,Z1004,Z1004⟩,⟨(R Z1779 u97 97),(R (R Z7109 u30 30) u94 94),(R Z1779 u97 97),(R Z1779 u97 97)⟩,(R u113 Z2616 113)⟩,⟨⟨Z309,(R (R Z4825 u23 23) u87 87),Z309,Z309⟩,⟨Z1212,Z5600,Z1212,Z1212⟩,⟨Z2017,(R (R Z7603 u30 30) u94 94),Z2017,Z2017⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z507 u78 78),Z5010,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1361,Z5984,Z1361,Z1361⟩,(R u107 Z2226 107),(R u128 Z3196 128)⟩,⟨⟨(R u80 Z758 80),(R (R Z5329 u23 23) u87 87),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1504,(R (R Z6594 u30 30) u94 94),Z1504,Z1504⟩,(R u109 Z2361 109),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3555,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z904 u17 17),Z5357,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨Z1588,Z6793,Z1588,Z1588⟩,(R u128 (R u80 Z2481 80) 128)⟩,⟨⟨Z186,Z3864,Z186,Z186⟩,⟨Z1039,(R (R Z5526 u23 23) u87 87),Z1039,Z1039⟩,⟨Z1862,(R (R Z7263 u30 30) u94 94),Z1862,Z1862⟩,(R u113 Z2718 113)⟩,⟨⟨Z360,Z4921,Z360,Z360⟩,⟨(R Z1276 u17 17),Z5693,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨Z2058,(R (R Z7733 u30 30) u94 94),Z2058,Z2058⟩,(R u60 (R u43 Z3005 43) 60)⟩,⟨⟨(R u107 Z558 107),Z5201,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1409,Z6184,Z1409,Z1409⟩,(R u43 Z2247 43),(R u128 (R (R Z3312 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3596,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z936,Z5392,Z936,Z936⟩,⟨(R Z1622 u87 87),(R (R Z6852 u30 30) u94 94),(R Z1622 u87 87),(R Z1622 u87 87)⟩,(R u49 Z2524 49)⟩,⟨⟨(R u65 Z231 65),(R (R Z4737 u23 23) u87 87),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R (R (R Z5547 u23 23) u56 56) u87 87) u120 120),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u109 Z1930 109),(R (R Z7444 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2778⟩,⟨⟨(R u80 Z394 80),(R (R Z4952 u23 23) u87 87),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1309,(R (R Z5748 u56 56) u120 120),Z1309,Z1309⟩,(R Z2101 u120 120),Z3105⟩,⟨⟨(R u80 Z609 80),(R (R Z5233 u23 23) u87 87),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1427,Z6372,Z1427,Z1427⟩,(R u45 Z2311 45),Z3353⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3672,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z992,(R (R Z5425 u23 23) u87 87),Z992,Z992⟩,⟨Z1742,(R (R Z6992 u30 30) u94 94),Z1742,Z1742⟩,(R u113 Z2557 113)⟩,⟨⟨Z277,Z4798,Z277,Z277⟩,⟨Z1128,(R (R Z5576 u23 23) u87 87),Z1128,Z1128⟩,⟨Z1981,Z7568,Z1981,Z1981⟩,(R Z2839 u87 87)⟩,⟨⟨Z475,Z4979,Z475,Z475⟩,⟨Z1341,(R (R Z5834 u56 56) u120 120),Z1341,Z1341⟩,Z2202,(R u109 Z3150 109)⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5281 u56 56) u120 120),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨(R Z1461 u124 124),(R (R Z6534 u30 30) u94 94),(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u45 Z2331 45),Z3451⟩⟩,⟨⟨⟨Z164,Z3763,Z164,Z164⟩,⟨Z1008,(R (R Z5495 u56 56) u120 120),Z1008,Z1008⟩,⟨Z1784,(R (R Z7193 u30 30) u94 94),Z1784,Z1784⟩,(R u60 Z2648 60)⟩,⟨⟨Z330,Z4833,Z330,Z330⟩,⟨(R (R Z1223 u23 23) u56 56),Z5607,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2028,(R (R Z7643 u30 30) u94 94),Z2028,Z2028⟩,Z2965⟩,⟨⟨Z512,(R (R Z5025 u56 56) u120 120),Z512,Z512⟩,⟨Z1372,Z6012,Z1372,Z1372⟩,(R u107 Z2230 107),(R Z3232 u64 64)⟩,⟨⟨(R u80 Z809 80),(R (R Z5335 u23 23) u87 87),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1510,Z6620,Z1510,Z1510⟩,(R u45 (R u43 Z2383 43) 45),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3561,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z920,Z5363,Z920,Z920⟩,⟨Z1599,Z6801,Z1599,Z1599⟩,(R u49 Z2495 49)⟩,⟨⟨Z191,Z3874,Z191,Z191⟩,⟨(R (R Z1063 u17 17) u23 23),(R (R Z5531 u23 23) u87 87),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z1876,Z7401,Z1876,Z1876⟩,(R u113 Z2726 113)⟩,⟨⟨Z369,Z4925,Z369,Z369⟩,⟨Z1283,Z5707,Z1283,Z1283⟩,⟨Z2067,(R (R Z7737 u30 30) u94 94),Z2067,Z2067⟩,(R u107 Z3037 107)⟩,⟨⟨Z579,Z5207,Z579,Z579⟩,⟨Z1413,Z6220,Z1413,Z1413⟩,(R u43 Z2251 43),(R u128 (R (R Z3316 u120 120) u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z960 u17 17),Z5403,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z6907,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2528 49)⟩,⟨⟨(R u65 Z239 65),(R (R Z4747 u56 56) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1099,(R (R Z5558 u23 23) u87 87),Z1099,Z1099⟩,⟨Z1946,(R (R Z7456 u30 30) u94 94),Z1946,Z1946⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z434 65),Z4960,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1316,Z5767,Z1316,Z1316⟩,(R u109 (R u107 Z2141 107) 109),(R u45 Z3115 45)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5242,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u60 Z1432 60),(R (R Z6416 u30 30) u94 94),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u109 Z2316 109),Z3385⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z996,Z5435,Z996,Z996⟩,⟨Z1768,(R (R Z7001 u30 30) u94 94),Z1768,Z1768⟩,(R u49 Z2579 49)⟩,⟨⟨Z292,(R (R Z4814 u23 23) u87 87),Z292,Z292⟩,⟨Z1137,(R (R (R (R Z5582 u23 23) u56 56) u87 87) u120 120),Z1137,Z1137⟩,⟨Z1989,Z7586,Z1989,Z1989⟩,(R u113 Z2928 113)⟩,⟨⟨Z488,Z4992,Z488,Z488⟩,⟨Z1348,Z5855,Z1348,Z1348⟩,Z2206,(R Z3179 u64 64)⟩,⟨⟨Z724,Z5302,Z724,Z724⟩,⟨(R Z1465 u124 124),(R (R Z6572 u30 30) u94 94),(R Z1465 u124 124),(R Z1465 u124 124)⟩,(R u45 (R u14 Z2336 14) 45),Z3456⟩⟩,⟨⟨⟨Z173,Z3811,Z173,Z173⟩,⟨Z1018,(R (R Z5510 u23 23) u87 87),Z1018,Z1018⟩,⟨(R u107 Z1819 107),(R (R Z7218 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z341,Z4844,Z341,Z341⟩,⟨Z1239,Z5623,Z1239,Z1239⟩,⟨Z2038,(R (R Z7652 u30 30) u94 94),Z2038,Z2038⟩,Z2982⟩,⟨⟨(R u43 Z522 43),(R (R Z5043 u56 56) u120 120),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1383,(R (R Z6068 u30 30) u94 94),Z1383,Z1383⟩,(R u107 Z2235 107),(R u128 Z3238 128)⟩,⟨⟨(R u80 Z813 80),Z5340,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1516 u94 94),Z6676,(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u109 (R u107 Z2409 107) 109),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z924,Z5368,Z924,Z924⟩,⟨Z1605,Z6819,Z1605,Z1605⟩,(R u113 Z2507 113)⟩,⟨⟨(R u1 Z200 1),Z3879,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1068 u17 17) u23 23),(R (R Z5537 u23 23) u87 87),(R (R Z1068 u17 17) u23 23),(R (R Z1068 u17 17) u23 23)⟩,⟨Z1886,Z7417,Z1886,Z1886⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z377 u16 16),(R (R Z4938 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1292,Z5715,Z1292,Z1292⟩,⟨Z2080,(R (R Z7778 u30 30) u94 94),Z2080,Z2080⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z590 u16 16),(R (R Z5222 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1418,(R (R Z6314 u30 30) u94 94),Z1418,Z1418⟩,(R u107 Z2272 107),Z3323⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z982,Z5410,Z982,Z982⟩,⟨(R u128 Z1658 128),Z6948,(R u128 Z1658 128),(R u128 Z1658 128)⟩,(R u113 Z2549 113)⟩,⟨⟨(R u14 Z255 14),(R (R Z4770 u23 23) u87 87),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1107,(R (R (R (R Z5562 u23 23) u56 56) u87 87) u120 120),Z1107,Z1107⟩,⟨Z1959,Z7502,Z1959,Z1959⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z449 65),(R (R Z4966 u23 23) u87 87),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1323,(R (R Z5792 u56 56) u120 120),Z1323,Z1323⟩,Z2177,(R u45 Z3124 45)⟩,⟨⟨(R u109 Z657 109),Z5256,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1441,Z6444,Z1441,Z1441⟩,(R u109 Z2322 109),Z3399⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1000,Z5473,Z1000,Z1000⟩,⟨Z1774,(R (R Z7005 u30 30) u94 94),Z1774,Z1774⟩,(R u113 Z2604 113)⟩,⟨⟨(R Z298 u78 78),(R (R Z4820 u23 23) u87 87),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1145 u94 94),Z5593,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1993,(R (R Z7597 u30 30) u94 94),Z1993,Z1993⟩,Z2946⟩,⟨⟨Z500,Z5002,Z500,Z500⟩,⟨(R Z1355 u94 94),(R (R Z5871 u56 56) u120 120),(R Z1355 u94 94),(R Z1355 u94 94)⟩,(R u43 Z2222 43),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z749 u16 16),(R (R Z5309 u56 56) u120 120),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1488 u30 30),(R (R Z6584 u30 30) u94 94),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u109 Z2356 109),Z3463⟩⟩,⟨⟨⟨Z177,Z3830,Z177,Z177⟩,⟨Z1025,(R (R Z5515 u23 23) u87 87),Z1025,Z1025⟩,⟨(R Z1833 u97 97),(R (R Z7229 u30 30) u94 94),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u49 Z2682 49)⟩,⟨⟨(R Z350 u87 87),Z4857,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R Z5639 u56 56) u120 120),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨Z2046,(R (R Z7656 u30 30) u94 94),Z2046,Z2046⟩,Z2992⟩,⟨⟨(R u107 Z542 107),(R (R Z5053 u56 56) u120 120),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1391,Z6084,Z1391,Z1391⟩,(R u107 Z2239 107),(R u128 Z3246 128)⟩,⟨⟨(R u80 Z823 80),(R (R Z5348 u56 56) u120 120),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1573,(R (R Z6739 u30 30) u94 94),Z1573,Z1573⟩,Z2435,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R Z829 u78 78) 80),Z5354,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,⟨Z1582,(R (R Z6784 u30 30) u94 94),Z1582,Z1582⟩,(R u80 Z2476 80)⟩,⟨⟨Z183,Z3860,Z183,Z183⟩,⟨Z1036,(R (R Z5521 u23 23) u87 87),Z1036,Z1036⟩,⟨Z1856,(R (R Z7259 u30 30) u94 94),Z1856,Z1856⟩,(R u113 Z2712 113)⟩,⟨⟨Z356,(R (R Z4899 u56 56) u120 120),Z356,Z356⟩,⟨Z1266,(R (R Z5659 u56 56) u120 120),Z1266,Z1266⟩,⟨Z2051,(R (R Z7697 u30 30) u94 94),Z2051,Z2051⟩,Z2997⟩,⟨⟨(R u107 Z554 107),Z5197,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1401,Z6144,Z1401,Z1401⟩,(R u43 Z2244 43),(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3589,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z932 u81 81),Z5381,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1617,Z6843,Z1617,Z1617⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨⟨(R u65 Z225 65),Z3885,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1090 u81 81) u87 87),(R (R Z5543 u23 23) u87 87),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨(R u109 Z1918 109),Z7434,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2769⟩,⟨⟨(R u80 Z388 80),(R (R Z4948 u56 56) u120 120),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1305 u81 81),Z5738,(R Z1305 u81 81),(R Z1305 u81 81)⟩,Z2090,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u80 Z602 80),(R (R Z5229 u23 23) u87 87),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R u60 Z1423 60),Z6356,(R u60 Z1423 60),(R u60 Z1423 60)⟩,(R u45 Z2301 45),Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3641,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z989,(R (R Z5419 u23 23) u87 87),Z989,Z989⟩,⟨(R u128 (R u80 Z1670 80) 128),Z6982,(R u128 (R u80 Z1670 80) 128),(R u128 (R u80 Z1670 80) 128)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u14 Z267 14),Z4787,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1124,(R (R Z5572 u23 23) u87 87),Z1124,Z1124⟩,⟨Z1975,Z7526,Z1975,Z1975⟩,(R (R Z2836 u87 87) u120 120)⟩,⟨⟨(R u14 Z470 14),(R (R (R (R Z4975 u23 23) u56 56) u87 87) u120 120),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1335,(R (R Z5813 u56 56) u120 120),Z1335,Z1335⟩,Z2197,(R u109 Z3143 109)⟩,⟨⟨(R Z665 u78 78),Z5267,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1450,Z6464,Z1450,Z1450⟩,(R u109 Z2327 109),Z3436⟩⟩,⟨⟨⟨Z160,Z3759,Z160,Z160⟩,⟨Z1005,Z5483,Z1005,Z1005⟩,⟨(R Z1780 u97 97),(R (R Z7128 u30 30) u94 94),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u113 Z2617 113)⟩,⟨⟨(R Z321 u23 23),Z4826,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1215,Z5601,Z1215,Z1215⟩,⟨Z2018,Z7633,Z2018,Z2018⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z508 u78 78),Z5011,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1362,Z5992,Z1362,Z1362⟩,(R u107 Z2227 107),(R u128 Z3198 128)⟩,⟨⟨Z764,(R (R Z5331 u23 23) u87 87),Z764,Z764⟩,⟨Z1506,(R (R Z6596 u30 30) u94 94),Z1506,Z1506⟩,(R u109 Z2363 109),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3557,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z905 u17 17),Z5358,(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1591,Z6794,Z1591,Z1591⟩,(R u49 Z2490 49)⟩,⟨⟨Z187,Z3866,Z187,Z187⟩,⟨Z1040,(R (R Z5527 u23 23) u87 87),Z1040,Z1040⟩,⟨Z1863,Z7398,Z1863,Z1863⟩,(R u113 Z2719 113)⟩,⟨⟨Z363,Z4922,Z363,Z363⟩,⟨(R Z1278 u17 17),Z5696,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2060,(R (R Z7734 u30 30) u94 94),Z2060,Z2060⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z559,Z5203,Z559,Z559⟩,⟨Z1410,(R (R Z6198 u30 30) u94 94),Z1410,Z1410⟩,(R u60 (R u43 Z2248 43) 60),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3609,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z957 u17 17) u23 23),Z5396,(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨(R Z1623 u87 87),Z6869,(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z232 65),Z4738,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R (R Z5549 u23 23) u87 87),Z1095,Z1095⟩,⟨(R u109 Z1931 109),Z7448,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2779⟩,⟨⟨(R u80 Z397 80),Z4953,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1310,(R (R Z5749 u56 56) u120 120),Z1310,Z1310⟩,(R u45 (R u43 Z2103 43) 45),(R u45 Z3108 45)⟩,⟨⟨(R u80 Z610 80),(R (R Z5234 u23 23) u87 87),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨(R u60 Z1428 60),Z6388,(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2312 45),Z3357⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3675,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z993,(R (R (R (R Z5427 u23 23) u56 56) u87 87) u120 120),Z993,Z993⟩,⟨(R Z1754 u33 33),Z6995,(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2558 113)⟩,⟨⟨Z285,(R (R Z4799 u23 23) u87 87),Z285,Z285⟩,⟨Z1131,(R (R (R (R Z5577 u23 23) u56 56) u87 87) u120 120),Z1131,Z1131⟩,⟨Z1985,(R (R Z7569 u30 30) u94 94),Z1985,Z1985⟩,(R u49 Z2902 49)⟩,⟨⟨(R u14 Z477 14),Z4986,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1342,(R (R Z5843 u56 56) u120 120),Z1342,Z1342⟩,Z2203,(R u109 Z3151 109)⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z5284,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R Z1462 u124 124),(R (R Z6536 u30 30) u94 94),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u45 Z2332 45),Z3452⟩⟩,⟨⟨⟨Z165,Z3764,Z165,Z165⟩,⟨Z1009,(R (R Z5499 u56 56) u120 120),Z1009,Z1009⟩,⟨(R u43 Z1789 43),(R (R Z7206 u30 30) u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2664⟩,⟨⟨Z331,(R (R Z4834 u56 56) u120 120),Z331,Z331⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R Z5613 u56 56) u120 120),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2032,Z7647,Z2032,Z2032⟩,Z2971⟩,⟨⟨(R u43 Z516 43),(R (R Z5032 u56 56) u120 120),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1373,Z6016,Z1373,Z1373⟩,(R u107 Z2232 107),(R Z3234 u64 64)⟩,⟨⟨(R u80 Z810 80),(R (R (R (R Z5336 u23 23) u56 56) u87 87) u120 120),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1513 u94 94),Z6624,(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u45 (R u43 Z2393 43) 45),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z921,Z5365,Z921,Z921⟩,⟨Z1601,Z6802,Z1601,Z1601⟩,(R u49 Z2496 49)⟩,⟨⟨Z192,Z3875,Z192,Z192⟩,⟨(R (R Z1064 u17 17) u23 23),(R (R Z5532 u23 23) u87 87),(R (R Z1064 u17 17) u23 23),(R (R Z1064 u17 17) u23 23)⟩,⟨Z1879,Z7406,Z1879,Z1879⟩,Z2731⟩,⟨⟨Z372,Z4926,Z372,Z372⟩,⟨Z1284,Z5709,Z1284,Z1284⟩,⟨Z2076,(R (R Z7739 u30 30) u94 94),Z2076,Z2076⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z586 u16 16),Z5209,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1414,Z6296,Z1414,Z1414⟩,(R u60 (R u43 Z2252 43) 60),Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z970,(R (R Z5404 u56 56) u120 120),Z970,Z970⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z6908 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2529 49)⟩,⟨⟨Z244,Z4749,Z244,Z244⟩,⟨Z1101,(R (R Z5559 u23 23) u87 87),Z1101,Z1101⟩,⟨Z1953,(R (R Z7457 u30 30) u94 94),Z1953,Z1953⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z437 65),Z4961,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,Z5777,Z1317,Z1317⟩,Z2155,(R u45 Z3117 45)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z5243 u56 56) u120 120),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R u60 Z1433 60),Z6420,(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u109 Z2317 109),Z3388⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3710,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z997,(R (R Z5439 u56 56) u120 120),Z997,Z997⟩,⟨Z1770,(R (R Z7002 u30 30) u94 94),Z1770,Z1770⟩,(R u49 Z2588 49)⟩,⟨⟨(R Z294 u78 78),(R (R Z4815 u23 23) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1140,(R (R (R (R Z5583 u23 23) u56 56) u87 87) u120 120),Z1140,Z1140⟩,⟨Z1990,(R (R Z7588 u30 30) u94 94),Z1990,Z1990⟩,(R u113 Z2934 113)⟩,⟨⟨Z489,Z4994,Z489,Z489⟩,⟨Z1349,(R (R Z5858 u56 56) u120 120),Z1349,Z1349⟩,(R u43 Z2213 43),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R Z746 u16 16),(R (R Z5303 u56 56) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1466,(R (R Z6574 u30 30) u94 94),Z1466,Z1466⟩,(R u45 Z2337 45),Z3458⟩⟩,⟨⟨⟨Z174,Z3813,Z174,Z174⟩,⟨Z1019,(R (R Z5511 u23 23) u87 87),Z1019,Z1019⟩,⟨(R u107 Z1827 107),Z7225,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨(R Z347 u87 87),Z4847,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1241,(R (R Z5628 u56 56) u120 120),Z1241,Z1241⟩,⟨Z2041,(R (R Z7653 u30 30) u94 94),Z2041,Z2041⟩,Z2989⟩,⟨⟨(R u43 Z525 43),(R (R Z5047 u56 56) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1384,Z6070,Z1384,Z1384⟩,(R u107 Z2236 107),(R u128 Z3241 128)⟩,⟨⟨(R u80 Z820 80),Z5341,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨(R Z1517 u94 94),Z6692,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u109 (R u107 Z2419 107) 109),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z926,(R (R Z5369 u56 56) u120 120),Z926,Z926⟩,⟨Z1608,(R (R Z6820 u30 30) u94 94),Z1608,Z1608⟩,(R u113 Z2508 113)⟩,⟨⟨(R u1 Z206 1),Z3880,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1076,(R (R (R (R Z5538 u23 23) u56 56) u87 87) u120 120),Z1076,Z1076⟩,⟨Z1887,Z7419,Z1887,Z1887⟩,(R Z2757 u56 56)⟩,⟨⟨(R u80 Z381 80),Z4940,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1293,(R (R Z5721 u56 56) u120 120),Z1293,Z1293⟩,⟨Z2082,(R (R Z7783 u30 30) u94 94),Z2082,Z2082⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z591 u16 16),(R (R Z5223 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1419,(R (R Z6316 u30 30) u94 94),Z1419,Z1419⟩,(R u107 Z2273 107),Z3324⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z983 u81 81) u87 87),Z5411,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u80 Z1659 80),Z6961,(R u80 Z1659 80),(R u80 Z1659 80)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u14 Z261 14),Z4771,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1108,(R (R Z5564 u23 23) u87 87),Z1108,Z1108⟩,⟨Z1962,(R (R Z7503 u30 30) u94 94),Z1962,Z1962⟩,Z2787⟩,⟨⟨Z455,(R (R Z4967 u23 23) u87 87),Z455,Z455⟩,⟨Z1327,(R (R Z5798 u56 56) u120 120),Z1327,Z1327⟩,Z2178,(R u109 Z3134 109)⟩,⟨⟨(R u109 Z659 109),Z5258,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1442,Z6456,Z1442,Z1442⟩,(R u109 Z2323 109),Z3418⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,⟨Z1001,Z5474,Z1001,Z1001⟩,⟨Z1775,(R (R Z7007 u30 30) u94 94),Z1775,Z1775⟩,(R u113 Z2605 113)⟩,⟨⟨(R Z299 u78 78),(R (R Z4821 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1146 u94 94),Z5596,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1994,(R (R Z7598 u30 30) u94 94),Z1994,Z1994⟩,(R u60 Z2947 60)⟩,⟨⟨Z501,Z5006,Z501,Z501⟩,⟨(R Z1356 u94 94),Z5882,(R Z1356 u94 94),(R Z1356 u94 94)⟩,(R u43 Z2223 43),(R u128 Z3185 128)⟩,⟨⟨Z750,(R (R Z5313 u23 23) u87 87),Z750,Z750⟩,⟨(R Z1489 u30 30),(R (R Z6586 u30 30) u94 94),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2357 109),Z3464⟩⟩,⟨⟨⟨Z179,Z3842,Z179,Z179⟩,⟨Z1027,(R (R Z5516 u23 23) u87 87),Z1027,Z1027⟩,⟨Z1837,Z7236,Z1837,Z1837⟩,(R u49 Z2688 49)⟩,⟨⟨(R Z351 u87 87),(R (R Z4864 u56 56) u120 120),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R Z1252 u87 87) u120 120),(R (R Z5643 u56 56) u120 120),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨Z2047,(R (R Z7658 u30 30) u94 94),Z2047,Z2047⟩,(R Z2993 u124 124)⟩,⟨⟨(R u107 Z545 107),Z5056,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1394,Z6096,Z1394,Z1394⟩,(R u107 Z2240 107),Z3255⟩,⟨⟨(R u80 (R Z824 u78 78) 80),Z5350,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,⟨Z1575,(R (R Z6755 u30 30) u94 94),Z1575,Z1575⟩,(R Z2457 u16 16),Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3547,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,Z5355,Z883,Z883⟩,⟨Z1584,Z6788,Z1584,Z1584⟩,(R u128 (R u80 Z2477 80) 128)⟩,⟨⟨Z184,Z3861,Z184,Z184⟩,⟨Z1037,(R (R Z5522 u23 23) u87 87),Z1037,Z1037⟩,⟨Z1859,(R (R Z7260 u30 30) u94 94),Z1859,Z1859⟩,(R u113 Z2713 113)⟩,⟨⟨Z357,(R (R Z4900 u56 56) u120 120),Z357,Z357⟩,⟨Z1267,Z5661,Z1267,Z1267⟩,⟨Z2053,(R (R Z7701 u30 30) u94 94),Z2053,Z2053⟩,(R Z2998 u124 124)⟩,⟨⟨(R u107 Z556 107),Z5198,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1407,Z6148,Z1407,Z1407⟩,(R u60 (R u43 Z2245 43) 60),(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3591,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z933 u81 81),Z5382,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1619 u87 87),(R (R Z6850 u30 30) u94 94),(R Z1619 u87 87),(R Z1619 u87 87)⟩,Z2522⟩,⟨⟨(R u65 Z226 65),Z3886,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1091 u81 81) u87 87),(R (R Z5545 u23 23) u87 87),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u109 Z1924 109),(R (R Z7435 u30 30) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2770⟩,⟨⟨(R u80 Z390 80),Z4950,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R Z1306 u81 81),Z5741,(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R Z2099 u120 120),(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u80 Z603 80),(R (R Z5230 u23 23) u87 87),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1425,Z6364,Z1425,Z1425⟩,(R u45 Z2309 45),Z3351⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z990,(R (R Z5420 u23 23) u87 87),Z990,Z990⟩,⟨(R u128 (R u80 Z1671 80) 128),(R (R Z6983 u30 30) u94 94),(R u128 (R u80 Z1671 80) 128),(R u128 (R u80 Z1671 80) 128)⟩,(R u113 Z2555 113)⟩,⟨⟨Z270,Z4788,Z270,Z270⟩,⟨Z1125,(R (R (R (R Z5573 u23 23) u56 56) u87 87) u120 120),Z1125,Z1125⟩,⟨Z1976,(R (R Z7535 u30 30) u94 94),Z1976,Z1976⟩,(R (R Z2837 u87 87) u120 120)⟩,⟨⟨(R u14 Z471 14),(R (R Z4977 u23 23) u87 87),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1336,(R (R Z5819 u56 56) u120 120),Z1336,Z1336⟩,Z2199,(R u109 Z3145 109)⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z5273 u56 56) u120 120),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1451,Z6476,Z1451,Z1451⟩,(R u109 Z2328 109),Z3437⟩⟩,⟨⟨⟨Z161,Z3760,Z161,Z161⟩,⟨Z1006,Z5489,Z1006,Z1006⟩,⟨(R Z1781 u97 97),(R (R Z7139 u30 30) u94 94),(R Z1781 u97 97),(R Z1781 u97 97)⟩,Z2626⟩,⟨⟨(R Z323 u23 23),Z4827,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1218,Z5603,Z1218,Z1218⟩,⟨Z2022,(R (R Z7634 u30 30) u94 94),Z2022,Z2022⟩,(R u60 Z2960 60)⟩,⟨⟨(R Z510 u78 78),Z5015,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1365,(R (R Z5996 u30 30) u94 94),Z1365,Z1365⟩,(R u107 Z2228 107),(R Z3209 u94 94)⟩,⟨⟨Z776,(R (R Z5332 u23 23) u87 87),Z776,Z776⟩,⟨Z1507,Z6604,Z1507,Z1507⟩,(R Z2381 u78 78),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3559,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z906 u17 17),Z5361,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R Z1594 u23 23),Z6795,(R Z1594 u23 23),(R Z1594 u23 23)⟩,(R u49 Z2491 49)⟩,⟨⟨Z188,Z3868,Z188,Z188⟩,⟨Z1041,(R (R (R (R Z5528 u23 23) u56 56) u87 87) u120 120),Z1041,Z1041⟩,⟨Z1873,Z7399,Z1873,Z1873⟩,(R u113 Z2720 113)⟩,⟨⟨Z365,(R (R Z4923 u23 23) u87 87),Z365,Z365⟩,⟨(R Z1279 u17 17),(R (R Z5698 u56 56) u120 120),(R Z1279 u17 17),(R Z1279 u17 17)⟩,⟨Z2062,(R (R Z7735 u30 30) u94 94),Z2062,Z2062⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z565,(R (R Z5204 u56 56) u120 120),Z565,Z565⟩,⟨Z1411,(R (R Z6200 u30 30) u94 94),Z1411,Z1411⟩,(R u43 Z2249 43),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3610,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z958 u17 17) u23 23),Z5401,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1625,(R (R Z6892 u30 30) u94 94),Z1625,Z1625⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z233 65),Z4740,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,(R (R Z5550 u23 23) u87 87),Z1096,Z1096⟩,⟨(R Z1939 u97 97),(R (R Z7454 u30 30) u94 94),(R Z1939 u97 97),(R Z1939 u97 97)⟩,Z2780⟩,⟨⟨Z402,Z4954,Z402,Z402⟩,⟨Z1311,(R (R Z5757 u56 56) u120 120),Z1311,Z1311⟩,(R u109 (R u107 Z2129 107) 109),(R u45 Z3111 45)⟩,⟨⟨Z615,Z5238,Z615,Z615⟩,⟨(R u60 Z1429 60),Z6412,(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u109 Z2313 109),Z3359⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3680,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z994,(R (R Z5429 u23 23) u87 87),Z994,Z994⟩,⟨(R Z1755 u33 33),Z6997,(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u49 Z2576 49)⟩,⟨⟨Z286,(R (R Z4809 u56 56) u120 120),Z286,Z286⟩,⟨Z1133,(R (R Z5579 u23 23) u87 87),Z1133,Z1133⟩,⟨Z1986,Z7578,Z1986,Z1986⟩,(R u113 Z2921 113)⟩,⟨⟨(R u14 Z478 14),(R (R Z4987 u56 56) u120 120),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1343,(R (R Z5849 u56 56) u120 120),Z1343,Z1343⟩,Z2204,Z3153⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z5288 u56 56) u120 120),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R Z1463 u124 124),Z6540,(R Z1463 u124 124),(R Z1463 u124 124)⟩,(R u45 (R u14 Z2333 14) 45),Z3454⟩⟩,⟨⟨⟨Z166,Z3773,Z166,Z166⟩,⟨Z1016,(R (R Z5504 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u107 Z1815 107),Z7216,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2670⟩,⟨⟨Z333,Z4837,Z333,Z333⟩,⟨(R (R Z1225 u23 23) u56 56),Z5616,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2034,Z7648,Z2034,Z2034⟩,Z2978⟩,⟨⟨(R u43 Z519 43),(R (R Z5038 u56 56) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1377,Z6036,Z1377,Z1377⟩,(R u107 Z2233 107),(R Z3235 u64 64)⟩,⟨⟨(R u80 Z811 80),(R (R Z5338 u23 23) u87 87),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1514 u94 94),Z6630,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u45 (R u43 Z2394 43) 45),Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3566,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z922,Z5366,Z922,Z922⟩,⟨Z1602,Z6807,Z1602,Z1602⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨⟨Z193,Z3876,Z193,Z193⟩,⟨(R (R Z1065 u17 17) u23 23),(R (R Z5535 u23 23) u87 87),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1884,Z7412,Z1884,Z1884⟩,Z2734⟩,⟨⟨(R Z374 u16 16),(R (R Z4933 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1286,Z5711,Z1286,Z1286⟩,⟨Z2077,Z7754,Z2077,Z2077⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z587 u16 16),Z5214,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1416,Z6304,Z1416,Z1416⟩,(R u107 Z2269 107),Z3321⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z971,Z5406,Z971,Z971⟩,⟨(R (R Z1650 u16 16) u64 64),Z6915,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2531 49)⟩,⟨⟨Z247,Z4750,Z247,Z247⟩,⟨Z1102,(R (R Z5560 u23 23) u87 87),Z1102,Z1102⟩,⟨Z1955,(R (R Z7459 u30 30) u94 94),Z1955,Z1955⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z440 65),(R (R Z4962 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1321,(R (R Z5785 u56 56) u120 120),Z1321,Z1321⟩,Z2175,(R u45 Z3119 45)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5247,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1434,Z6424,Z1434,Z1434⟩,(R u109 Z2320 109),Z3392⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z998,(R (R Z5450 u56 56) u120 120),Z998,Z998⟩,⟨Z1771,(R (R Z7003 u30 30) u94 94),Z1771,Z1771⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z295 u78 78),(R (R Z4817 u23 23) u87 87),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1142 u94 94),(R (R Z5586 u23 23) u87 87),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1991,Z7593,Z1991,Z1991⟩,(R u113 Z2937 113)⟩,⟨⟨Z495,Z4996,Z495,Z495⟩,⟨Z1353,(R (R Z5864 u56 56) u120 120),Z1353,Z1353⟩,(R u43 Z2214 43),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R Z747 u16 16),Z5305,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1477,(R (R Z6576 u30 30) u94 94),Z1477,Z1477⟩,(R u45 (R u14 Z2338 14) 45),Z3460⟩⟩,⟨⟨⟨Z175,Z3817,Z175,Z175⟩,⟨Z1020,(R (R Z5512 u23 23) u87 87),Z1020,Z1020⟩,⟨(R u107 Z1828 107),Z7227,(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨Z348,Z4854,Z348,Z348⟩,⟨Z1244,Z5630,Z1244,Z1244⟩,⟨Z2043,(R (R Z7654 u30 30) u94 94),Z2043,Z2043⟩,Z2990⟩,⟨⟨(R u43 Z530 43),Z5049,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1385,Z6072,Z1385,Z1385⟩,(R u107 Z2237 107),(R u128 Z3242 128)⟩,⟨⟨(R u80 Z821 80),Z5342,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1518,Z6696,Z1518,Z1518⟩,(R u109 (R u107 Z2420 107) 109),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z927,Z5371,Z927,Z927⟩,⟨Z1610,Z6824,Z1610,Z1610⟩,(R u113 Z2511 113)⟩,⟨⟨(R u1 Z207 1),Z3881,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1077,(R (R Z5540 u23 23) u87 87),Z1077,Z1077⟩,⟨Z1888,Z7424,Z1888,Z1888⟩,Z2759⟩,⟨⟨Z382,Z4942,Z382,Z382⟩,⟨Z1299,Z5723,Z1299,Z1299⟩,⟨Z2084,(R (R Z7787 u30 30) u94 94),Z2084,Z2084⟩,(R u60 Z3067 60)⟩,⟨⟨(R u80 Z592 80),(R (R Z5224 u23 23) u87 87),(R u80 Z592 80),(R u80 Z592 80)⟩,⟨(R u60 Z1420 60),Z6320,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u107 Z2275 107),Z3325⟩⟩,⟨⟨⟨Z87,Z3632,Z87,Z87⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5413 u56 56) u120 120),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u128 Z1660 128),(R (R Z6962 u30 30) u94 94),(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2551 113)⟩,⟨⟨(R u14 Z262 14),Z4779,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1111,(R (R Z5565 u23 23) u87 87),Z1111,Z1111⟩,⟨Z1965,Z7507,Z1965,Z1965⟩,Z2827⟩,⟨⟨Z459,(R (R Z4968 u23 23) u87 87),Z459,Z459⟩,⟨(R Z1328 u30 30),(R (R Z5807 u56 56) u120 120),(R Z1328 u30 30),(R Z1328 u30 30)⟩,Z2193,(R u109 Z3137 109)⟩,⟨⟨(R u109 Z660 109),Z5262,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1444,(R (R Z6457 u30 30) u94 94),Z1444,Z1444⟩,(R u109 Z2324 109),Z3432⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨Z1002,Z5476,Z1002,Z1002⟩,⟨Z1777,Z7016,Z1777,Z1777⟩,(R u113 Z2613 113)⟩,⟨⟨Z300,(R (R (R (R Z4822 u23 23) u56 56) u87 87) u120 120),Z300,Z300⟩,⟨(R Z1147 u94 94),Z5597,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1995,(R (R Z7600 u30 30) u94 94),Z1995,Z1995⟩,(R u60 Z2949 60)⟩,⟨⟨Z505,Z5007,Z505,Z505⟩,⟨(R Z1359 u94 94),Z5956,(R Z1359 u94 94),(R Z1359 u94 94)⟩,(R u43 Z2224 43),(R u128 Z3186 128)⟩,⟨⟨(R u80 Z752 80),(R (R Z5327 u23 23) u87 87),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R Z1490 u30 30),(R (R Z6588 u30 30) u94 94),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u109 Z2358 109),Z3465⟩⟩,⟨⟨⟨Z180,Z3854,Z180,Z180⟩,⟨Z1028,(R (R (R (R Z5517 u23 23) u56 56) u87 87) u120 120),Z1028,Z1028⟩,⟨Z1841,(R (R Z7239 u30 30) u94 94),Z1841,Z1841⟩,(R u49 Z2694 49)⟩,⟨⟨(R Z352 u87 87),(R (R Z4879 u56 56) u120 120),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1254,Z5645,Z1254,Z1254⟩,⟨Z2048,Z7673,Z2048,Z2048⟩,(R Z2994 u124 124)⟩,⟨⟨(R u107 Z547 107),(R (R Z5194 u23 23) u87 87),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1395,Z6124,Z1395,Z1395⟩,(R u107 Z2241 107),Z3263⟩,⟨⟨(R u80 (R Z825 u78 78) 80),Z5351,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,⟨Z1576,Z6779,Z1576,Z1576⟩,(R (R Z2458 u16 16) u64 64),Z3524⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24313 ok24313)

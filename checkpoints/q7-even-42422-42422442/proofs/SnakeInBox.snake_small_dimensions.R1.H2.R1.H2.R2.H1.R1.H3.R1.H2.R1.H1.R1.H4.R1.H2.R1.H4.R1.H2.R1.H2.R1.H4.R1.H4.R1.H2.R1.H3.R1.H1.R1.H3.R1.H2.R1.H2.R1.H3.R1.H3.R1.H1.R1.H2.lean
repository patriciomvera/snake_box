import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s40240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 57349) (lf 57349)) (node (lf 88255274378863047984037892) (lf 9371720687753653223440) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12101532530700077023300) (lf 9372081008709192351820) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16443613413) (lf 1098979474081218580) (lf 16443613413) (lf 16443613413))) (node (node (lf 900799099506311300) (lf 3408249) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 927843783054671900) (lf 24741897609229) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 122607895986226) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1957999) (lf 936856485370658884) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 878294296917508126) (lf 13892706439) (lf 13892706439)) (node (lf 12416606375) (lf 9371864810638310735902) (lf 12416606375) (lf 12416606375)) (node (lf 134704470204565) (lf 107761266884616) (lf 134704470204565) (lf 134704470204565)) (node (lf 206716105818216) (lf 12349423658) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 1237127) (lf 1135017065582231587) (lf 1237127) (lf 1237127)) (node (lf 1564859) (lf 9298167914032467279916) (lf 1564859) (lf 1564859)) (node (lf 8389369941) (lf 1044938477039058956) (lf 8389369941) (lf 8389369941)) (node (lf 3178765) (lf 1044942878306795588) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335443) (lf 3457357) (lf 1335443) (lf 1335443)) (node (lf 11342766215) (lf 7822320286348798918672) (lf 11342766215) (lf 11342766215)) (node (lf 8560262142083443769540) (lf 116009215295500) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266164902) (lf 90170691289124) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 130303739076749) (lf 1135017065582231580) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412361) (lf 1827004) (lf 53331750412361) (lf 53331750412361)) (node (lf 17114718443) (lf 846770199440212004) (lf 17114718443) (lf 17114718443))) (node (node (lf 10035389090457605750796) (lf 878307491728326696) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638576115755) (lf 9371720700947792756776) (lf 34638576115755) (lf 34638576115755)) (node (lf 1827033) (lf 7231790286609372577804) (lf 1827033) (lf 1827033)) (node (lf 17114816747) (lf 11945787440) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579283) (lf 1135023662652096547) (lf 10671579283) (lf 10671579283)) (node (lf 106115691389089) (lf 7822338323837052616762) (lf 106115691389089) (lf 106115691389089)) (node (lf 1843423) (lf 10738581518) (lf 1843423) (lf 1843423)) (node (lf 3424537) (lf 129755526299716) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 11074084997) (lf 11074084997)) (node (lf 101716168335525) (lf 774706000279355420) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710733) (lf 116009618112550) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255299691) (lf 882798996190953514) (lf 8255299691) (lf 8255299691))) (node (node (lf 95117487743115) (lf 1135014318145765392) (lf 95117487743115) (lf 95117487743115)) (node (lf 16040386703) (lf 1144052852273938460) (lf 16040386703) (lf 16040386703)) (node (lf 15101206735) (lf 9002677715489687502856) (lf 15101206735) (lf 15101206735)) (node (lf 9224480056519836713138) (lf 1062950678135930916) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155233928) (lf 1135001672419401772) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 7010609527555859234970) (lf 9371954888128416448552) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101272265) (lf 738667307924226060) (lf 15101272265) (lf 15101272265)) (node (lf 139104664395965) (lf 13959299120) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10551960982613777367054) (lf 864770297587531792) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 42336097181701) (lf 8265042170506912530496) (lf 42336097181701) (lf 42336097181701)) (node (lf 843877) (lf 765699907515662356) (lf 843877) (lf 843877)) (lf 3178789))) (node (node (node (lf 13355835527) (lf 3342691) (lf 13355835527) (lf 13355835527)) (node (lf 10994736881380184383522) (lf 954855485616750620) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 130306960662733) (lf 134155385176180) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429720636300764741676) (lf 103366039699506) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 43432789811215) (lf 109964249595932) (lf 43432789811215) (lf 43432789811215)) (node (lf 11215908654132547092496) (lf 7084387480700872769566) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 679955) (lf 90169080578056) (lf 679955) (lf 679955)) (node (lf 134706416615636) (lf 11140464678) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10000416900) (lf 900827140743299136) (lf 10000416900) (lf 10000416900)) (node (lf 35738356244511) (lf 9371810775139363586092) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810587) (lf 93467883945996) (lf 1810587) (lf 1810587)) (node (lf 1148555359906676926) (lf 134152364916786) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 123158188531870) (lf 9297870661063897497616) (lf 123158188531870) (lf 123158188531870)) (node (lf 1630279) (lf 9371954901322555981888) (lf 1630279) (lf 1630279)) (node (lf 1990819) (lf 828755799856988180) (lf 1990819) (lf 1990819)) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3195205) (lf 1106053) (lf 1106053)) (node (lf 774711505958748292) (lf 7822257235954015617040) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 128106595147973) (lf 9298167932724164952142) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1098981673104474132) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812294115631236) (lf 3506553) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 59926672416805) (lf 1144016568389681180) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858300559) (lf 14161510584) (lf 114912858300559) (lf 114912858300559)) (node (lf 1648378493627318350) (lf 1098992669026058320) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 9346855575561) (lf 900827138461597726) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416508055) (lf 9298113863140357341214) (lf 12416508055) (lf 12416508055)) (node (lf 9002984002601856041108) (lf 134149546344456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523849851) (lf 1098981674580869162) (lf 8523849851) (lf 8523849851))) (node (node (lf 153933104447496) (lf 927853686511222860) (lf 153933104447496) (lf 153933104447496)) (node (lf 140200551866527) (lf 7527136375461634375738) (lf 140200551866527) (lf 140200551866527)) (node (lf 8389369885) (lf 104463000387596) (lf 8389369885) (lf 8389369885)) (node (lf 3326221) (lf 1062963873886077008) (lf 3326221) (lf 3326221)))) (node (node (node (lf 872488965) (lf 3440975) (lf 872488965) (lf 872488965)) (node (lf 15503515783) (lf 8265060158517142978576) (lf 15503515783) (lf 15503515783)) (node (lf 8560262142083443769480) (lf 116011094343692) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7047258153) (lf 1044925284241702948) (lf 7047258153) (lf 7047258153))) (node (node (lf 42333143932939) (lf 3539327) (lf 42333143932939) (lf 42333143932939)) (node (lf 1062944631225090188) (lf 1008918473160097820) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388905489) (lf 5239505895649074839560) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040927441) (lf 101166076002340) (lf 16040927441) (lf 16040927441))) (node (node (lf 88520417992845) (lf 1144021519011135528) (lf 88520417992845) (lf 88520417992845)) (node (lf 105016045559963) (lf 7379562412976084877352) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728711) (lf 81373255860236) (lf 1728711) (lf 1728711)) (node (lf 9372081034555501134010) (lf 129754720993328) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 12550627467) (lf 1144030866671910996) (lf 12550627467) (lf 12550627467)) (node (lf 869299194305118368) (lf 7822347331036307374138) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1843297) (lf 103363622862862) (lf 1843297) (lf 1843297)) (node (lf 3375389) (lf 134156257230956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3440987) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160359) (lf 918821190502694940) (lf 128105521160359) (lf 128105521160359)) (node (lf 59928551661581) (lf 122607493185586) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1098971778305130538) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787525) (lf 89620801110044) (lf 112709673787525) (lf 112709673787525)) (node (lf 130853293572238) (lf 8264898036627138740254) (lf 130853293572238) (lf 130853293572238)) (node (lf 14027432137) (lf 87970057420808) (lf 14027432137) (lf 14027432137)) (node (lf 8389566579) (lf 1044938478649671716) (lf 8389566579) (lf 8389566579))) (node (node (lf 10403094675) (lf 864793387533336634) (lf 10403094675) (lf 10403094675)) (node (lf 9224218816401005428890) (lf 7527109346167288709164) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 761931) (lf 7674584201973245181964) (lf 761931) (lf 761931)) (node (lf 1139548161054572732) (lf 16375513136) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 105014166282383) (lf 954842291477118992) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747322053) (lf 7822338327135587500096) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 103364831641620) (lf 1892581) (lf 1892581)) (lf 3326245))) (node (node (node (lf 4899020805) (lf 3309929) (lf 4899020805) (lf 4899020805)) (node (lf 12550774955) (lf 837764092583575580) (lf 12550774955) (lf 12550774955)) (node (lf 121509793800333) (lf 116011094540324) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906726061) (lf 114361558630480) (lf 15906726061) (lf 15906726061))) (node (node (lf 87420906365067) (lf 116553869975580) (lf 87420906365067) (lf 87420906365067)) (node (lf 16308986035) (lf 9297996769550045495326) (lf 16308986035) (lf 16308986035)) (node (lf 1728659) (lf 846770197561163784) (lf 1728659) (lf 1728659)) (node (lf 1040503) (lf 12617826342) (lf 1040503) (lf 1040503))) (node (node (lf 116558232961156) (lf 1008911876090232867) (lf 116558232961156) (lf 116558232961156)) (node (lf 1432179870104240158) (lf 9298059827641410191404) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 2056403) (lf 936825693676109836) (lf 2056403) (lf 2056403)) (node (lf 3187075) (lf 1062953978012991550) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 7527028265980833103888) (lf 303139) (lf 303139)) (node (lf 13490512007) (lf 9371873840927309676616) (lf 13490512007) (lf 13490512007)) (node (lf 7047258181) (lf 93468420816916) (lf 7047258181) (lf 7047258181)) (lf 3309875)))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 7379562399781945344016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035269) (lf 9371954912317672259668) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047274535) (lf 9002893894868871446548) (lf 7047274535) (lf 7047274535))) (node (node (lf 2885804043) (lf 3375485) (lf 2885804043) (lf 2885804043)) (node (lf 103915460059301) (lf 954868679756480540) (lf 103915460059301) (lf 103915460059301)) (node (lf 8191291231262545068174) (lf 1827000) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040943823) (lf 1099009161700474990) (lf 16040943823) (lf 16040943823))) (node (node (lf 44531361898505) (lf 1008893184392323102) (lf 44531361898505) (lf 44531361898505)) (node (lf 1107989974287270054) (lf 9372080983420424912926) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 679959) (lf 7674485122781442850828) (lf 679959) (lf 679959)) (node (lf 8523833451) (lf 107763548586026) (lf 8523833451) (lf 8523833451))) (node (node (lf 2080612379) (lf 1144026463994478627) (lf 2080612379) (lf 2080612379)) (node (lf 17114325151) (lf 9298023806540972556346) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 114358605185036) (lf 14832804045) (lf 14832804045)) (node (lf 3326223) (lf 15570796648) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3293521) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 9371873810140984098832) (lf 57727112241189) (lf 57727112241189)) (node (lf 5302214667) (lf 14161117196) (lf 5302214667) (lf 5302214667)) (node (lf 15638257833) (lf 11007164452) (lf 15638257833) (lf 15638257833))) (node (node (lf 42334217707533) (lf 107212047613968) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819194023) (lf 1008919572671741980) (lf 12819194023) (lf 12819194023)) (node (lf 12396644407632368042000) (lf 7674476113383164837896) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 130857723298000) (lf 1098968476816900132) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 114909770817679) (lf 878307491996762156) (lf 114909770817679) (lf 114909770817679)) (node (lf 138001394393267) (lf 8265006128515753967656) (lf 138001394393267) (lf 138001394393267)) (node (lf 2023647) (lf 801728703997820940) (lf 2023647) (lf 2023647)) (node (lf 1711436586065756252) (lf 114361826410544) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279072873654468628) (lf 1135030264486920288) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1597507) (lf 9298113878533520130106) (lf 1597507) (lf 1597507)) (node (lf 193520556818512) (lf 1098979473678565390) (lf 193520556818512) (lf 193520556818512)) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3440993) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 128104447385737) (lf 1134993975837704220) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939109294114897932) (lf 14966816928) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943787) (lf 12617777200) (lf 16040943787) (lf 16040943787))) (node (node (lf 918813498284261508) (lf 94568939094044) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055115281) (lf 7084324430306089467934) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027432081) (lf 936836692550746120) (lf 14027432081) (lf 14027432081)) (node (lf 958549) (lf 104464611000356) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 927848738104918074) (lf 1220629) (lf 1220629)) (node (lf 139100906021037) (lf 9297996777246626889772) (lf 139100906021037) (lf 139100906021037)) (node (lf 1007691) (lf 90169349013516) (lf 1007691) (lf 1007691)) (node (lf 2089087) (lf 12349489202) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843072142) (lf 6198817656675055681552) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 7822347334334842257472) (lf 117111478853765) (lf 117111478853765)) (node (lf 1876131) (lf 10738630676) (lf 1876131) (lf 1876131)) (lf 3309863))) (node (node (node (lf 4899282953) (lf 3244397) (lf 4899282953) (lf 4899282953)) (node (lf 129205167038635) (lf 927836086473162780) (lf 129205167038635) (lf 129205167038635)) (node (lf 8117504253868195217548) (lf 122608164356138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906676941) (lf 107764757299268) (lf 15906676941) (lf 15906676941))) (node (node (lf 9731956871) (lf 123156241842204) (lf 9731956871) (lf 9731956871)) (node (lf 3422855189) (lf 8265006123018195828766) (lf 3422855189) (lf 3422855189)) (node (lf 12544200348022960848916) (lf 97865662087176) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 17114783987) (lf 882798990016774186) (lf 17114783987) (lf 17114783987))) (node (node (lf 253975) (lf 1135012670153392192) (lf 253975) (lf 253975)) (node (lf 106115691405471) (lf 9298077842039919706156) (lf 106115691405471) (lf 106115691405471)) (node (lf 2056347) (lf 8707664920497642422284) (lf 2056347) (lf 2056347)) (node (lf 3326211) (lf 1098992670636671056) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 9371702673355143708688) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 9371954905720602493000) (lf 1646665) (lf 1646665)) (node (lf 7315693605) (lf 1062930883168043028) (lf 7315693605) (lf 7315693605)) (lf 3522869)))) (node (node (node (node (lf 1597575) (lf 3539273) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 8265006115321614434320) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128107668971721) (lf 116009215262728) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 127553281785876) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624254603) (lf 3506557) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884139) (lf 918844280247222300) (lf 130304812884139) (lf 130304812884139)) (node (lf 1712209) (lf 134154580099188) (lf 1712209) (lf 1712209)) (node (lf 1958119) (lf 8560036937906308562980) (lf 1958119) (lf 1958119))) (node (node (lf 44533509398541) (lf 1134993975838007326) (lf 44533509398541) (lf 44533509398541)) (node (lf 1107989973884518550) (lf 7600833269868454576168) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 581655) (lf 6272559594774731063308) (lf 581655) (lf 581655)) (node (lf 16980599027) (lf 101167015542832) (lf 16980599027) (lf 16980599027))) (node (node (lf 2080595987) (lf 1008919579315667022) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028272) (lf 7822320309438543102010) (lf 175926223028272) (lf 175926223028272)) (node (lf 794719) (lf 134149814779916) (lf 794719) (lf 794719)) (node (lf 3457297) (lf 16376103028) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3424597) (lf 4630683653) (lf 4630683653)) (node (lf 26940786647049) (lf 9298167898639304491024) (lf 26940786647049) (lf 26940786647049)) (node (lf 15772278987) (lf 116011094409236) (lf 15772278987) (lf 15772278987)) (node (lf 1049465172316979368) (lf 93469226172458) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 81000834017446539126980612) (lf 878307490117713936) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040583339) (lf 1135023662652096540) (lf 16040583339) (lf 16040583339)) (node (lf 114912858316945) (lf 846754804398145544) (lf 114912858316945) (lf 114912858316945)) (node (lf 16577896691) (lf 97867541135396) (lf 16577896691) (lf 16577896691))) (node (node (lf 114909770817673) (lf 1008900885470511148) (lf 114909770817673) (lf 114909770817673)) (node (lf 105015911211163) (lf 7822338313941447966760) (lf 105015911211163) (lf 105015911211163)) (node (lf 2023575) (lf 1062937482385784844) (lf 2023575) (lf 2023575)) (node (lf 139105067245757) (lf 1540144) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1302559) (lf 711647907975233552) (lf 1302559) (lf 1302559)) (node (lf 1663171) (lf 9372080998813587701818) (lf 1663171) (lf 1663171)) (node (lf 8302034753247350751392) (lf 1098981672701820942) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3440927))) (node (node (node (lf 9597689991) (lf 3539297) (lf 9597689991) (lf 9597689991)) (node (lf 1044928033423917192) (lf 864783491727163420) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 112713566560397) (lf 127557510103144) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 129753110380592) (lf 1941613) (lf 1941613))) (node (node (lf 918828891648401540) (lf 102259078152220) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474381414440) (lf 7822194193255813709854) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 15101206673) (lf 10738532360) (lf 15101206673) (lf 15101206673)) (node (lf 139104664461525) (lf 9003074047650059616292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5704425477) (lf 1008913531397734458) (lf 5704425477) (lf 5704425477)) (node (lf 1135012671898730668) (lf 7600923344060025405484) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1827037) (lf 846770197829599244) (lf 1827037) (lf 1827037)) (node (lf 14093884494345342271550) (lf 114361155321906) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123708011454623) (lf 7379409277394614468624) (lf 123708011454623) (lf 123708011454623)) (node (lf 7822338331541218279556) (lf 8265096213702441074752) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990891) (lf 7674584206371291693076) (lf 1990891) (lf 1990891)) (lf 3244331))) (node (node (node (lf 92918464454789) (lf 3342703) (lf 92918464454789) (lf 92918464454789)) (node (lf 1417261) (lf 1144008871808172060) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 14161510448) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906480301) (lf 134153036365940) (lf 15906480301) (lf 15906480301))) (node (node (lf 13892722831) (lf 139648916504604) (lf 13892722831) (lf 13892722831)) (node (lf 169328146415636) (lf 7822320294045380313118) (lf 169328146415636) (lf 169328146415636)) (node (lf 119311307415701) (lf 882808890184990728) (lf 119311307415701) (lf 119311307415701)) (node (lf 2023655) (lf 8707664936990316838954) (lf 2023655) (lf 2023655))) (node (node (lf 10671546515) (lf 918844288233209928) (lf 10671546515) (lf 10671546515)) (node (lf 17114341567) (lf 9371873825534146887724) (lf 17114341567) (lf 17114341567)) (node (lf 6510321741) (lf 1098979473544347660) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 15839199340) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 7600833256674315042832) (lf 1351717) (lf 1351717)) (node (lf 57729796874309) (lf 9298113888429124780108) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906709733) (lf 97866467393556) (lf 15906709733) (lf 15906709733)) (lf 3375425))))) (node (node (node (node (node (lf 90117) (lf 3522881) (lf 90117) (lf 90117)) (node (lf 95119098552453) (lf 7084387473004291375120) (lf 95119098552453) (lf 95119098552453)) (node (lf 12101424440460528091144) (lf 8265096221399022469198) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15906676933) (lf 12349243412) (lf 15906676933) (lf 15906676933))) (node (node (lf 7379454313395251101828) (lf 3424633) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 954865381221548060) (lf 59926403964965) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 116011094655026) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826438324303) (lf 1098986071956291652) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13892837519) (lf 878304192522305566) (lf 13892837519) (lf 13892837519)) (node (lf 12416606359) (lf 7822347315643144585246) (lf 12416606359) (lf 12416606359)) (node (lf 9003002018649834406084) (lf 114358336749576) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 25233899624) (lf 882808892466692138) (lf 25233899624) (lf 25233899624))) (node (node (lf 1543675913) (lf 1135017065582231619) (lf 1543675913) (lf 1543675913)) (node (lf 12819325087) (lf 9371954890327439704108) (lf 12819325087) (lf 12819325087)) (node (lf 6241820701) (lf 1062952875548573708) (lf 6241820701) (lf 6241820701)) (node (lf 3195149) (lf 1062957276816310340) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597587) (lf 3539277) (lf 1597587) (lf 1597587)) (node (lf 15503532199) (lf 9298059812248247402512) (lf 15503532199) (lf 15503532199)) (node (lf 7969930299079227113608) (lf 122606285062156) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1908841) (lf 801730904363253796) (lf 1908841) (lf 1908841))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 1144024264971190300) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535523123217) (lf 15839518828) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718415) (lf 7674611236765148987428) (lf 17114718415) (lf 17114718415))) (node (node (lf 10035389090457605750792) (lf 918841537642201128) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11585104751532957843482) (lf 7822257249148155150376) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1777863) (lf 7674512144379207122956) (lf 1777863) (lf 1777863)) (node (lf 17114816699) (lf 12617973808) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671579275) (lf 1135023662652096579) (lf 10671579275) (lf 10671579275)) (node (lf 106115557171361) (lf 8265060181606887161914) (lf 106115557171361) (lf 106115557171361)) (node (lf 1827023) (lf 846766899428884494) (lf 1827023) (lf 1827023)) (node (lf 3473689) (lf 134153572876356) (lf 3473689) (lf 3473689)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 13221568645) (lf 13221568645)) (node (lf 92919941079177) (lf 837756396002066460) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928820162629) (lf 122606956314666) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449960491) (lf 936842191719497770) (lf 7449960491) (lf 7449960491))) (node (node (lf 112709673787531) (lf 1143993478645309456) (lf 112709673787531) (lf 112709673787531)) (node (lf 16040583311) (lf 6346436652957855711262) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573265) (lf 81372987424776) (lf 123709085573265) (lf 123709085573265)) (node (lf 2007157) (lf 1098979475154960420) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155217544) (lf 1135014320024813612) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 9224227824150620029098) (lf 9372080988917983051816) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123159866671304) (lf 828752500785184780) (lf 123159866671304) (lf 123159866671304)) (node (lf 139104127525053) (lf 15570108464) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 88521357615255) (lf 900799095143366672) (lf 88521357615255) (lf 88521357615255)) (node (lf 97926681079912863791333380) (lf 9298059838636526469184) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 87970862727188) (lf 876645) (lf 876645)) (lf 3195173))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736873683535806474) (lf 1008898681950502940) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510062301325) (lf 1826976) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429788191944442740780) (lf 1098976176351641650) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 9961376916589078724614) (lf 112161125400604) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 7600896314765679738910) (lf 1466419) (lf 1466419)) (node (lf 1745107) (lf 747672308155727880) (lf 1745107) (lf 1745107)) (node (lf 1135041812513980628) (lf 882806693175001126) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558232961156) (lf 918841539252813888) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956091) (lf 7527172396562072010796) (lf 69823350956091) (lf 69823350956091)) (node (lf 1827019) (lf 101164465389580) (lf 1827019) (lf 1827019)) (node (lf 1148553160883421374) (lf 107764757495876) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1008911880453079184) (lf 9371657637358869921808) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302198343) (lf 9372081002112122585152) (lf 5302198343) (lf 5302198343)) (node (lf 1597603) (lf 846770198366470164) (lf 1597603) (lf 1597603)) (lf 3211569)))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 1138821) (lf 1138821)) (node (lf 1026915284316102818) (lf 8264979093723850162192) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 128107132035271) (lf 9371954909019137376334) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 12617678868) (lf 15369543845) (lf 15369543845))) (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (node (lf 59926672416781) (lf 900825483422728220) (lf 59926672416781) (lf 59926672416781)) (node (lf 131405666967695) (lf 129756533555308) (lf 131405666967695) (lf 131405666967695)) (node (lf 1648386740300103758) (lf 13959954512) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 26939175854093) (lf 918841536971112478) (lf 26939175854093) (lf 26939175854093)) (node (lf 16577405095) (lf 9371900839435329765406) (lf 16577405095) (lf 16577405095)) (node (lf 9003002017000365523092) (lf 720654015100207116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615731) (lf 12617859114) (lf 8389615731) (lf 8389615731))) (node (node (lf 18790662152) (lf 954875284275494988) (lf 18790662152) (lf 18790662152)) (node (lf 1564831) (lf 7600923351756606799930) (lf 1564831) (lf 1564831)) (node (lf 15101305045) (lf 7674728317161321299980) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 1098992670905106512) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1409359877) (lf 3457359) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 9298077826646756917264) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443753096) (lf 122608164110348) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7047028777) (lf 1062939682751217700) (lf 7047028777) (lf 7047028777))) (node (node (lf 15944059559941) (lf 107215269134371) (lf 15944059559941) (lf 15944059559941)) (node (lf 1062952877763674252) (lf 1135019264605519900) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750395921) (lf 720652915320127496) (lf 53331750395921) (lf 53331750395921)) (node (lf 15906709713) (lf 103365099257892) (lf 15906709713) (lf 15906709713))) (node (node (lf 114908697059469) (lf 864785690750451747) (lf 114908697059469) (lf 114908697059469)) (node (lf 138001528627387) (lf 7527136365566029725736) (lf 138001528627387) (lf 138001528627387)) (node (lf 2023635) (lf 738678309214519308) (lf 2023635) (lf 2023635)) (node (lf 2072701) (lf 134152767569968) (lf 2072701) (lf 2072701))) (node (node (lf 837756402512576650) (lf 1135030259721961507) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 106115624304800) (lf 8265069188806141919290) (lf 106115624304800) (lf 106115624304800)) (node (lf 1585320401457348688) (lf 936826793187737614) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 128104447402121) (lf 927828389891653660) (lf 128104447402121) (lf 128104447402121)) (node (lf 100344827939109294114947140) (lf 14161477792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726059) (lf 11409817642) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552868493) (lf 107212987154460) (lf 112711552868493) (lf 112711552868493)) (node (lf 130854635782286) (lf 9297915704756752678942) (lf 130854635782286) (lf 130854635782286)) (node (lf 114912724066449) (lf 101165808287752) (lf 114912724066449) (lf 114912724066449)) (node (lf 8389566549) (lf 1062952877159186468) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013707411) (lf 878307492936286266) (lf 12013707411) (lf 12013707411)) (node (lf 9224227823600260169882) (lf 7600896322462261133356) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1007709) (lf 8707601870102859120652) (lf 1007709) (lf 1007709)) (node (lf 1139548160517701820) (lf 103366442500146) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 8191075032088930599054) (lf 1008885487810871312) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 8265060184905422045248) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 882793497827508244) (lf 1925349) (lf 1925349)) (lf 3162407))) (node (node (node (lf 2751602697) (lf 3342697) (lf 2751602697) (lf 2751602697)) (node (lf 11611234443) (lf 864785690750451740) (lf 11611234443) (lf 11611234443)) (node (lf 130305886822541) (lf 122608164306980) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639725) (lf 134152767930484) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9731956875) (lf 116559171977244) (lf 9731956875) (lf 9731956875)) (node (lf 16308920467) (lf 7379562407478526738462) (lf 16308920467) (lf 16308920467)) (node (lf 1744981) (lf 103363220209672) (lf 1744981) (lf 1744981)) (node (lf 974951) (lf 129753513033766) (lf 974951) (lf 974951))) (node (node (lf 14228299908) (lf 1008911880586788928) (lf 14228299908) (lf 14228299908)) (node (lf 1432213954964701214) (lf 9371846803936382615596) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1728667) (lf 1098955282677366796) (lf 1728667) (lf 1728667)) (node (lf 3195139) (lf 12752191550) (lf 3195139) (lf 3195139))) (node (node (lf 319523) (lf 7822176171160722800656) (lf 319523) (lf 319523)) (node (lf 15503843527) (lf 9298113886230101524552) (lf 15503843527) (lf 15503843527)) (node (lf 7047258149) (lf 101165002260500) (lf 7047258149) (lf 7047258149)) (lf 3391797)))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 1138823) (lf 1138823)) (node (lf 1324080283297005574) (lf 7527136352371890192400) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 114912455598217) (lf 9372081013107238862932) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449927719) (lf 107762072190996) (lf 7449927719) (lf 7449927719))) (node (node (lf 9597722763) (lf 3391869) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 1008911876090232860) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092566125297806) (lf 104466221785150) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958123) (lf 15973220462) (lf 1958123) (lf 1958123))) (node (node (lf 44533509398543) (lf 1008895937332641822) (lf 44533509398543) (lf 44533509398543)) (node (lf 1107989974287270038) (lf 6862963506918730334248) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 778311) (lf 78074720927756) (lf 778311) (lf 778311)) (node (lf 8523833403) (lf 9003074050948594499626) (lf 8523833403) (lf 8523833403))) (node (node (lf 1946378259) (lf 1144026463994478659) (lf 1946378259) (lf 1946378259)) (node (lf 1581121) (lf 9371810782835944980538) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 127552744914956) (lf 16980353237) (lf 16980353237)) (node (lf 3375377) (lf 1099008064067895404) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2483134469) (lf 3342673) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 8265096187314162008080) (lf 26940786663433) (lf 26940786663433)) (node (lf 13893214411) (lf 14966423564) (lf 13893214411) (lf 13893214411)) (node (lf 15638241481) (lf 765703206855852070) (lf 15638241481) (lf 15638241481))) (node (node (lf 42334217805837) (lf 878288798419763216) (lf 42334217805837) (lf 42334217805837)) (node (lf 11476983951) (lf 1135020364117164060) (lf 11476983951) (lf 11476983951)) (node (lf 114912858317001) (lf 76974940848136) (lf 114912858317001) (lf 114912858317001)) (node (lf 15973843152) (lf 11006246948) (lf 15973843152) (lf 15973843152))) (node (node (lf 88520417976457) (lf 900827139401121836) (lf 88520417976457) (lf 88520417976457)) (node (lf 103916399583387) (lf 7822320299542938452008) (lf 103916399583387) (lf 103916399583387)) (node (lf 1826967) (lf 103364831576076) (lf 1826967) (lf 1826967)) (node (lf 1711436586065690716) (lf 127555966140464) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1279072873654468620) (lf 1144037461594194016) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 565315) (lf 9371900854828492554298) (lf 565315) (lf 565315)) (node (lf 123709890896033) (lf 12349194254) (lf 123709890896033) (lf 123709890896033)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3473761) (lf 1006706695) (lf 1006706695)) (node (lf 128105521160329) (lf 1144001175226662940) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323595) (lf 116011631378500) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 107762877497392) (lf 16846250155) (lf 16846250155))) (node (node (lf 7527046280383705464964) (lf 107213926793244) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605713) (lf 7379472335485979164702) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206729) (lf 1044923083607834632) (lf 15101206729) (lf 15101206729)) (node (lf 8389566565) (lf 107763145932836) (lf 8389566565) (lf 8389566565))) (node (node (lf 1946329107) (lf 954865386523361338) (lf 1946329107) (lf 1946329107)) (node (lf 139101174472877) (lf 9371783753541599313964) (lf 139101174472877) (lf 139101174472877)) (node (lf 614427) (lf 91268860657676) (lf 614427) (lf 614427)) (node (lf 14093884496544902529118) (lf 936852088532107314) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140077751713934) (lf 6346391609265000529936) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125908377247941) (lf 8265069192104676802624) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 828752501322055700) (lf 1925351) (lf 1925351)) (lf 3326247))) (node (node (node (lf 79791760605864921497911300) (lf 3309933) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550758539) (lf 954857684640038940) (lf 12550758539) (lf 12550758539)) (node (lf 8707800064226900869260) (lf 14161362986) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676909) (lf 114361827065936) (lf 15906676909) (lf 15906676909))) (node (node (lf 113809185431687) (lf 123158389325852) (lf 113809185431687) (lf 113809185431687)) (node (lf 7852154917) (lf 9298023791147809767454) (lf 7852154917) (lf 7852154917)) (node (lf 12544308438262509879316) (lf 103366442156040) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2023667) (lf 1098971775351783466) (lf 2023667) (lf 2023667))) (node (node (lf 188423) (lf 1135014321366990912) (lf 188423) (lf 188423)) (node (lf 140200686117051) (lf 9371864818334892130348) (lf 140200686117051) (lf 140200686117051)) (node (lf 9224371956932425629850) (lf 97865930522636) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3350935) (lf 13960151120) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 6862963493724590800912) (lf 1368227) (lf 1368227)) (node (lf 57729259987013) (lf 9372081006510169096264) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852564549) (lf 9932505108) (lf 7852564549) (lf 7852564549)) (lf 3391803)))) (node (node (node (node (lf 1204363) (lf 3375437) (lf 1204363) (lf 1204363)) (node (lf 1384615) (lf 9298023783451228373008) (lf 1384615) (lf 1384615)) (node (lf 119311039013001) (lf 1004392885984198664) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 129752305074196) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476787339) (lf 3539325) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 927851479636181020) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535523156041) (lf 1540179) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 91270471270436) (lf 17114718415) (lf 17114718415))) (node (node (lf 44533509398537) (lf 1135014319085289502) (lf 44533509398537) (lf 44533509398537)) (node (lf 12953526441) (lf 7822194198753371848744) (lf 12953526441) (lf 12953526441)) (node (lf 974871) (lf 666609713886167052) (lf 974871) (lf 974871)) (node (lf 16980599019) (lf 103366038798384) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080595979) (lf 1135020368882270286) (lf 2080595979) (lf 2080595979)) (node (lf 21475369008) (lf 8265042167208377647162) (lf 21475369008) (lf 21475369008)) (node (lf 778319) (lf 846758103335731214) (lf 778319) (lf 778319)) (node (lf 3522833) (lf 129755123646526) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630814725) (lf 3473749) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128485) (lf 9371954874934276915216) (lf 57727649128485) (lf 57727649128485)) (node (lf 13893197963) (lf 14161182740) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 801734202898137130) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136398098442) (lf 900827137522073616) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040419471) (lf 1144030862041055260) (lf 16040419471) (lf 16040419471)) (node (lf 123709085573321) (lf 78074452492296) (lf 123709085573321) (lf 123709085573321)) (node (lf 16846332147) (lf 103366442385444) (lf 16846332147) (lf 16846332147))) (node (node (lf 720655664502898824) (lf 1008913530458210348) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 138001528610987) (lf 8265096200508301541416) (lf 138001528610987) (lf 138001528610987)) (node (lf 9076798002143725928598) (lf 1098966279404814348) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139105067180221) (lf 12751192112) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10551960965571011592206) (lf 756683904920027152) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1613893) (lf 7527172407557188288576) (lf 1613893) (lf 1613893)) (node (lf 1013431976714764448) (lf 12617629710) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3473695))) (node (node (node (lf 10134560903) (lf 3162467) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468488) (lf 900812289282998300) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130305886871693) (lf 129756533358700) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792429645) (lf 130852622024752) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1171471) (lf 107214866432028) (lf 1171471) (lf 1171471)) (node (lf 1369121227708629008) (lf 8264916051025648255006) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 8265082710607389065360) (lf 6125057697579801018376) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1135041812513980628) (lf 129753378816036) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 696341) (lf 1135014320964337722) (lf 696341) (lf 696341)) (node (lf 138551150198956) (lf 7822284272944942678060) (lf 138551150198956) (lf 138551150198956)) (node (lf 1810643) (lf 7231889365801174908940) (lf 1810643) (lf 1810643)) (node (lf 115457101795695841518534718) (lf 127555295051826) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123708011454609) (lf 7526983229984559317008) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 9298113881832055013440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925315) (lf 9002749779680795328532) (lf 1925315) (lf 1925315)) (lf 3309867))) (node (node (node (lf 110510650499205) (lf 3482023) (lf 110510650499205) (lf 110510650499205)) (node (lf 26941055131685) (lf 864793387331960860) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 14966816816) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 1540256) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671480971) (lf 139646432993308) (lf 10671480971) (lf 10671480971)) (node (lf 169332575715348) (lf 9298059819944828796958) (lf 169332575715348) (lf 169332575715348)) (node (lf 134704738771093) (lf 936852085713534984) (lf 134704738771093) (lf 134704738771093)) (node (lf 7986913385) (lf 97867943788586) (lf 7986913385) (lf 7986913385))) (node (node (lf 1237139) (lf 927851487487967304) (lf 1237139) (lf 1237139)) (node (lf 12953575583) (lf 8265096202707324796972) (lf 12953575583) (lf 12953575583)) (node (lf 8389402717) (lf 12349177868) (lf 8389402717) (lf 8389402717)) (node (lf 3227913) (lf 16376070260) (lf 3227913) (lf 3227913))) (node (node (lf 3020234789) (lf 7822194185559232315408) (lf 3020234789) (lf 3020234789)) (node (lf 44535120437257) (lf 9371900864724097204300) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443580645) (lf 103366442254356) (lf 16443580645) (lf 16443580645)) (lf 3408193))))) (node (node (node (node (node (lf 90119) (lf 3547567) (lf 90119) (lf 90119)) (node (lf 125905692598437) (lf 7379535378184181071888) (lf 125905692598437) (lf 125905692598437)) (node (lf 12101532526851584983048) (lf 9298113889528636407886) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 15906676901) (lf 936852086518841364) (lf 15906676901) (lf 15906676901))) (node (node (lf 900812293645844612) (lf 3449251) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 59926403964941) (lf 1008908577555300380) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465358) (lf 14161428530) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 69826438291535) (lf 13154648132) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7600770206283894702214) (lf 864780749256523806) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16577405107) (lf 8265069173412979130398) (lf 16577405107) (lf 16577405107)) (node (lf 8117540287063797563540) (lf 127552476479496) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 25233883240) (lf 936852087995236394) (lf 25233883240) (lf 25233883240))) (node (node (lf 153933104447496) (lf 1135017070347386952) (lf 153933104447496) (lf 153933104447496)) (node (lf 17114325179) (lf 9372080991117006307372) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 1098981672567603212) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 13154877508) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1368199) (lf 9371846788543219826704) (lf 1368199) (lf 1368199)) (node (lf 8560226109437932765320) (lf 116010825908236) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7047274569) (lf 103365100175396) (lf 7047274569) (lf 7047274569))) (node (node (lf 1155085) (lf 3473791) (lf 1155085) (lf 1155085)) (node (lf 846771849111306380) (lf 927853678659469340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412305) (lf 16376291444) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040960233) (lf 8707628904894762926116) (lf 16040960233) (lf 16040960233))) (node (node (lf 10035389090457605734408) (lf 927848736896958504) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105016045559987) (lf 8264979106917989695528) (lf 105016045559987) (lf 105016045559987)) (node (lf 2023641) (lf 8707529812508821061644) (lf 2023641) (lf 2023641)) (node (lf 16846315707) (lf 104465953177648) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550660251) (lf 1135023667417153620) (lf 12550660251) (lf 12550660251)) (node (lf 869299194305118368) (lf 9298077849736501100602) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 2089183) (lf 90169483231246) (lf 2089183) (lf 2089183)) (node (lf 3490073) (lf 134154378182736) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10000375941) (lf 3359067) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402149) (lf 864777994168942620) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535388872717) (lf 14161281072) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 1044928582776586282) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 1143993478645571600) (lf 112711552835723) (lf 112711552835723)) (node (lf 104465014505614) (lf 6862945487022662680606) (lf 104465014505614) (lf 104465014505614)) (node (lf 14027448465) (lf 738678308946083848) (lf 14027448465) (lf 14027448465)) (node (lf 7852679253) (lf 12349374500) (lf 7852679253) (lf 7852679253))) (node (node (lf 1204243) (lf 864793387331960867) (lf 1204243) (lf 1204243)) (node (lf 9224227824150620029082) (lf 7084387488397454164012) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778333) (lf 846766899294666764) (lf 778333) (lf 778333)) (node (lf 1139548161054703836) (lf 1099008059235991600) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357615247) (lf 918813493921284112) (lf 88521357615247) (lf 88521357615247)) (node (lf 97926681115941660810297348) (lf 9371846814931498893376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876647) (lf 801728704534691860) (lf 876647) (lf 876647)) (lf 3227941))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 1134999473395925020) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 130306155323533) (lf 1004393987374891044) (lf 130306155323533) (lf 130306155323533)) (node (lf 16980484331) (lf 11946688562) (lf 16980484331) (lf 16980484331))) (node (node (lf 9961593089371192508422) (lf 112163272884252) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11289920815357025861650) (lf 7822257243650597011486) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1728707) (lf 8560036922513145774088) (lf 1728707) (lf 1728707)) (node (lf 138554908639444) (lf 12349390886) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 14228299922) (lf 927848738507571264) (lf 14228299922) (lf 14228299922)) (node (lf 69823350956063) (lf 7822320301741961707564) (lf 69823350956063) (lf 69823350956063)) (node (lf 1826971) (lf 103363488645132) (lf 1826971) (lf 1826971)) (node (lf 9408965512754617893054) (lf 134153036562548) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1008911880453079184) (lf 6346436645261274316816) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893181639) (lf 7822338331533634011208) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 7674611227969055965204) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244337)))) (node (node (node (node (lf 1204357) (lf 3293509) (lf 1204357) (lf 1204357)) (node (lf 8412490009117514285188) (lf 9297996761853464100880) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 114912455614601) (lf 9372081009808703979598) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 104463537258516) (lf 1892455) (lf 1892455))) (node (node (lf 1006739467) (lf 3187075) (lf 1006739467) (lf 1006739467)) (node (lf 59926403915789) (lf 918839882200645660) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532717199) (lf 134155385372788) (lf 131405532717199) (lf 131405532717199)) (node (lf 1648386740300070990) (lf 15570567272) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 44531361898509) (lf 927848736225869854) (lf 44531361898509) (lf 44531361898509)) (node (lf 12819259559) (lf 9298167906335885885470) (lf 12819259559) (lf 12819259559)) (node (lf 680007) (lf 639588116121894924) (lf 680007) (lf 680007)) (node (lf 8389615723) (lf 104465013653546) (lf 8389615723) (lf 8389615723))) (node (node (lf 18790645768) (lf 1008918479804039244) (lf 18790645768) (lf 18790645768)) (node (lf 2089151) (lf 7822284280641524072506) (lf 2089151) (lf 2089151)) (node (lf 15101305037) (lf 9002893890470824935436) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 13960183888) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 9371864802941729341456) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663051) (lf 882782498349154316) (lf 1663051) (lf 1663051)) (node (lf 13282128667113555558440) (lf 1071946882005975076) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 24740957921293) (lf 123158389325859) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709974640019669132) (lf 1144026463994478620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 630578717843881992) (lf 53331750363153) (lf 53331750363153)) (node (lf 130857723298000) (lf 936838887815643172) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 88520417992841) (lf 864785697394393132) (lf 88520417992841) (lf 88520417992841)) (node (lf 103916399648939) (lf 7600923341861002149928) (lf 103916399648939) (lf 103916399648939)) (node (lf 1728663) (lf 765699906978791436) (lf 1728663) (lf 1728663)) (node (lf 14020088513050675347548) (lf 1507376) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279038238836817932) (lf 1135030262339436640) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115624272032) (lf 9298086856935755857978) (lf 106115624272032) (lf 106115624272032)) (node (lf 1585320401457348688) (lf 9529851918) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3375457) (lf 13221666949) (lf 13221666949)) (node (lf 101716168319113) (lf 954849988058529820) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344237589254090412032012) (lf 12617777235) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846282987) (lf 97867272699952) (lf 16846282987) (lf 16846282987))) (node (node (lf 112711552835717) (lf 92369915805724) (lf 112711552835717) (lf 112711552835717)) (node (lf 130854635749518) (lf 9371702681051725103134) (lf 130854635749518) (lf 130854635749518)) (node (lf 15101206733) (lf 103364831543304) (lf 15101206733) (lf 15101206733)) (node (lf 1024117) (lf 1098981674178215972) (lf 1024117) (lf 1024117))) (node (node (lf 12013756563) (lf 900827140340645946) (lf 12013756563) (lf 12013756563)) (node (lf 106115557187757) (lf 7822257251347178405932) (lf 106115557187757) (lf 106115557187757)) (node (lf 761883) (lf 8781388846397831544844) (lf 761883) (lf 761883)) (node (lf 9335178535360133824700) (lf 1062950679075455026) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627843104918) (lf 1134986279256293392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 9298077853035035983936) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 1062937482922655764) (lf 1990885) (lf 1990885)) (lf 3211559))) (node (node (node (lf 4899086345) (lf 3178861) (lf 4899086345) (lf 4899086345)) (node (lf 15772000427) (lf 900814488306286620) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629901) (lf 14161313828) (lf 130306960629901) (lf 130306960629901)) (node (lf 130307900154029) (lf 1507488) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113809185431691) (lf 116553870237724) (lf 113809185431691) (lf 113809185431691)) (node (lf 133603213598867) (lf 7527136360068471586846) (lf 133603213598867) (lf 133603213598867)) (node (lf 64327135043605) (lf 1044909887320358920) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800691) (lf 101166478655530) (lf 8523800691) (lf 8523800691))) (node (node (lf 1237015) (lf 1008911876090257472) (lf 1237015) (lf 1237015)) (node (lf 12953575611) (lf 7600977387255553949740) (lf 12953575611) (lf 12953575611)) (node (lf 2056395) (lf 9395634188) (lf 2056395) (lf 2056395)) (node (lf 3252619) (lf 1071964475802632260) (lf 3252619) (lf 3252619))) (node (node (lf 352291) (lf 8264898028930557345808) (lf 352291) (lf 352291)) (node (lf 13893165191) (lf 9371900862525073948744) (lf 13893165191) (lf 13893165191)) (node (lf 7852630117) (lf 103364025516052) (lf 7852630117) (lf 7852630117)) (lf 3424565)))) (node (node (node (node (lf 1204359) (lf 3424585) (lf 1204359) (lf 1204359)) (node (lf 1324114368224616482) (lf 7600923328666862616592) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 128107668906181) (lf 9372081019704308629600) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040927463) (lf 8707800032884510294036) (lf 16040927463) (lf 16040927463))) (node (node (lf 10403029131) (lf 3416479) (lf 10403029131) (lf 10403029131)) (node (lf 130303739125925) (lf 1135012667535654940) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 114361826435152) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 16375873652) (lf 17114718439) (lf 17114718439))) (node (node (lf 26939175837705) (lf 1008893184392585246) (lf 26939175837705) (lf 26939175837705)) (node (lf 1107986675349635222) (lf 7084324435803647606824) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 778263) (lf 720657313635139596) (lf 778263) (lf 778263)) (node (lf 8255332411) (lf 129753781469226) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946378251) (lf 1144026468625399884) (lf 1946378251) (lf 1946378251)) (node (lf 21475369022) (lf 7527172404258653405242) (lf 21475369022) (lf 21475369022)) (node (lf 16980353229) (lf 9003074034455920082956) (lf 16980353229) (lf 16980353229)) (node (lf 3408145) (lf 15839232108) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4630618117) (lf 3375445) (lf 4630618117) (lf 4630618117)) (node (lf 57727649128487) (lf 9298113855443775946768) (lf 57727649128487) (lf 57727649128487)) (node (lf 15772262603) (lf 116009215361044) (lf 15772262603) (lf 15772262603)) (node (lf 15638241449) (lf 91270202916902) (lf 15638241449) (lf 15638241449))) (node (node (lf 80999653353768227677749252) (lf 878296495001272336) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040419495) (lf 1144027563506122780) (lf 16040419495) (lf 16040419495)) (node (lf 123709085573325) (lf 720654014831771656) (lf 123709085573325) (lf 123709085573325)) (node (lf 15973810384) (lf 828760198977306660) (lf 15973810384) (lf 15973810384))) (node (node (lf 114908697043081) (lf 918841537910636588) (lf 114908697043081) (lf 114908697043081)) (node (lf 138001394393259) (lf 8265042157312772997160) (lf 138001394393259) (lf 138001394393259)) (node (lf 2023623) (lf 882793497290637324) (lf 2023623) (lf 2023623)) (node (lf 1711436585663037532) (lf 129754989428784) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10478164980977407000588) (lf 1144037463741677664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1614019) (lf 9298167921729048674362) (lf 1614019) (lf 1614019)) (node (lf 123709622460577) (lf 936852086116188174) (lf 123709622460577) (lf 123709622460577)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3490145) (lf 2617319431) (lf 2617319431)) (node (lf 828755251310133384) (lf 774711497837576220) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 114912724082829) (lf 122608701145156) (lf 114912724082829) (lf 114912724082829)) (node (lf 15772246187) (lf 114359947362352) (lf 15772246187) (lf 15772246187))) (node (node (lf 918828891648401546) (lf 102258473984028) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416572945) (lf 7527046288075924013086) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085524113) (lf 1062937482117349384) (lf 123709085524113) (lf 123709085524113)) (node (lf 8389566549) (lf 114360215797796) (lf 8389566549) (lf 8389566549))) (node (node (lf 237589) (lf 954870335869190202) (lf 237589) (lf 237589)) (node (lf 105565801365676) (lf 7379562415175108132908) (lf 105565801365676) (lf 105565801365676)) (node (lf 1007643) (lf 765688905688498188) (lf 1007643) (lf 1007643)) (node (lf 14093884496544902398014) (lf 1098981675117740082) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 106113677910161) (lf 6862900443329807499280) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111747289221) (lf 9298086860234290741312) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 846766899831537684) (lf 1990887) (lf 1990887)) (lf 3162411))) (node (node (node (lf 92918464454791) (lf 3342701) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772115115) (lf 1008900880973791260) (lf 15772115115) (lf 15772115115)) (node (lf 8707854109071898132620) (lf 14966669354) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484301) (lf 127555966599272) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671497359) (lf 138549404860444) (lf 10671497359) (lf 10671497359)) (node (lf 7852154901) (lf 9371810767442782191646) (lf 7852154901) (lf 7852154901)) (node (lf 12544308434414017740820) (lf 882806691161735176) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17114783975) (lf 11408900138) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080563219) (lf 1144019869408149568) (lf 2080563219) (lf 2080563219)) (node (lf 1581247) (lf 7822347323339725979692) (lf 1581247) (lf 1581247)) (node (lf 1810525) (lf 855785093665898508) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 15570763880) (lf 3547567) (lf 3547567))) (node (node (lf 1400995) (lf 7084324422609508073488) (lf 1400995) (lf 1400995)) (node (lf 40136939708425) (lf 9371873843126332932172) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852564517) (lf 828760197903564820) (lf 7852564517) (lf 7852564517)) (lf 3244351)))) (node (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 11342766215) (lf 9371810759746200797200) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035209) (lf 1004393985495842824) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781927) (lf 134150351650836) (lf 16577781927) (lf 16577781927))) (node (node (lf 13624270987) (lf 3359103) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 954873077803057180) (lf 103915460010125) (lf 103915460010125)) (node (lf 53331750412365) (lf 1728700) (lf 53331750412365) (lf 53331750412365)) (node (lf 2089199) (lf 765702099828031524) (lf 2089199) (lf 2089199))) (node (node (lf 10035244958226898321416) (lf 1144021518340046878) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 12886417576) (lf 8264916056523206393896) (lf 12886417576) (lf 12886417576)) (node (lf 12618104422855913029654) (lf 828743704692031500) (lf 12618104422855913029654) (lf 12618104422855913029654)) (node (lf 16980598971) (lf 936846584397054000) (lf 16980598971) (lf 16980598971))) (node (node (lf 3959676955) (lf 1144027568137027662) (lf 3959676955) (lf 3959676955)) (node (lf 106115691421881) (lf 9298059835337991585850) (lf 106115691421881) (lf 106115691421881)) (node (lf 1040479) (lf 87970460073998) (lf 1040479) (lf 1040479)) (node (lf 3375385) (lf 9002947964452679057476) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9463472261) (lf 3490133) (lf 9463472261) (lf 9463472261)) (node (lf 57727112224777) (lf 9372080975723843518480) (lf 57727112224777) (lf 57727112224777)) (node (lf 8634004080183119200394) (lf 14966489108) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 101166479573034) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000834017453136196747268) (lf 918841536031588368) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12819161231) (lf 1135030259721961500) (lf 12819161231) (lf 12819161231)) (node (lf 14027448521) (lf 846758102933078024) (lf 14027448521) (lf 14027448521)) (node (lf 16443662515) (lf 855785095276511268) (lf 16443662515) (lf 16443662515))) (node (node (lf 936828446616682632) (lf 1135001672419213347) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 102816351084699) (lf 9298113868637915480104) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272277) (lf 10738565132) (lf 15101272277) (lf 15101272277)) (node (lf 139104664527069) (lf 1062957271447273520) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10551960982613777399830) (lf 774698303697944592) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 7600959383852160712768) (lf 46734412161093) (lf 46734412161093)) (node (lf 1013431976714698912) (lf 114358739402766) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490079))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11208302727) (lf 11208302727)) (node (lf 1400875) (lf 918826688060915740) (lf 1400875) (lf 1400875)) (node (lf 130306155323589) (lf 129757338665068) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792233005) (lf 134151156957232) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 43431850270731) (lf 105564055535644) (lf 43431850270731) (lf 43431850270731)) (node (lf 1369129474381414416) (lf 9297933719155262193694) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 696403) (lf 738665108900970504) (lf 696403) (lf 696403)) (node (lf 138554908754148) (lf 134151425392676) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1946329093) (lf 1144016570873266234) (lf 1946329093) (lf 1946329093)) (node (lf 138551351550124) (lf 8265006130714777223212) (lf 138551351550124) (lf 138551351550124)) (node (lf 1810635) (lf 8707628891700623392780) (lf 1810635) (lf 1810635)) (node (lf 1148555360443678942) (lf 129754318340146) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 105563922088080) (lf 7822131135164449013776) (lf 105563922088080) (lf 105563922088080)) (node (lf 8412670170696942895236) (lf 9371900858127027437632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925283) (lf 90169885884436) (lf 1925283) (lf 1925283)) (lf 3326251))) (node (node (node (lf 110512261177481) (lf 3252619) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131661) (lf 900822184887795740) (lf 26941055131661) (lf 26941055131661)) (node (lf 61028331806735) (lf 1728560) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 1044939577892864062) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13892706443) (lf 139651063988252) (lf 13892706443) (lf 13892706443)) (node (lf 169332575600660) (lf 7822338308443889827870) (lf 169332575600660) (lf 169332575600660)) (node (lf 134705007206597) (lf 1044938476770623496) (lf 134705007206597) (lf 134705007206597)) (node (lf 206716105818216) (lf 1062950678538584106) (lf 206716105818216) (lf 206716105818216))) (node (node (lf 10671546503) (lf 954873085252239432) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 9298113870836938735660) (lf 17114341567) (lf 17114341567)) (node (lf 6510321693) (lf 882808890453426188) (lf 6510321693) (lf 6510321693)) (node (lf 3293449) (lf 12752224318) (lf 3293449) (lf 3293449))) (node (node (lf 3020201989) (lf 8264916043329066860560) (lf 3020201989) (lf 3020201989)) (node (lf 57729259970569) (lf 9298167931624653324364) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241477) (lf 936849887495585812) (lf 15638241477) (lf 15638241477)) (lf 3440961))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3178821) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 7527109330774125920272) (lf 125905692565637) (lf 125905692565637)) (node (lf 12101532530700077023240) (lf 9371900865823608832078) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16443547845) (lf 1062952876085444628) (lf 16443547845) (lf 16443547845))) (node (node (lf 900812294115631238) (lf 3473785) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 26941055082509) (lf 1135009369000722460) (lf 26941055082509) (lf 26941055082509)) (node (lf 100949364644900102929432590) (lf 14966734898) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1648386740300103782) (lf 1044949473497514064) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 1187857) (lf 878307491057238046) (lf 1187857) (lf 1187857)) (node (lf 12819308711) (lf 8265096195010743402526) (lf 12819308711) (lf 12819308711)) (node (lf 9003002018649834406036) (lf 129751499767816) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056315) (lf 1062952877561839658) (lf 2056315) (lf 2056315))) (node (node (lf 18790662164) (lf 1144024269602144328) (lf 18790662164) (lf 18790662164)) (node (lf 12819325087) (lf 7379562422871689527354) (lf 12819325087) (lf 12819325087)) (node (lf 6241755165) (lf 12617613324) (lf 6241755165) (lf 6241755165)) (node (lf 3293453) (lf 1044949475376562256) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1089541) (lf 3408207) (lf 1089541) (lf 1089541)) (node (lf 1892519) (lf 7822338300747308433424) (lf 1892519) (lf 1892519)) (node (lf 8560262138234951729288) (lf 103363488931852) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047258185) (lf 936838893184614436) (lf 7047258185) (lf 7047258185))) (node (node (lf 24740957888523) (lf 3506559) (lf 24740957888523) (lf 24740957888523)) (node (lf 1062952877763674276) (lf 954875276826345500) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395977) (lf 16376389748) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960209) (lf 93469494558756) (lf 16040960209) (lf 16040960209))) (node (node (lf 79724190736521) (lf 1008913530189774888) (lf 79724190736521) (lf 79724190736521)) (node (lf 105016045559979) (lf 9297996775047603634216) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777815) (lf 9002677717688710758412) (lf 1777815) (lf 1777815)) (node (lf 16846250171) (lf 107764488110128) (lf 16846250171) (lf 16846250171))) (node (node (lf 12550627475) (lf 1144030864524427348) (lf 12550627475) (lf 12550627475)) (node (lf 106115624304824) (lf 9371864826031473524794) (lf 106115624304824) (lf 106115624304824)) (node (lf 1826975) (lf 846770197963816974) (lf 1826975) (lf 1826975)) (node (lf 3522841) (lf 129757942218856) (lf 3522841) (lf 3522841)))) (node (node (node (lf 11074117765) (lf 3391835) (lf 11074117765) (lf 11074117765)) (node (lf 101716168335497) (lf 900806791724777500) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162573) (lf 14966587440) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846266603) (lf 1062942981286101034) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743109) (lf 1144021517400522768) (lf 95117487743109) (lf 95117487743109)) (node (lf 130854635782310) (lf 7822176178857304195102) (lf 130854635782310) (lf 130854635782310)) (node (lf 123709085556937) (lf 765699906710355976) (lf 123709085556937) (lf 123709085556937)) (node (lf 958579) (lf 936852087592583204) (lf 958579) (lf 958579))) (node (node (lf 10134659219) (lf 864793393975787578) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150619963546) (lf 7379535393577343860780) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 761939) (lf 7231862344203410636812) (lf 761939) (lf 761939)) (node (lf 1139548161054703804) (lf 15838576688) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014166282395) (lf 927820693310242832) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115943859833552900) (lf 7600977398250670227520) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 101165808386068) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861))) (node (node (node (lf 1140924421) (lf 3228009) (lf 1140924421) (lf 1140924421)) (node (lf 10994736881380117200906) (lf 1144006672784883740) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306960629957) (lf 122607895871524) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726093) (lf 12617973920) (lf 15906726093) (lf 15906726093))) (node (node (lf 9961593097067841052682) (lf 113262784528412) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12550824083) (lf 8264979101420431556638) (lf 12550824083) (lf 12550824083)) (node (lf 1990867) (lf 91268592222216) (lf 1990867) (lf 1990867)) (node (lf 2023543) (lf 936852087726800934) (lf 2023543) (lf 2023543))) (node (node (lf 116558232961156) (lf 954870336271843392) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823216705567) (lf 8265042159511796252716) (lf 69823216705567) (lf 69823216705567)) (node (lf 1728715) (lf 882782497342357516) (lf 1728715) (lf 1728715)) (node (lf 3162371) (lf 1540280) (lf 3162371) (lf 3162371))) (node (node (lf 123158188531856) (lf 6862945479326081286160) (lf 123158188531856) (lf 123158188531856)) (node (lf 15503794375) (lf 9371864833728054919240) (lf 15503794375) (lf 15503794375)) (node (lf 7315726437) (lf 8707628896098669903892) (lf 7315726437) (lf 7315726437)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3342661) (lf 1335429) (lf 1335429)) (node (lf 1026913085091496068) (lf 9371783738148436525072) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 128106595147913) (lf 9298167936022699835476) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 7674728321559367811092) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885787659) (lf 3219847) (lf 2885787659) (lf 2885787659)) (node (lf 11068532859376786243596) (lf 927847081589604380) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8781650092566125297862) (lf 1728696) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114718443) (lf 15839002732) (lf 17114718443) (lf 17114718443))) (node (node (lf 26939175854089) (lf 954870333990141982) (lf 26939175854089) (lf 26939175854089)) (node (lf 855785096216887446) (lf 9371954882630858309662) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 974931) (lf 846754804666581004) (lf 974931) (lf 974931)) (node (lf 8389615675) (lf 8707746001783609655338) (lf 8389615675) (lf 8389615675))) (node (node (lf 1269787) (lf 1135019269370642508) (lf 1269787) (lf 1269787)) (node (lf 17114325151) (lf 8265006138411358617658) (lf 17114325151) (lf 17114325151)) (node (lf 16980386013) (lf 107761535320076) (lf 16980386013) (lf 16980386013)) (node (lf 3293455) (lf 1062977068025610344) (lf 3293455) (lf 3293455)))) (node (node (node (lf 4630585349) (lf 3211601) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 9298086833846011674640) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302231115) (lf 9395920908) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 1098968479770247204) (lf 15638257865) (lf 15638257865))) (node (node (lf 42333143965709) (lf 89619861569552) (lf 42333143965709) (lf 42333143965709)) (node (lf 1062952877763625100) (lf 954876376337989660) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12396576851988690042896) (lf 846753704886501384) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15973843176) (lf 1044925280483147812) (lf 15973843176) (lf 15973843176))) (node (node (lf 114908697059465) (lf 864785690951942188) (lf 114908697059465) (lf 114908697059465)) (node (lf 103916399648923) (lf 7822284270745919422504) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827015) (lf 87970325856268) (lf 1827015) (lf 1827015)) (node (lf 1711436586065756268) (lf 107764756545584) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10478164980977407000588) (lf 1135030259721961539) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115490054304) (lf 8265096210403906191418) (lf 106115490054304) (lf 106115490054304)) (node (lf 193520556818524) (lf 846774596010393614) (lf 193520556818524) (lf 193520556818524)) (lf 3473693))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 128105521160357) (lf 1008893184392282140) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 14161510560) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943819) (lf 12349341744) (lf 16040943819) (lf 16040943819))) (node (node (lf 774698310208405636) (lf 107213658325020) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 6862963501421172195358) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085556881) (lf 882793497022201864) (lf 123709085556881) (lf 123709085556881)) (node (lf 958565) (lf 12617809956) (lf 958565) (lf 958565))) (node (node (lf 7748434236364146507923) (lf 918841538850160698) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 139101174472891) (lf 8264979109117012951084) (lf 139101174472891) (lf 139101174472891)) (node (lf 1007699) (lf 9002749775282748817420) (lf 1007699) (lf 1007699)) (node (lf 1139544861982818492) (lf 1098979476094484530) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8191210140627843104910) (lf 1143993478645252112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 9371864829330008408128) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 1098966279941685268) (lf 1876163) (lf 1876163)) (lf 3227943))) (node (node (node (lf 40134926016521) (lf 3195245) (lf 40134926016521) (lf 40134926016521)) (node (lf 102815948431499) (lf 918828887084204060) (lf 102815948431499) (lf 102815948431499)) (node (lf 8707854109071898132676) (lf 14966620196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 104466222415934) (lf 16980484325) (lf 16980484325))) (node (node (lf 87420906365063) (lf 116561319460892) (lf 87420906365063) (lf 87420906365063)) (node (lf 1089973376418857106) (lf 7822284265248361283614) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 12544308438262509879364) (lf 9127198728) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523800679) (lf 103365501911082) (lf 8523800679) (lf 8523800679))) (node (node (lf 188435) (lf 1008913531800387648) (lf 188435) (lf 188435)) (node (lf 12953575611) (lf 7822338316140471222316) (lf 12953575611) (lf 12953575611)) (node (lf 1663131) (lf 828760197366693900) (lf 1663131) (lf 1663131)) (node (lf 3293443) (lf 13154844740) (lf 3293443) (lf 3293443))) (node (node (lf 417827) (lf 9297915697060171284496) (lf 417827) (lf 417827)) (node (lf 8486430125394151096454) (lf 9298167929425630068808) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693637) (lf 936830091722620948) (lf 7315693637) (lf 7315693637)) (lf 3506485)))) (node (node (node (node (lf 1335431) (lf 3457353) (lf 1335431) (lf 1335431)) (node (lf 10847144904496058220550) (lf 7822284257551779889168) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595131529) (lf 630578720192692232) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 114359142055956) (lf 16577798375) (lf 16577798375))) (node (node (lf 11476770955) (lf 3441021) (lf 11476770955) (lf 11476770955)) (node (lf 103915460059277) (lf 1144019866924613660) (lf 103915460059277) (lf 103915460059277)) (node (lf 8781650092016033906830) (lf 129756533588076) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 747687701318516772) (lf 16040911055) (lf 16040911055))) (node (node (lf 44531361882121) (lf 1008913529518686238) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107989974287171734) (lf 7379472340983537303592) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 974919) (lf 6051198665889813790732) (lf 974919) (lf 974919)) (node (lf 17114833147) (lf 134151828045866) (lf 17114833147) (lf 17114833147))) (node (node (lf 3959660571) (lf 954876383787122766) (lf 3959660571) (lf 3959660571)) (node (lf 175926223028272) (lf 7600959380553625829434) (lf 175926223028272) (lf 175926223028272)) (node (lf 1135030266232471756) (lf 129751768203276) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3440913) (lf 15973449838) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483200005) (lf 3391829) (lf 2483200005) (lf 2483200005)) (node (lf 57727112241161) (lf 9371900831738748370960) (lf 57727112241161) (lf 57727112241161)) (node (lf 13758980235) (lf 122606285127700) (lf 13758980235) (lf 13758980235)) (node (lf 15638012073) (lf 11141382182) (lf 15638012073) (lf 15638012073))) (node (node (lf 81000833945388945089052676) (lf 878304191582781456) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819193999) (lf 1008922871206674460) (lf 12819193999) (lf 12819193999)) (node (lf 14027448525) (lf 639585917098639368) (lf 14027448525) (lf 14027448525)) (node (lf 15839592656) (lf 846774597486788644) (lf 15839592656) (lf 15839592656))) (node (node (lf 114909770817677) (lf 927848737165393964) (lf 114909770817677) (lf 114909770817677)) (node (lf 105015911276715) (lf 7600977385056530694184) (lf 105015911276715) (lf 105015911276715)) (node (lf 1630359) (lf 936836692819181580) (lf 1630359) (lf 1630359)) (node (lf 139105067245805) (lf 134153036005424) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1279072873654419468) (lf 1144052856904466556) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1630403) (lf 9371954898024021098554) (lf 1630403) (lf 1630403)) (node (lf 1013431976714764496) (lf 1062952875682791438) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408159))) (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (node (lf 1044936279962468516) (lf 837761893560287260) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 130305886871749) (lf 114359947386960) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 127554087092272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 102265520603164) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132547092496) (lf 7600833264370896437278) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027399313) (lf 1098966279136378888) (lf 14027399313) (lf 14027399313)) (node (lf 139104664576213) (lf 127554355527716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5704491029) (lf 1008908582051905594) (lf 5704491029) (lf 5704491029)) (node (lf 138551351550138) (lf 7527136367765052981292) (lf 138551351550138) (lf 138551351550138)) (node (lf 104576584825608356753915930) (lf 828755799320117260) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14093884496544365527102) (lf 12617924658) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123705863954577) (lf 7084261372214724771856) (lf 123705863954577) (lf 123705863954577)) (node (lf 8412670172896167502018) (lf 9371873836529263165504) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 7231862348601457147924) (lf 1892547) (lf 1892547)) (lf 3195179))) (node (node (node (lf 110510650499207) (lf 3162479) (lf 110510650499207) (lf 110510650499207)) (node (lf 8633913990596238000266) (lf 1135001672419213340) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8707854107422429315212) (lf 14161477680) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16980484269) (lf 129754989854828) (lf 16980484269) (lf 16980484269))) (node (node (lf 113810124972175) (lf 138551552344092) (lf 113810124972175) (lf 113810124972175)) (node (lf 7852040213) (lf 7527172388865490616350) (lf 7852040213) (lf 7852040213)) (node (lf 134704738771141) (lf 12349145096) (lf 134704738771141) (lf 134704738771141)) (node (lf 2089207) (lf 828760199379959850) (lf 2089207) (lf 2089207))) (node (node (lf 2080563207) (lf 1144021520621748288) (lf 2080563207) (lf 2080563207)) (node (lf 12953575583) (lf 9298086849239174463532) (lf 12953575583) (lf 12953575583)) (node (lf 6510321749) (lf 1062950676525318156) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 1099008063799459948) (lf 3178761) (lf 3178761))) (node (node (lf 1466531) (lf 7379472327789397770256) (lf 1466531) (lf 1466531)) (node (lf 57729259986953) (lf 8265096220299510841420) (lf 57729259986953) (lf 57729259986953)) (node (lf 6778560549) (lf 846774596413046804) (lf 6778560549) (lf 6778560549)) (lf 3350935)))) (node (node (node (node (lf 1597579) (lf 3440973) (lf 1597579) (lf 1597579)) (node (lf 15503532199) (lf 7527172381168909221904) (lf 15503532199) (lf 15503532199)) (node (lf 128107668906121) (lf 103363220594696) (lf 128107668906121) (lf 128107668906121)) (node (lf 15503777959) (lf 765702107344224292) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884133) (lf 1008916274136809500) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523155985) (lf 1540191) (lf 44535523155985) (lf 44535523155985)) (node (lf 1958095) (lf 828755800930730020) (lf 1958095) (lf 1958095))) (node (node (lf 10035389073414974177288) (lf 878304193193394216) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1531963) (lf 9297933724652820332584) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 846758103201513484) (lf 1777875) (lf 1777875)) (node (lf 17114816755) (lf 1062947375842476080) (lf 17114816755) (lf 17114816755))) (node (node (lf 3959644171) (lf 1008922877850550356) (lf 3959644171) (lf 3959644171)) (node (lf 106115691421857) (lf 7600977394952135344186) (lf 106115691421857) (lf 106115691421857)) (node (lf 778271) (lf 936836692953399310) (lf 778271) (lf 778271)) (node (lf 3408153) (lf 114362363281476) (lf 3408153) (lf 3408153)))) (node (node (node (lf 10000343173) (lf 3539285) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128457) (lf 756691601501437980) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 122606553661476) (lf 1679437) (lf 1679437)) (node (lf 7315742763) (lf 103365502828586) (lf 7315742763) (lf 7315742763))) (node (node (lf 81000834017453136398098436) (lf 1008913528579162128) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 16040583335) (lf 1144037459110920220) (lf 16040583335) (lf 16040583335)) (node (lf 114912858284177) (lf 7674512142180183867400) (lf 114912858284177) (lf 114912858284177)) (node (lf 16846315699) (lf 882806693040783396) (lf 16846315699) (lf 16846315699))) (node (node (lf 936836693155233932) (lf 1135001675037114412) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 138001260109995) (lf 9298167911833444024360) (lf 138001260109995) (lf 138001260109995)) (node (lf 14564368585) (lf 6272631652368769122316) (lf 14564368585) (lf 14564368585)) (node (lf 139104664527037) (lf 13153894448) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10551960982613777399822) (lf 837748699420655632) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 55530505183301) (lf 7822320312737077985344) (lf 55530505183301) (lf 55530505183301)) (node (lf 1013431976446263456) (lf 738678309751390228) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3522847))) (node (node (node (lf 13355786375) (lf 3309923) (lf 13355786375) (lf 13355786375)) (node (lf 10994520700901422022666) (lf 927833887449874460) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912724033677) (lf 134154579869812) (lf 114912724033677) (lf 114912724033677)) (node (lf 13429788191944845590572) (lf 1310768) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 43431850270727) (lf 107215269134364) (lf 43431850270727) (lf 43431850270727)) (node (lf 1369129474381381648) (lf 9371720695450234617886) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 942163) (lf 8560027915313891016712) (lf 942163) (lf 942163)) (node (lf 138554908754132) (lf 1044926379994775590) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 5704491029) (lf 1144021520219095098) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 9298023798844391161900) (lf 1564735) (lf 1564735)) (node (lf 2056413) (lf 9002776796880513089548) (lf 2056413) (lf 2056413)) (node (lf 1148555360443547838) (lf 130853829984306) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123156108132496) (lf 8264852992934283558928) (lf 123156108132496) (lf 123156108132496)) (node (lf 8412670172895966150788) (lf 9298167925027583557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990851) (lf 765693303735009300) (lf 1990851) (lf 1990851)) (lf 3391789))) (node (node (node (lf 756683911430455428) (lf 3375481) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 59926672416811) (lf 918836583665713180) (lf 59926672416811) (lf 59926672416811)) (node (lf 61028197556295) (lf 1826864) (lf 61028197556295) (lf 61028197556295)) (node (lf 9298226494919463764140) (lf 12751994942) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480967) (lf 756691603313459230) (lf 10671480967) (lf 10671480967)) (node (lf 12819308723) (lf 8265060166213724373022) (lf 12819308723) (lf 12819308723)) (node (lf 134705007206549) (lf 12617580552) (lf 134705007206549) (lf 134705007206549)) (node (lf 25233899636) (lf 1098979475557613610) (lf 25233899636) (lf 25233899636))) (node (node (lf 1302679) (lf 1008916280780783688) (lf 1302679) (lf 1302679)) (node (lf 140200686117023) (lf 9371900847131911159852) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241820749) (lf 936852085981970444) (lf 6241820749) (lf 6241820749)) (node (lf 3326217) (lf 936856487249707076) (lf 3326217) (lf 3326217))) (node (node (lf 6778363941) (lf 9297933711458680799248) (lf 6778363941) (lf 6778363941)) (node (lf 57729796874249) (lf 9371954907919625748556) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241445) (lf 1062950677062189076) (lf 15638241445) (lf 15638241445)) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p40240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68401251418206074a89fc57d0b5d44f607a81e6a2771a04165507d89c641f289cc5af02e221640de87bf900a1efa89bc57d0b5e061c89ac851226722143d051318e3a1d22897c7f91002227c42b87b510aa06f42a685aea25b42b40de50a9a1522272895c5a722530e1c7dc51278d36123a892c5a506fe07342b8875ea1eb43d43da5123a20606f2890c7210e3e179288fc04502c2006c06b511d8b4a1c8c1c48764a23703dc248511989c6141a88bc3c90a05445605281b2a227036c0d99111814a04ea887c4e30a05443642b8854a217065c0d85109830e441e0d89105a1661e7a852c19102e242940de51039f8e061a044c171219d021e0438009011144062d283910ebd43fe2d2869d07221d8a87ec38d164143ee34e875ca1f306742cf81bb01c21a8c58c50f782ae42ee26e90ba8d2b1c3c398468f8d1e1a542f250bd8b3a42f287ac89f109943ce2d3837721e305fc0e650bd8b5e213444f87b5113a42f2877c1a301d2072a860c4dd218143b61ca885510ae2002875c4dd02e2056c0c3879d0f3e227c44a87b5106e06f42a684f2a1d32134873c89f1139439608481aea1c71c74870c5950cea1d2a86fc38321b7169c86d50dd84ea179286dc17f1f7143661138318a197432c3d850d78eaa227444f90d58ff20e5285bc59f0af642dc85350d387ca10a2868c8951125433e2cf8361033a06f2866c897107213ca41ec83d2197215c44c8730a19302bc0368caaa18f20dc409c895102520e64428838a18b13742798fef1f6d430e2ce8709214e1d544498895114143062798187217f20dc44a879ea17b06f428d8754a17713cc41c88850f5a06c285cc731216f16bc7f0cfe111251ef642b87bca16b3f8c0d850b3912a1eaa858c6ff215f215442b8888a15b0e54855c7b52153227c3fc50a78e121cc2852c1b10f6a227c3d450138b42404a851c1a30399080601d82008f9716441e485048c3f01cc3e5888d0eed187630f861d0a754286391909f8dee1d7a84ec5d90bba0534177509b808a035a84cc889212f215c3d25095812e033a3ebc7d7111e1f8c16e50938c0e140437250918fc60b6a847c2b50d6542360fa8097052e09da827c2a3209d422e3258097053609da43ac2d710ea1f0a844c73f0c0219fa06cc09f0ae5035606a800b01b1421e0a58160a10307dc84050858c0e1b72841c64320fd40162918525200942060a59024a0ff0244131507d8b16141a83dc3b308920f1a827c04501ae413c1ae480d9096203283cd0470f8141de22d846d0ae541d639f835ca0e7052c838c04502c141be30b85e4a0db0ecc27683c4a0d71f0c43a82d8a0d3023408580b4a0cf14fc29d50658cd217927f8c04d1fe1219e43e8866a0c706a40d38024a0c30dbc1a04783911e1e0a82fc5ff042141763ec876d042d1d9e3b38006842b07ac3098214a0b71f8416c505982160b5a82bc21b04b541563e5888d0fc20b5a3b5c76b000d414e43e8870a0a3011c108c1f10421413e3a1873b1f613ebe82082de87bf0ed423583de90b70ecc2f984ed078d119e0f88fae88af119c22b85728f4f062c3bac7750f4d1d3e2b684748cbf18f4307865f0b8e21b4446885a8e8f1d1c2af874ea09b0ed41ef504b8cbe0b64824c87510dd08260f88047053a08223b4c63f03da1da280cc78310eb223c3f14769811e11243b447d583e240623b4c66110da1da43ea82628ee71dcc43a5047911a1f2a132c08f0892405413247cf83e2013c305820e8edb1db43e74861a08a18fc3ee85c70ee62182822c63f04c1410e16c90418f9622343f042298bca009411485e5004a1be481fc181062d40f635e86dca077023c13e825ea073223c3eb5037a05a1e0281ac3b5009e182c1ed5033876a013c30583dca063192c13b502f83d60852816c88d0fa940ae2c8846e88f3149c18b447388f21574239478790961e1a814c785204f21f440550258d7a0bba811c1f1041140860f8804f0c16083280fc8710f8b21f43e2501d8caa028413b501b82961af419682eea033182435e82ef001a084280bc2bb0d6921763b6885d0b8d405633087d5111a21b2809c58b0a7a16e210bc1ed00ae085a808c89f0f69403e3018744a01b1af43704ff380aa3fca805c0a10ae5402635e85fb0db5401e1cc8883110a1ff2802c5a10b6a1d742b6848ea007221c800c87b102d3ffe2d0854109aa16e266fc235045a337a7fec5a1096a10cc2484ffb8b463f5a7fcc7270e4a17927fbcfbb03a63fd60d180249fe7184410c442b8856148c2124ff1876a140430383de8c9b193c32685729fdf213c7f6c895106d3fae2c184f11fd306bc7f3c839110a1eb27f2c57d035e16b47f1c7ab1fc322544274fdf885e11327eec51b0a2a1d52259c5a307ca10cc25984909fb709a41654fd98e3a09a41a883469faf0f9424a4fd587ca168425d84909fa71c8c3b04fd18b16163c5844fcf8b42131c2c685b69f9b10cc2374fcb8b4a1bdc391876505760d1a7e4c18b1f8f1ed444f879c9f8b167c0ce8713037e3f0e3aa87bd10ae229a7e0c6f90bc93efe32a857286870ccc04f827686830d0c2b883409f7b183c32186889f7705e40d081d28cf719ac33d85e49f7306940e6454589ba15142794fb78b3215dc2d74fb5839a06840b04fb38af2166425585aa9f63025404c85729f5f012c1084fad83d208027d5c04501a1) (q (ReplayFast.packedGroup 6 0x1ff41cd4b17962a1e844428851227d2c560aa818696270e0c0bf8ac3834a169c8d98fb894ab0b541cd49e5913e1fe443f879d07321c0c11f818a8f6b12f47fd45158a2a2c642d090f9162a076c0ec839f14aa2794561817103222c5c5899123163e16248d491cb16421bdc3da8762a3971c3c37491cca2472c5c5898b190a2a2c5452a81d9158606442cf817121f20e7c8ce8b2102aa0d9c891519b9f8e06f258bcb190a2a2c5452a81d9158606440b890f9069e475458f4b15962a43e458c85a1162e2c4c1ac90f116421bdc8cb516182e24282896c157036142862cf912c962f2c541c08b190b422c5c56190a116420d9418e8f6a962f43e458b835ca1fb1bfc188c31111252c5e58c858f063a2c6428a81d722da279458b808722c143e658c85a10a2a472c59086f721fa076c0ec8379233a469452a89e515861d8c58f8b13032e05c42c491a90f6b43e43da889f0f5222448cd50ab86c205c41ca90ab219d475e37b90fea3ab16240aa9108a3a744140c351d18b4245328e5cb190a2a1ba487e81d914aa2b0c0b8819123962c4c8e7c713239b0d9c7e151cb9632145487e8a5503b22b0c0b886e92396473458f4fc38b3a3f0a8e6c1550d9a46328e5d0fd1632145452a81d9158605c4374858f0e3a1d240aa91c98d864632878c59d0e2643c28dbd17d0dfd435e2ce90d6a1fb0c747b34b1d86ca3df258cd0fd163a2c645908379233a2c7c2bd85990b5e213c44a8893236e465458951b7963246dc59051c7856a0c3a8e2c37923052c6658e8b19163e470e38491baa30f13740ab9186a383169c0bf81a503a546ee36690b896332c742cc8a550afa16bc42788950f562c645898b1b832e452258cca550dd21c7458e85990afa16bc42888850f4205548da8187163605c427185931586169c0d291bb163146fe05781ae963343f41b68b1d0b3215f42d78851110a1e84426889f104a14540ea817f034a074c4f280db02062c64252848302aa46f628c8186a30316948c051b9886615ca8c0c385230146b637b85a5232f1c5c87d51658b4a453287ed1b916262c742cc8a550afa44fc42788951126465c8d686f70b4a43f48b251bb885a15ca8dcd1ad236f1bdc2d290fd230146c636b85e4a35b2c7458a859916421ba48d88b130e260d8c8d651b59f6e1b4485851b196422c5487e851523620d9456185a702fe06948d9d13d03a546c658e8599162a29548d7d0ed227d43f687e835f163a1664374838116261c4c8d6c755113a227c426913f14a9456e2cc857b0e12456a8d5c7b5113a06f42aa8754a31b061c84c86fe8a2b463452a851506b639ea8d4c53d22262c6a8c6ca550a2a2c4c0cb918d0b42455429e8b1b2343057c2c186d1217514568c6851521be2b0c0c891a1163e162436691a516421c2439891a79132215c3d89148a34b0db42d090a086232254440430f861e14e418851a38f62215c44c51a1a1be2b0c28a918d0b4245542c7853d22622c6c361919f8b06055c0b890c0a31b463452a4fc39f8606f28cec6f72331463658e918d23222c4a8cdc6f706f2466458f870f0e621b2c58d84e3032e06c40a886c30b4a141c2af875ea33316948b25197963e465638791938d9a1cc28c8c197231f16642be85af109e22543d59148a31b2c742cc857d0b5e213c44a87ab21be2b0c0c89148a317157c2b08344a31313748c3c6cb09e545361c290a0a227162488950f18dd20d8c86b4515a30e168452a90f10a2a2b0c8548b1b0a7a16ea894c1bd21560e62854c1710322332e2c18157221114568c3851513ca42a42a08b17010e01b418e8ccaa153168487885ba8a2b461c2d0817f22522c4c58a8a55231214f458d858302ae442c3d588950ff61e7c45081870a2a45321cbd0a9072d46268c390f10b4213642dc518794aa2c5458e8599227e213442a889f10ae1ed444e8801229a2b0c0c88171219e06f4589835f06ca2c848c1c5a5214146063919182a29b169c0bf9129162645341ca81cd06c615c48c051858d3a169437b8762a3071a743b251798cea11da8a6c35f071e2c8437487130ea943c62ba8a5521e245e42c5858f15862c6c58f819122271b2c87b50f194aa2c542ba8b1d0b3244fc427885510a2225442b88850f5620043d090f113ca45340c5839b072a04541af81b30ab2064456150f194aa2c742cc8b15227e214444287a110aa215c400884f112a1eac426889f0f6a15d48a6818b00ca0e541af85591586064488981ba8ab315842ac90f0a29b05b40b8914d1585460684f8b20a29b15842ac914ca2ff16848ac517d9fda22028bdc6d10dfd45e60bf85a70ac215d42c5858f039a2c6c58f835f071e1b2c59086e9218542e62cc857b21711fce44a87f2a2ef00f4069517591021bfa350c6a122dd45ce873887ea2e30f8c420c89f108214728b7c6f10dea17928b6c5a109a615042db4803900a200a8b5c8a5105721ec41551698cea134423a516782ae1b2c86051658e2e1d7a8b1c06d031545860368cf6a2bf055c0c3515d8d9a1bfa8adc75521d216ba8acc4d90b79455e2d383891f7145562c785baa2a33fe48a8515389ce15ca8a8c381068a0d1c17490dc87530dd41d4514f898a12528a6c38b0399452e2c684cd0b6d44c61a79130a29305540d851478cca1c6c3a251458bfe082a8a1c5a706ee450c02c81d0a287169c1bb90f32146) (ReplayFast.packedGroup 6 0x49448ab818b23ea01ac26b89f4a3eb145491c8b5523ea45728abc16d02e2455c56851f58c46145428d818b00ca47d2928c599227e215442b88890d9a1c128c3c589230d48e6038862b2471493e2cc85aea49b1c3c85c5107a20e06328e5c1712395492e271862b24921c0c28c8887111221ec42b88170f4a10140c683bb02a21412924c0710c56491e0c590990e0549160378b5f248748fc5b052418866163425a846ea47f1ba43848589246f1b34912522d8d96489637f8881112a224c398520b91021bf28f5c59f02e206f28d9c58302ae442a8cbc1e11cbd4516250920a982f07c48a24b6782a2446252ac71b0e32179240ac885102913c626e815722163f9c2784507a26a0632212c66f246d01be60b806f0a2a141c2908525232e148c52a85410a7e109491685990afa48945bf913f02ae216488587b3900a1eca212cb53169e2d34374857d09ba055c7db884f10aa214444a8857110a20dc44487a109e21c0c0c683bb0c460194035842509ae27ca52ad1eb14aa2d9c29e90f116d62dfc03891ab8b06055c0c69105221529568f58b53168e2d3c37480710c5614f43818b4d1112055c4f2c8570f4a0632283cc1700de14548d591ad246648bc2cc85a90afa46445a989e5227e1ba44278855112a215c3d5880111121bfc361817f071646cc52a85a701ea074c0c7856b036205440ab8507169946ce1c5817f0b4e15848d98558a47b213c915c8950f562c6a52aca5513e546ae28a8c1700de46ac8d691eb13ca2d9c2c7921893cb2d4c4f28acea357488c8d551f78b1e45024fbc07113ed46ae28a806f182e47ac2d391ab16ce163c2db9141099a021c06a90f116d628048fb807105aa32b25b3d22b16cd46ae28a91eb0b4e2d1c5a780710b1e16dc8a084cd010e27cc06a91ab169147ae8f58599227e489442a885116d648ee42b888500e218ac44487a12473484c0c551eba3d62d1a91bc6650bc948d634f8fd6a467163c8b652318e061a0431186b4a45f2d3c916d0f1170547a638b91e8a4572e0c31586e90e260d8c914c70310fe227644f859d113a1d528aac5a122a948962be91f38b320d8c87685aea3d716645a9913f0c561ba48578702a35702bc659519b8cea1d1a8acc57d0e26065c9125031a3e627d260bc51500de40c45ae8c1716c21c5c8f5909f15a1305e28a806f20622d742c78b45032e1674389881122822b44893817106ce466a408c51522da2d5403889f5010e45648d584c1099a20445ac8b5701aa227c2c3842f015e211460b8556a2b316842db853d16b613742c18157031a1e743cf889f112a21143d588370aae06bc278842d014a02bc1dd847116ad45062d081d722b140c68188b6124462c5c56850318afa16a42cc8b45032e24b438986e9244e44fc568884d10aa21440bf85a7113e215c4429141108a227444487a10eaa1d4c38186ff162a0d7c34086230c561b0c2888b550aae40c40f389f503a201ac081818d16b2055c2178b5b16ae14fc88b50318b4e03d426b81d305961ac40d19030a1f7169437b90faa44f1c4c912c3672179446e2d383e5097e446a910c5a72441488e38b909f8b4e0e3c84f52218722073290dc82510213f5e2d381031fad483626e84f0a403169c1af80f503a145062be87130b3a169c0cb85610b2a164c5ab8b5b09ba16bc426889f108a22742ab8755085e0d7c8a08b58a3bf05548ef839a80df01bc900858f0b4206e490c85250a7a483438e921b06be1d7c90fd0a916fd487636890c0a437167c8a68b7f0da243aa90cc5a10b7616dc90ac4d903b9483603792152419485e2c181572181485618e836507023daa894c59f2251484e28d8702a42342cc3fd4e7d870239f2906d20100de14548f5c1910372449c3cf87a3112a21ec3d5881723d6163c906853d16b6483e2c1912ca41b16842dd85b703ba126426a84c316aa2d64038920b87c6101a8dfc587237d46ae8b684c116aa46bc5ac50bb8b0642ea4f2c3650dd2167c0b889e523551dbe003884b0edd48262be81912273167c89c520782e2061a902c3650729480e26b8140a40301bc0dc81e123f547fe052813ca3fb135c35a51fb863a39b28fcc06b031547de50080af16e547d6215823d204238c28f9cb5701aa02bc2558d36a3e3213c8f7c8950f5606ca8f4c35f23c9449e0b88b14962f167c0b88b1696330f9489348199106221458c406fa3d247bc568858f0b42145440c81dd13a601bc2de4819a3d247bc28a858f0b4245b426c8ad30b6e01c429e8ad909ba160c0ab818d0f3e225441b86d109e501be16a849922da13042668ad315ae2b5403791af015e2064092879b900a1e6a3cbc18d22661e5a412c89f104947be2c790df03ae0c748f891ef0a2947c618e858f22da145404389f700e233da8f7d16d010e01ac67b51ed807a033a8f5c58f0c5645b45aa51e98e3a2c4c56d851515a21664891913f06be21544288857110a200444487a10736479456f86e9236a1bfc3818ad90d8618ac11f84e30b262b4c29f850723cf05440c651e58b4a427a8f1c5550a9606c28f0c2f50361477e0c391dda2661ff2561c3831585476e26e815f0da2160c279511789c6445a8ecc4e30f9546be315806f07c6128c20351a98092033a8a3c8030735448e2cc91aea1f3165433a87449f7315cc3a291470cea10f2590c5950e892c7e1e785029633))) (q (ReplayFast.packedGroup 6 0x55c8af8191244d4a0e941929716b6164c2718a6b16ba49a442790b3109a20942be81e1253a146494f8b1b16894a7e2d381a50e3a47042b980db01ee10b42418b58a53b29ac5ae929ba4d221448998b14a53317f41ed529794d62d749349295909e4a4e7f691daa42744cc424921322bd4a462c48694a51f055c8c3928da17e0612945c12d00f23f2a944c21b059940fe110903ea50f025c06b50b58322162485a528396be29ac94181d715a24a160c891d582e24752913c79d0f3e40448599226a5072d7c5358b5d24d24a0642790b323761554446527f877649f6361850aa4f7194413b5279a4e6062a93bc04f24eb182c1085273a26621442d85271909a16c2937c7170eb944fe89f875ca4db10bc240526ba1662232934c57d0b59499e22585510e65499602683daa4c703d48e05261877a061492fd0bf2419491610d830ea44f06ec0d791ff81b647fa229c4530ae5472e2fe83d6a29f1f1c3c380be8ed701cc3b5877881df03bc535514387ca108289bc03f00861412897c18100be14ea87bc6c302a21422875c58b0b6d42960258508a0ff05ec012507b88961204412881aa08b166c922486183da2182132c5ef04c940ee0bf91429fef166489b4ff38b3244ba7f5c59f21493f962c190f69f97169c7fb4fc589ba3faa7dac5991fc9337e2d38fb4963306748e5489f833a489a44ac5772189223e2cf90ea911b16248a44769850a1da2442c3811f95220e1b38fc490fb12f458c487b8b46453a100c5f7040121e60f5907e90ef17bc83d486f87460c72435c23319bd217e11b8ff290af07b481d480583da41120dfc59f037d084e0f582128b6316642d842e583de0b92131c1ed04c5097e0f6825e84c307b4130426783da099a1e1c3b307850f161d983c4878f0ecc1e344f589ba13d2241c59b090513ce26e84f289df137427747558b3a1d520ddc59f037507062cf81c08eaf16743ab47538b3a1d4a3adc59d0eb5121e2cd84868903166c24044858b3612123f8c8050fe11ec642b87b08ef721f43bd476b911e1daa404c88f10111f0e44787c29097223c437482190f620823ccc87b0f311476442851c9093221444147ed910a1fb23b8c8950ee1207644a881c8fd722543f547df912a1f7a421c89f10851fde3fb8878908f1fdc43548338fee20ca407c7f7101d20c642588308f1f212c3c7477d90961df23b3c88d0ecd211644688768f1722343c545c790be171a2abc8490aad210e42285568ee3211c2ab451d90861472003c771000d497637491cd8e2606748e6525b8c2208660f58218837b167c0de45ad8b3216b292cc01b05dd445e29f8591222d1d662ce8758963f164c58f5235897a48d2851c5a72145495e0ed917e90b700e442d508383da420a806c609201940960fb90249fa716947e9420f83e2083a1ebc3b507ad0f761da83dc8d83139c360434383ea0d0a0a7c4e9029d082e0f8820a841b07c410645bd8b4216f22ddc5a10b7516e62d085b88b6f16842db450b89c6142a282c4e30a0914262718508887b0ee421e43d9876a0f6292ac0951f550f6e1da83da8923168c24845bf8b4216fa1f7c3b707dd09de0fa82768927168c249448f8b46123a24ac5a30929125e2d184968ecb16943b2475d8b4a1d723b0c5a50ec10bbe0fb82ee83a3169c0e841cb8b4e072a0e6c5a70399073e2d381ce8ebf16943af47638b4a1d8a42ac54110a947061c191c0a4a70de48ce508b83ea422a80ec1f520393f3e2a08fce9f77169c7dd525182fe0e2c0e9c5a703a5492e1f3853aa48b06ec2a98482a4770f9425f8428a44b00540b345ab8b32062c89a85aaa43b10cc23a47a78f4e2162900d1730dfd47d601e807ea2af04e4043514d8af61c243749224a2971c4c3aa817f24012c7e27186d9163d44fe36c86d70d1d43be0ad921c880b18ac20250cd8cca45ba829c2f71d9d325617b8eba989b2b442d390ee983f0e0c0bf83128f4b1b543d248938c46108242ac5a10b1a131c2dc48378b121f2a405c66120a6202a40bc58922151e9626e85890f49204e2d0914a90230f8c7ef8403102620723e5c19103611eae38485890e611e96398815f2199140e863840081df01bc5af85890a2a03bc2818b5b0a7a14fc5ae8b550b5f16642d7885524762142281d187106e2254427850316aa15045ae87a18b3244fa281c0710c561e82202c4e300e2492c28d851703161e8c3d2887b10ae205c44484050e0a0eec361850281df03bc92285a500de2d7c8a68b45032e1eac8b6858b22262d6a3d5c06f16be49142d280ef229a2d14387819706b214545aa80710c561e845ad858b0b6e13640438c1f10211e860ab91870f4220dc28d88950f3e06223d0c6cb230e11068be870081df01bc5af8b5d0b3244fc4278895106e461c5ad84e30a2a215442b888910a222143d0923916aa224c3d5884d113e21142c48c4d03ce078426b80ef06b22d140cb870f036206cc39981510f962d5c2208447192a155a077c06f16be166489f885510ae22248ab915c81d303a40778024a2af4914373911d8d3a4472626c06f16be166489f884f112a20dc8c38b5b09c6145442a88571112214444287a124722d5444987ab109a227c422858922ae0d645a281970e1e06c40d98c4d0e66155c0a884410f962d5a8abc06f16be166489f851510aa215c4448851110a1e8491c8b55248a) (q (ReplayFast.packedGroup 6 0x15f42cc887d00ca4c742158ad1097a132486f8b5916ae2d1421781970e261dc298ed269109a40440b88191037604247da531b94d6055c5ae857d16be4c4c934884f1fda46228a1c18313ea03bc24c84ad095612945aa8b5716b218dc1e49142a63346dc279531786ce47aa98ac04907b54c4e24c818313ea12b425584a516aa2d5c5ac83e5262310cc987c69f091d4c36240916b0ea54b2689992c8a60b024c06945398a720732497c17f125d4a3694684f2a5fb056c946892a925f0e2c0e6492b8b02056c8c4487d830627d4077822b125e24ac43e8499260a2d540368a6b03ce13342608b5716b202bc2c38811078205540c6879f0f4642cc3cc81af03264bf2985c3bb02a21412984c6c30a160eec958d2b108054c1e2b68476a60b21f40c1930389a6079a980c2230df2188297fc04301014bf608f812501be037416c876f0fcd4bee1dd910f25f31b0c8d452f7889e4bd641087aea2031c5c88052f380b20202978c08125df00540b052eb8e461d7a3ddc82b0f754ade0ad90c08c4f056c31351a9830e40fe28d86fe9a47188c213487d830627d495b887d246643ac5ad903f16ae29ac06a8157015e348a81fc183256e21f48d4858f0b6e14944fa923316aa01b4077867525d6340c976903f04a61ada976c043007a11ca81fc18301de02041c5903ea5d7060c0ee52e98ada11d4237804907b946a62c785b70a4648cc5aa89f50952128c5ab8b590cea10cc7fe847508de024c8d452e78b0e42cc40e81af0aa61132972c46f08e610dc971c045019d42fe85f818ca5c3476c36891b6a5bf15543aa52438da2056c8c64d2396b62d5c0c189f516aa01b425483bd1962348c6c5803f07b121f65af92b714d6060c96f80d516ae21f492152dd8bca1a4621c8691091d21f60c189f5015e168496e8d910aba12a424f8b5510fa2d6296fc58d25ba29aa3d2c7090f494b7696a85b70a7a2d6a96dc70925b31ba43a952d7807e020296ac15722e94b4e00d8160a5a300f423852cd8a3a4b263dc882920894ade0c181e6a56314640c552a580260202930c71321771ba43aa448d8c9a123421e4fc7877a4b22626c3e3090524b602183d88307060c24c8fc721764ac44968b57030603bc24c90bb1f8e404c5ad8b5f244e2d5424d8b5914d6461c41a901125a2050409f806500f24a3c06b816d02e23132913c07d0c6e050c0a0842b009247fe04980d6a17724b45ab8fc7030612640eb8ad114d605c42c390bb0b1e48cc5aa85b70a7a2d6c0ab922724c142ee7e381d715a229ac0c88171030612645af92cd0b1647fa83fd011254906060c0907e925b3f1c0c184990b1a24b42de4931a56e20d2496cfc70b1a060c24c80ef125a24c40eb8ad114d606449668b5f0cea1adc2db86350c6214f452a8b5b0e8a055c36190baa59b060c24c8fc7032205c42db853d23ff2d6c8c3928f223620d4032901123fe06ea95cc0f90925446e2c481571fd2461a7e3c183093203bc5ae8fc716ae129c24e8b5516b201f488d927381f2050288dc18316ba3f1c5ab84a716aa1264077807d0c6e10ac24e8b5903c2446c07b843b027a012406b4fc796ba060c24c927316aa12845ac8433259a29ac95c80651f8e2d7c33a859508ea049c9654fc7886605547e352d181b603dc56892cf82e206440dd52b98afa050406d80f715a205c495c52cd83062d749398b5509422d64219849903c203dc965c69f092549ce0778b5d0306126403e863708560eec1e48b5b0aee3edc4278fed24e64832964c5770d963edc963cfef09dd4b1639d8572a58715f495cd24f0322213495bd01103753f1e2bd92b701b603dc5688171032206147e381baa56f124c340869b16c21c24927884d10a2439c89987530a360612950d0e9249d452e1de920d089620ee410883a8c4f15dc36892828307189c26c81828a0715fc1de85032419060e0c18b5d0b622134428882521ce44cc953914b030a0194950514b82da146428d817115a2437c5a2914b16c20e3c37b81d1039a036c07b857116b24adc3b2514b8b32452a950d2a716ba16c442790b3109a40440c18a6b0afa4ae495050b5909e42cc40b8b4521be42d456852c182f2009295fc6e9257b1c243aa52bba3c61cc295cc19103763ed4888c0db22214a8656890df25414ade3408486a56b181c1ed46e5902e437c5a2462783061b9431352b3a2fa13ba372d0130dca4ac62c785bca55310cc24746e596b62d7c3658e890dbf1b942e686dea2eb1b2c2c084f321823fb428d9174a4e7055c535462796ba189c95492730319189e954818301de041c1158e6919a2094c126807d1d0e389c72a8b550c4e00dc957c8751f594ab62178482a553060c5ae92a725522b440328a6b24d2213442888252266061c0a181410a32029406d80f71f6a2d64955c55309054aa60b89273030d4a9e0aa8a6aa54b036c0dd52a38bd63eb2941c5ad1fde13ca0a7c179029d431e86384028307060c9418a6b09b22d7494fd269253b2144899929ca5370e2c9444183a50613640c1525f8b0e055c8af83bd24bd060e941813114d62d740f0857d24d2213c859929b0306470495052978ede171a941d29f14d64a0c94b81d715a206442c18157220d4a868858b44a53f2d74535926910a244cc941929d82aa0632941ca6b2506075c5689227252f2d6c875c53d21d5489e0b880650b06) (ReplayFast.packedGroup 6 0x1dd4440818907ee1c022a2c677054d0fd60b8910323d50fce26e854509ea0fd40c4879d0eea210444583f287eb0fd41fe884110fe1c0230cc54b249d10662bf84f288171064205853a8c2f186430b853aa79b1824370538d8bf64e329e5c1ed04f608029e4cf991eae0bcc7675293a52616b29e3c605054208429e2c6d10afe4c629e1c3bd24194f0618890a6a77f1b34900c70924021d529dec6ff215f42bc2d653bb909244cc381851b030d4ee60709360a76f024412f53b5898216f29d9c36f276309a41a353af84d20a92138c2710bc94eb63f8888aa75713342de53a98a8216ea9d3d0fd232940e681c87e2a6e7065c2c481b2a6c3342c65a81151b394ba61f284bd08511f2e2be87ca9fe73fcc1ca45998afa4dcc3d0418581de4d842cc92e903b607644fd8ad9032205c49d3858f24662d940368155030a1e7480881bb01b603845ba84c10d3e125429185b6a74f2df49bf923f16fd4ba65bd857d25d22b640ea89fb02ca05549278e0310a20c6c899935aa74b02bc6bd53a38ee619829cfc19703654ba658b8b7aa39f48cc2c784cd0cea4ba487051a5877a363a498c67516b51666077859903b2076c9b0858302ae24c491990a913a62b4c03686d1217e13ca88dc6e902e206448e7493181de160c49890a915ba461c38486cb107924c68d28191223624c49bf8b84a527227442645998b324d840779295273e1b0c949834f1fca065c5a753a180d606329cfc15725260e8c0b293998da23802949d29502ae4e640ea837713fa4dc428a806b031a4a4c3cf5399a52a42a456d416b8b2a19d4237416582d600340b249f780d627da9c4c34f06da4dc29add35b0319431603591069fdf1b448624599a6c24e642cc4b778d961bfa2ccd3610b0603bc0ab8fef170224fc4a18b850b321bdc8b283790ebe1d8c5a8855f0e0e15b438f869b0d1e065c5bb93890b5a1264250849d16d22dc41e5939ea713160c26e884d109e210c8598fed085e06bc9068b71014a0eec33884769fdf055c7f78b83230e45949c4883ea73f19c4237539d8b064dcc7db539b8d961cc29ccd23f17024a5694a8fb6a72f134409e4fef9f6e3fbc8c3528d80160202872c1710322055c2c1928d09e620d441f90110f6643940dd51a595ba2b7c8d28acf272b065c889528f90861ea288dd11313fd24c60b881912236461c947810912614e4e0aa8ff6800f203c0035391808e033a9c7c09b00494e362fc8746a717040c24b53898f66205c5a75387902e4e167f187a0a6e7213c85987caa6c303bc9b981db03b226f45208a7302e24d842c7923314da01b49298a790dd24e14534871d069e44c487086c314de056c2bf928ca70b13740b8859f0e264c5c0ce83670f6e1ee43de851d114e0f841f1875b14e21a04260848f085a10cc3b8857f14dd4e0e26093818d3e1ad29b0ca4102e229dc9c091a526c229e29c0ca69163229e49bfc37923094df62ae85b6a6e703bc9b98a7314ea494c53c937b8dd246d29bcc4990d6d4dde1dc8572a6e703bc5398a7514ee4dcc53c8fb710a24dd642486cb26bd4dce53b8a7306f21bdc3af87070d9642e29b8c31b074d4dbe34e876287e70fcc380536d86de0e9a9b5c5770b594da634d848ea6cf1b5434a5365844a00929b1d1210eb94d863749242a6bf1ba437f42578436095a9aec6010c8a17929adc06b0a294d6603585aaa6af425c0c55355a0520f0a0c1c0e1030612129a9c553089d4d4613a8346a69f038408f534d81c206ea9a5d0d10b021cc298bc19d262d4d261ba83a6a68f08e47965345901e1f229a1cf3f09da37ca9a0c60307b54cfe4128482a67b1334809533b832206f299cc3ef0a754cde36f8f98a66b057c705533381c23132228c4ef10761142998c84310354cbe2c684cd0b714cb63d49011104a4cae43e81baa6531334875532787da04047fe51efa3de209a030c06107dd4c963668f98a647175436e53219fc6493a98fc889221a493a98ec6bb0db94c6e04980ce8ecb1c8c3b253138a6a10a2983c3e5091d4aee42790b321a24aea866c66f21994bee2178842a5cf19d4972c4d10d6d0f6602483d8a54f15bc23a514387c649b287ac42d0905412e1ee860308e93f360e98b6181f603fc0124b5f896e10cc9654b5da60e1d325adc4b71f992d6634f887a96af1a0c8254b55a1ea16b2535c2e90d8127d6305904c90a720ac429487d8a32120a372c49d24d9060e2a981ba81df060c4fa887d14d603bc3728b5f0b1e48cc5aa85bb0b7a01b429e8499099a13045ad8b5716b2160c05783bd10211b96077887d0dca2d6c568c53d0b1616ea372ca6b030627d443e815716ba2d540369187251e20fc0b887b30dca2b425aec0ef10fa2d162a084d30b7d03be0c189f516ba03bc5ad8b45095a450c29f8b54968b29ac5ae818313ea49a44289133254e2d149538a6b030627d45ae926910a244cc424884f01de2d6c5b085930a7e42d45ab92fb096542d629f85930cea13248ec83c925c940c689a926896c32d74535887d16be4c4c93492a7216912ce05792e681df2d74535887d030627d498d80ef093212b4252903116aa2d6433a8595096610cc23a846f01260f3406740ef94d6055c26e857d030627d4934884f10a23fb4899920d01de2d165aa806d031903be53591ad16c20eec934885122660634077863714d6060c4fa9269109e)))) (q (q (ReplayFast.packedGroup 6 0x1cbc2a5873498f7064485e4c718a96155489c4c6b98f631ac638551189422a2a1efc0490c060f7aa87c4a91781543634c86930bc9542e15f825aa94f195c2f2485f80ae529a0f5c1eb10bd542609a80ceaa0f07d413b85db004931ae13d8c6aaa0b003c06b547d808e51f2621cc3f188e09ec62155018bfe011c1064c5d987e31741448c46983731ec60d8515185730aca808c6aaa0708ec1438514aa030a1c63d4c758ef61f62619cc7f186609f463a54ff833a47aaa7ec5ff04a253ee020820ca9f31df43e354b584fa52d2a7bc41d010553d6165812d020953ce02e805905914d961359364a48f19dc3a647698bde1da2632c63f04c530760b892469837307411682331835307660e823918c953c631e8660a9df014c03954ed84360952a75c57b113d53a63c380b4a9cf184c817c2d90fca1db481754e580aa5332a71c09104c5538602a8218a9bf0ffc31654dd8f82411c81754db8c86098aa6cc60f0c59535e08380d0a9ab015ca6654d380ae084aa68c0570431533e3e09047042553363098218a9970244a5742d78c860b5aa64c05724b5416e816905aa98f2cc4596849d16555316039877b0fc9530e10c94c18c5a52fe42387d2a97b016408254ad81220b5ea5682d6a9774fac03f54b9806a0f0c81480b6a96f00b47d6501f8be252cc80f8660a7fb183c9fe54b5811e52ba9fec5eb27fa52ce0198faca963104c81a54af8c860b6ca56d03904c552a602b94a8a9570b6c80c80b8a9531844a53c2db20820862a52c5c10b8a1982a51c073101e1dfaa50c08f04c54fae1bd93eaa93f0f8c2508482a7d707549f5549d82064702a2cc03d024e5162a4dc69707d6123aa4cc591086612dc338949787a611baa4ac4170bfa010c1ee534f893e4d3a32fc5e70cbd524e0bf837703aa0742a48d0ed249d523e6b28eab051a3cd2a46c0430bfa105c1ed548b8526011c06b51738dd245caa44c5930b2a4132671c00f003a165406b4cdd8c06181c3a34cdb99ba08ec11a823f19b5337666e823d0462338a74bd4891e71337674b8cdca9133b3c1438d86a90f3b246c082871e6552161f883c2a90700fc0424ea1a9063a846ac82831a893a861428ea0a907360c76582811e0d520600f801101ad51fe4f98a69015e2d22a3ec6050419348601b803b00663482a3dc3211e1551e60578124a8ef12d42db54758c12082aa39d473016602b45034eb18da23ac2a39c9bf016229fa750c28d1d4151c602390229ed319448464ebd96aa06ea6bacebd1ed24f1c6ba546f84f609fc13e8eb51e9a4f1c6b7500f8b261b64807910e9e4b3c6479283211dd951b63cf946ba16606b2a34c1971fc93b668f885ac9d63476c0af87f1907e1fc417e4d4f9a9e3b641458eb0a8cf0bcc70e4f9b9d6635441458eda9e770c847254f0da03a19441a185729da33a9c17982891e2e1cfc78a4d899e1a3cec13d827f04fa3b447cd93c71b1142be85787029d2f08dc74b5465803605a27a7c57d02aa441a6facf4f1bea0bdc75a44418da21102a31c605041506de2c380b3036906b60d6854d036d51862c9866f0db21d12a2fc15123b143fe29290fea5d318dc974545d8af216b2a2dc04928b3024c0685457812e0342a2ac6b728a7136ca28c6b709161abaa27c0d51b0d5136025850aa897012c0278504a893174400785e102c21b7488c544787924f52a08c4b7282143363a590cd0e91511626494438cea1adaa20c6310d321ad2a1fc57b0b59125e0e8856f0a6e125aa1ec6bd2877180436e54398a7a162ca17d10f285e4462a1bc3a30b7550d62c8850aa86706940ef5431a232443c0a5942f809a0582a16c55f0ac20d1aa15c269054d50a626b86370851509e38491738dfe45cc3a9542594aa4c72a11c00901a1508621d8024a83f125424985370ade074a8ecc53f23b15076324843ca83714fc2145419808a012428240e9a80203a289fca550e95433638b90cd227d3fd62fc825881d303a40bed40103a2073c0be8ff4a82f45bc3b1541581d603c4012541380f201d401253c7808e4f1a818d03122bd504634d84330d6a123c31886350a6a4d8a350c75f0d421d82a07c1151b214ff631688470f9144960ea9124a44f4ff4913540d8ada11baa05c1a5039d5026237856d21f1501e1f680f3092150163688e94a7ab01f49ea540387463d5aa00c1a102f207329ffd3450785053e0d0814ea7fb19dc35b53fb84d20aaa9fcc5950cfa1d2a9fbc62d00e64fd63be8868a7e705542be91d3a3a62c6a858c6c321614fc601e80d0890b12742178484a7df19dc3a550c182b643029f6c26906814b060be92c0a7d703d40e753e58b1a4f929d6c36f075544961bd80f503a10dfe1bf85bb0a4a149c8924539a75a0bea1bfc5610abe0dfc29c837f0ebd4fa60aa8dd0a2e3166c8b853ab8b1a4eaa9f3c54109aa16fa220c44109e54ece1a693b2a7cb133c2de53e3815e161c0d953e18206073a8dbc3bd0d963e8a277d1b709dd4f7e21e857288a315fc1de8450a7bb1b3492650c18b02430241ec6cb107a13ca9edcfa51eb20bcc76a53d98f8a1e129ebc65d0e654f5631b84d708554f4e29385baa74f1b349d353d18cee0aba9e7d3cf27a64f4477753d384f60a1c6ac53d1850235929e7ceab1d4209f46a252258baa1b82881c0092449210602583f38c1208420c4c4dd07e620d441f8fed1082) (q (ReplayFast.packedGroup 6 0xd1c32ac655087958ee24f8fdeac733fe42b952bf86ca4afa413c58501c24ccc41488272c6f212481f56358d021d92396c6cb0e5958ce24f8482a66712a42179332ac63036c0528065027541f629e907cac5f4344397562d87ee1472b15c6e922b958a60a89420ac4f14f4a0c92b4ac4b1ba4ab056238f061de2b10c06d01c20f8c964818aa6df1bdc1c6936ea5bf1ba41b292de904f209c41690d10f7e464c2aa81baa00b1a6c26093b5200a16daaaac21b2aa958762cf961cac3f1bdc3ae561d885e038424f9565037614343b887b6ac370544361907cac331b0c74c56178776112ab0ac6370d6120f60ad883cac271bdc1c68762ac2309ec767560f89b2404ab06c1eb00aa187a205c2cf0735018e031802481e7102c31c40638302088403a80f307da018a936c42f104a210c286926cac1719cc30482a8ac13011cad853238b924c8ab03cebb1e960bc46fd5605976a42ac5ef56038b9e177c36e47298bbe176c1dc8728ac0312f408255ff862e0c3c37982eeabfb31bc61e82f1190d57ee18d83ae93eb013c4fa55f98dd24f12afbc06d19b157d60438cd8abe733741eb55f18dd21c4c1b39228abdf012c10752df8dfe21fc80890e725be47aa60ec0650c463072939c4bf24e557b602595b4abd7148488755e982960bba95ac53d20fa4ad4a1055e7882644dc1ed55e5a03a15caaf1c64b04ed57860f881f5054908a60fb82e704514a662089298abbf052c1a255dd86020b12aedc241058d5766302820eabaf1ba40b89248abab14942938312a31b05c48c655d38b96176436e55d182e21ba48c651e580b201fa396c7090e590de61bc91e4ab9f086cae6c30f062e05ec17755cb80924132ae4c17126991cb639692beab8f14842b955c58b4a407404b85730e4209daae1c21b0589570635e957eab7f1804301850aab7b168c2b955bb8d9a5612adcc065028127964f28888ab6f1274a2e55b58c0a0842ad9c09701a5155e41c8556ab63182410753bf8dd24efaad7c6010db556b63dc913323f156ae1ba8f7cab531ba4ab655a7898a4ae634f92b8ab4b168c1f29066ab4712a41f19564ab4309a4163559f9ef60e8c74a559d86364912959c62b0afe0ef4959559b8dd24922accc69f0929565e04d82ccab2b040401255938c164142858c6e92161564610d82c6ab1f07ec767558d84f638c2ac5c63720ad562631190568de31bc49b744798a4a11e2ac3c36724c14d96166936505954bae032905686e70dcc9755533897a54caac2d24f10a22124ac1d133235103b61f280ecab0303e416652c7894e0ef496385acaaff182436e557d86820c04163500b8b4a1c8c8058346aaf719743975579844e179282bc31b20ad55de2bc924eaaeb481c89a924eaae70c6c85e55718a4a149c85e556f86221c12ab6c171239955ae1ca90a10ff615548689192aad34f1428d889caacf150425d90d2aacb10bc07081bb0f76120a86ac36521aa557680890e72ab9558e169839aaac30d94850855521ad44a60ce83612251557e1778318913b15fc87743998dd20d941cc91290ff2155444e555d86ca42ec2aa91eaaab70d8c1cbc397273955661b081711f9253faaabcadf16f2038450055558d3a0e3416655538d9a1b445ed555184ee172c108554f876e139429d554daa92127454d554b8182031c01255498936129c5585547849e10440284f0f9d8a3cb47ba95031af51fc67b78f79089235ea20cc7f1083135ae6b584ed1a353bc6778828b04fa3c3a778cf3d050a3bc2aa2c5cb0ba618e2aa1c4c524e55506a31820b0c121d12a9fcd251a2e0a2468d553d8a56139c1778314aa773cbc79b84ed1bd954e602c803d010554de26985b8aa6b13742bf877091d723ac4778024aa671a7c98352b3a5661c12277c57f077a1b44277540b870e502aa98c3632a614f4e0e781d10ac24f4a861c6e906ca430a350c75f0d42149480755318dd215fc36590c2a78b056c9e2552f82fe0e2c0e8552d8a4616e2a54c4c30b72148c29384910ade072a9e1c57f2785407e146901ea8ff08d4a545473a8e651faa13c6e9284d430636a90c0aa2709f4a50548b807e01fa941c57725051cd63038734a8ef1634a3b5221812e522a100c17f244107a60f4820090ef00d443b501b83ee406aa10c53d2a250dfe0ec837e963f14fc58f539d8e260d8c85d51678b12459a890c15f27391bd624a849307da5082378c6f50de244843478760a0cf138c833552b89420f8c240448d8ae60274246507b885e41eaa94c1a50b4e1c742ca8572a93f10bca4f55278da21b344d2472d914243443964e998a7a162c8874ced816622f2228c8b111de239447080b108a11ca6394857299cb15c43a5486b99b633b44358e9904723392a92c3670eaa06f628d81bca59b0f8c07086e92599548e008801f019e035ca90c4d102d50ce619c8572aa3f547477e82891dd9547613d82831e51546e1ba83aaaa331c743a551798e3a15ca4c4c4b702d525ee4c4849d094e25ea4c4c989094225e20b5c3b5077205aa76fc3b5077216548bc4eaf9ac635dc13f8d5699db336c6768eaf045e3b7a8f8c57723e24daa91ed23d24d137160ad815511dd36fe6e282f31b7d545e4b183bd12cd10ee4ca8987077a26a2076c0ed08761242a8ac6810c461abaa89c58b0a0944e605680af15a942f610d8381062d1cd628083dc8e5f) (ReplayFast.packedGroup 6 0xf061e09296a4d74a141c2926b09b2404c0b880a921822a42935c0a915250e1658b8384a47709e41ac438581520e1454a5231a2ca2a5a1c2d53710a20e14268923b1092213487380a922ca2a5c38486e924621d4a91dd537109a404405483850af605c453d94ff033a227c1af81bb152e036c37b875f0abe15a42b8869d09a20b2c09f80cb2b891b960c8953724d6213a1c2ce6d250a59c418e807d0d9a15ec0548a8d249e55d4ab4884d10a205445488825109214fcb2e87050dfe29ec31186e70a2e1ba491d8a97151e0e14b1a86e4aceb157c87d56738d861422b2ec53f0af602a4927884f103a21348088171033a49740dd8a9701b643ec939855f027605045478505014a5972b38d2850d9a15ec0548a8d1516129c92793bd109e1ba48688a97232a59be8b28a7a8dfb228c42486fcacdb192c1a1566b8cb23abc142828b1dd9599e1ea84709f9305c47e481baacbf1b2c926483d8b0220f2b2ec3bb09323f7aabac57b2ae9596e2688142acb328d451183bd1455186630c90baacaf186c31c504ba09611c2b18c549036558be2679012ac4b161cb1256298aba3f52b12c0b3036558861b09122ac1f459456055b98ae243eaa96c58126cd4cf62688472a5eb062c06d95b8a4cf0f4c285518989a204fa8c2c1512775450eb17884ea2073ec421e50b9953a126c557507fa8320342802c3d1226e5064a2580508ebb401434d84c10aba157c24785350eb93a2606d80a5027d39e624d9142889b10bc97a844c906f481c882883698e30d9437481712aba31c442692671f8539ae2c0918899af18ac38240a9a30a02a466b817121aa30549c98ac099af1b348c28393015239b418e91e106be39ecb308171250a0d5c55f835d2a6e42e4134884d0aaa41fcae140a9a30a02a499e86df10aa39e473590d518262fcc51e86d102b601b46e78cd722064b5a054ce79230a02a486a8c009cf339ac8c28e79267a1b7c42a933d2cc21b342668e8902e2430451b8bed0946301c34f952c9cf346140548ad12c4139ae8c2960f1cd6435460990a9158139aeb0786cd2c4a133c36f83931cf239ac1ae8357063a19e40658143049a2682b12d1852c1e02a4b10d661155a4b545fd43118e0a0c44397561f8b021a52a96c58d096a54b4954561ba1da54daaf3c24d041155ee8318572a8930084a24521187a63a628c2d18524224594abd95e7224658168558a86abcf0e4cb02557ba42245941b09185176a2c5c543556b8bca199c21a82750cad499e2a6924ea423461405486cd23c2590c1af926722ca1bdcab5835f2af60d7c1c9875f24220d5c73c95578dbe15b42af931d07a6555a908c49909a212dc5059211175555ae8b280a9230a1b34b2191e106be499c1c9956b2af7597485c556b86be2e6c3af84c92ad61b7c1ab8e78aad715b42af911707924c74aabc60108dd54de2bd924ea80b1fdc3e4532d8af64ef2933d165174642e437b965ca30b47448c280a9275642ac5d2521182e258828f7c15b22e946168f0835f2309478636683950ffa212481f956b0a9a4282842c6a32c3d26061c9886091f71414842911881530e4c054886186ae39ea413c58524cd196e8d181b282ef0eecb144153837606ccb18818a815345944c085850d9a430c18f81770372209c92790b9109a213c42888590aaa1c343858e952022434442488030e5e55ec38286ff0736196432d86230a361bac0dd80a902a6478447d886104d2392a8f0d55709fb1a7c35741538c46041ca3f8e3702a6057626b86b682a72a8c10d862b14cd02a606d924f109e42cc21f8599036605740a980a5015e02a422384491d163a1427b84fd0c0e579c66c813b00a6230c4629296904f45944c085850d9a430c0bb91e1157e404c29e858b2c1e54dc4e784c11546209c55a51e1a50a26028c1ce5f19b208e47184e6181c210bc99681b2934309a4154498193022c5c4c08579249e21644019165240a2b024c0c177134239848e88980930748441cd49818b0e06442c5853d2026583ca9b84c11302260c1b28a3d181a02bc8f793329307064429e839521421fec3fe851b2166212437f961b036126064c1898102ea2fca730d1d121aa2b024d0cabd135626bc8b28175182905de4d081770dbe0e4c1ab86cd1cf126860bb89a117620d840ce839306ae2ae42c396572c8639bc73387fb05fe42cc8f08e6093470d7c3af49a182ee1b7c1c9835713421b2c73c49a182ee1b44b2190a9150d05deb2d940502ee15e492788591006268c4d08ab902ea0e54609835f23051c461c08e7e82ef1b7cb2c9405181e268c4d08ab92cbe05d62c381910dd20d9496f9625072a435c36386cf02ea05dc3fc87fb0ffa1c4487390b310921d640d881b30e06183c0ae9666acd313642df566781524a5ab32c0af25ee4f8ab31c17102aa06442c39108acc31ba41b2870921ad597e8e88c12a80b1b7ca02565d8e0e1d7ab2dc6df2cb31b3474a5657976259561b08394a55b12749565633885e58cab29c88b10060e52805d00b0ae559466b68cef021236b2b27c3812511492e37c924a8f77038421787baac9b0a4cad9564b8dee1d961c28764ac93180c1eb53d78b0a4f5ab23c5850d29591636686d1181d590e1b0819d2c6f0e5485096370ff9590626090eaac7f086c12c563d8a8212ec2db47bb83821eecb195007a00e1bfa805c7232016))) (q (ReplayFast.packedGroup 6 0x12940c19270ada717ec9918638ada3056c1e256cf801a002c196829104ee176417756cd87fa0f0ab65c2952b695b260af8d1ea3d7055c1fa512986c20674aac91eb2252404408d9270830720948088182ad8f0d94b5fc4a503822134b5f54a983ae52a2b62c34f21c529ae3798a6aaa73049ca9c4fb9a6ee3ee2408c49b102109960f68264ad871ad422e86ae886b10d432b56c1810e3422a92c19d21ce40443899524ad7f12942d856bd894a0702b5dc4ad0b614a0e33c84c908e91d660ad9282837b404487387570eb215540de55d9855657641524d4585163512599c9eb00da2ccab5cc5ff08cd499e1f9926704215ade1dc83b508ed08a617482289b571c243994d119a2204546d556b5a21a54dab59c27301454aae303846e8383209480880e1038206fc28c92aaad6305c40e056178bfa1ac2aa1c6592c2d12fe1c0954322a103b625f80ecad5b18ccb5656af808e5932b56c62f0bc95aae21b80a2a6ef13949bb512982e244a2b54c67908e95a9e1698120ad4b173c2ef86e0ad4719d4264846ead33139c37044b981f212e4b47c43309253f867f08732acf710cc25b8474acdf132435856398c6e1082348c4e30b4610cc25b949b0d2146e62d191b8ab37168c21984b729362d6c338866722a549e6256806d24f147268ec911702a24722acac46508b6123a07ec0fd2b29550e11382ccaa232024432418381c2060c28c8486a8d70dd49b85411894a15e42d6884d202220949b44691a93258e21e5c4b70866526c2d183e50d22454c33883cb16b5454e2f28ff922a54da6217932b81c24caa915c433096e4da28f4c1370d6d45a63a587490cde1b82888c3eb10f543661f28b58913b05c444e4e898b2a45a2734d46b11010c8e19188a089e70e0486c415382ae13ca031c06302e2054c0c88155240e1e743cf9011216613440dd80db027e02940d64385801e00840b04153870a45fc0a94c5781f2593a0a9c0631cd2315c0b8819102a60e1458b896f12d62f2c5f0858724ba2e3c0aa920707ea1e7c744835f216601d403c81af20c602cc7ec80ee8d431c5c3504e898b0e06443ce879f202242cc0dd9111035d39a60b8815318ae39a47448b312b362f82744cb1700c539a60a98063162e2f2c5e084d702aa05c4744920698af4594031815302e205549c9920717962e3c3cf85872455018e1c291e90b2a054c0b88e690b3e45fc33a8a9328222a5c374925d14f61c7403187f31521018e26888df11ba511c5458063151e12841f185b118ae1474428406389c613442d1843316b611d42b983d50186069c0315411a2fe2a4c26888df11ba50449738e8b151e18dca8851e982a647a454b86e9151a05c473483852d322a4cabb8851109244cc10d937b240e062c38186ff1522054403286230d86164c12c91190a1614fc81a51e9ad32054c5468a932aee21348088153070a59bc8f494fea5734eec4284fef81b64a223f9c57702b63fba191c7f3064549ce301904c9cd3054c18e967b070a296454b817122fe1ba45499249236a2a2c54884d71cd249cc54691d9222e0544361918ca4e705c40a9838522fe2a4cabb849d10a22a3c899818b00ca49ca93fce31045a38da913d0d72d1e0e528fdc04b02d146261de898c87ef032c98a4153870a45fcb3d83f702a646240c89160a31306441b2817102aa481c3ce879f202242cc0dd81b1035a036c2c380a523122ffa822c35127d91cd602687349cfb0a3472c488f8da2223a388c24f055d186643f86191111189e30583dc87ef59ec8fd838522fe489cb5183f70803435455f43f788021c441b2835f0c4605c473e884d10a240444129133031601941fb83ff2a86189c55a82692cfa411273ec5b12aee12642508aad156a10cc95c462784360964aa18ab507c612842d8884d2022209482280db2b8604ec0a08273008e134406b44018c4e39f4313931f0801189e1b28e8d080339b41299543156a0f8c25085b10c4e214455d8849102a4eec2c987050802054493f56a3acf60e148bf96a321aa42ac5db56a3acf631c48558a88a083410410956a18fee1f4ab4fc15122153f6e1c08fdaad3b1f3c157531f8dd248a4381854b263d48a63749228ac5b0d841b28a88aabb012c81145c78b8e20341e3454f82e2167c374955d06ca3f0c43f879d23d6153c381818b2c5a1ee2b4ad6950729054e3d088512266213c859884d202215f40c8817102a55a6e0389558ad3345fc1c2569786ca39fab4ac7f910021866873910d0c315a4e0fb81f306315a4609d814301b61264241568f8ff642cc8f1568d8cea134435950eda1da16c28bfc58f22fd489e91383850b1e3ffc8d690d5154605548548191240e2fb43cf90132166133c0d8858717cd5a2e361907cad131b5c535568784665392b3dd1ad0709489e913967aad0b2164b2ac8032ca95a0e0ad8abaad031a8c557544583ee07d41a05227870a135c736831d0c6e5114913567fa10a2ea2b3ec0db2b8559eeb3d90ab21aa2e6c8b28bf0acf72c5cb3b90d522ca2a8ab3cc71721f159de8558a7c96b303e45ac52318dd248c29a5c70f269559c633c82aeacbb168c219949929363fe42b9940720c558d61f1849b080549ae3018601221d0e16054926b070a2f7c9f2926b01520e145ef8bcd09b2404cab48bda9d13161c0c8879d0f3e404485981bb1d1206baae2d105240d) (q (ReplayFast.packedGroup 6 0x5d0e2518c4ca613161c057963aa3cf479c984570b8b2615ca8d1d1a30f5539860c880af093e3982b66c115073556f60ad83f4873305c41cc464f8c9e10f2265c0f528150f362b7856109960f34064847096bb165433e8b5ca8b7117ca2d55bb83ee07cc18754798bd25b329a9c6130c865c2a98cc19101c23f223ddc36502e21eea89cc591079211ba5abc0af26a63ed2283c507249d2b5e368931895ab290456a95bb15b52b56520839315a2494c0ed815515be274c87584990a7a1cac919964110262b4c56b8ad5227201b42178587102206341df879d0f3e1e8c412881d20021e6473c844f235e2d5ca3c40d9a03a192c06c8276ab775d0cadd80ef0b5207840aa857d0f424e4c3f9884d109e214442c851915b2209485991331006138c2c9910b035a06c40c6839b159e029408a818f0aa6019438e89d302865a4409d8ad7091256f2ba1cadd25034a04a9b574190a2146c424915cab7705542be95bb0afa1e849c9884f10a2146c85988491636494c5678adf26f61bfc56c973f8d86164c89855bbab762b72b9ec1550afa5612b9dc6cd23515ce604a80d0ae6f07dc0fa834aae6b139c1775003a00646bab99c6cd0da22c22b98cd2f02123322b97d0290179440e8818572a9c353847104e9d850a3a72a70ce39050234ba992c6d113b9449e0f981f5059141e6374917a9e9703dca4946fd8dd21bf4ac34a37946e37ea64acebb05e63d2a51bcc951ec928d601694e120f23eb2519c32d05dd285e2f8828d296527ae899916293bb28244e49165146d27265049727142e27241a78a3493934c944ee858f14662724b938a170f4205540b288511c0644cc9dd831b031a27ac11f8df293bb277451ad72f14692776b938a1714120db4374871d22621d2c36186010dfe1b8444486bd212e0d140d289c9224e2772b97d23f13915ca61bd83aaa70f05549c356c186a60e9a504d72f13ba2824b609727142e05c492e9729146d5b0651981712d82497451b56c1ae4e285c9298379146a1b7c992855f0d9a3dec18d83a327522cccb60572fae4e285c1bb972f146607642ac89c92e4e285c0b281551c064ea418d8b33010e330ab97ca0923222722b94d25327ba28d2992ca350dbe4c92513c1a5144d5c9eb939729235a28dab94c9c92e52213487389fb14660e4c9ce912314120d944ee81e721bd5ca6b9489fb249e28cab94c9fb146615f44e45727946a27ecb938a370e1246ec5195727946a5c9c8b28a08ae4f27ec9ee8a32840356e41004a2184360b224fdca2113f642ac4ee4a219412288451a9727146e27ecb3089dcae4f47445044fb987023df2510c9fb13ba48cc5109165146e153c0c889c8944f0e1c7ec49fb93f6282487891d7146d27ee4e491d1146e27ec91f8a3493f70e0c8e090df034a27242d083930e3a163c51387fd0f5a05940aa8c3b1c1606b41cd949d1fb203ec4fd8fb905161cfc70d52ab9f2a3b3c1418f0a944f212450b81dd03ce163cb9490f10dd2282437f871d0d8643e43a48a2706a25c9c4fd51cf899a19d42c7874b0e8e473c2b692aaae5b1c741a8874aa3a705548e9572ba1665892b94d223146d5c9e0b289c9016609e421f80d502aa34a2b92c58b226e4ad2b91c0c5019a0092b6bc17f2279517624e945d2dae213289ec1cd227a074aadfc2d90fca1db4a6a505d86de09da43cd05d10f1529eadf850b223211ac29f93148ad3139427385670ad2529a599cb3300e201ac51057218bfa0f72a71c63f29c55c7e22183fb07855c7623e84aeae370bc417a8e2eab9717f4ae557198cf211ca20bc4172e0d5c5e309822d10bd543ea878a189eab004c00580829d6f0a54a7e4df79bee375476682f51d6d37de7aa8df705e638227aac2f705e23d52b8ac10d1a5d5c4e72f8da1021634f2b88c013001601fab87c41f010d53e601794f900e55c36072878f0fb51f4e3e987dd2e1708640028262ae13516ca2c84228ec305fc3b093638ae2074a34dc69b22de4d8ab83c5fd0c715c1626a85410b6d57d6083806d2be94f861bd93e0a9531a7c35941cb8342072a9b4c10303ce54ba85fd0bf27853cee412901103224da2226c58720fa3a640a883bb089a06b2261c4c3295139fe73f8f3b1cc95c0e70182f11ea15c0611782391dc15bfe6e882f11cc95bf67678e0b05e23d5ab7dccff07fa3e12b7cc3e7084d5bde2fd86dcade7002cb7956d986de5b62b7ac5770af215f455356f381365762a7cd4f903d15bc631190aeaddf1f3c10785ff084d3af60c8857d1d793ffe0eb8ffeaddb0104b75c5ff041d5ba627484e302d15b9e1bd83aca58b1d0c96251b18b2651848d88744ada3014c014810900e5537e2f3861129bd523e2f481eb078620243e6500b8bee2024b684ecba3b6057c41f87b303591c8ea478eca87130e240d287230b4a402ab72c519080d565eacb8276a00b14fc80256e38ca609dab70c5b121d24e72b45c6cb25bd375e0a8968a9a8f0a4419696cf05de006caa84d21847652ca68bcd211bae345c01c8d469baf00c401a8dd6adbf374c17a8ec2a91f5b7ca4782871b055b7e14682891ac93b2e7658d45291d4ce630e9338adbb543435756db86a24feab6cc34d07494cae412901126555b5e2cd857925f51b8e0a481608a1b138c27386e288ff143423f8770a95303dca5481d70aba1584248853703955b5634f84b8a4e3) (ReplayFast.packedGroup 6 0x18b4a5f8216974f388472995931a5d18ee2f68e390c7638d23b3c1ed0122014c3b3463b8c7617b413f8e570bda0a1432c8ba71b8309e4bbb463b9b8217b4142827f1c7209e431d83fd1c66388471d8209204601046554e3b849a332271ac27f1c4138ce2f6827f1c9d18ee6e085ed050a09fc71c863b1c4208246974cc7846e331a31dc5ed1c7218ec017827f1c4233241268e4e8c7717b413f8e390c76184471e463b8bda09fc71c863b1c6638f231dc22b1c7617bc2f682171c8a219443488090efa0f0c21f822b0bda09fc71c8e211c6a18ec121810729de3322722c22b0bde18b271ece211c6a09047274e3b8bde5302719c22b198e17b4142827f1c72332413c8e211a5e367402097709b8317b413f8e50998f18441fe85ef298207aa5fac047100f09e481145ed9c7a5de472085ef0bda38e470f865904f25dac403824d049e331c5fa8e4520be2e9c71d9774900f39242f783f12046082c02580410bfe37046638e4520da201c8238e329c7721946e080471c7541b601c906caef338e470f9773809e09e493a4e3b90125df2719c2f51c760c040f58e328c4f1644a2645ed9c72387c32c827917ea2e9c023902304f238e470f865917ea2e9c02383f31c9217b4bb98cc70c4e119c2ff860b1c8a3904bbc977d805e0ff41e2947909d610fcbbdc1690036426a313c2791c72387c32c8bf5174e011cbb98cc71b82417c72090350c4e11a4933505f84f238e470f865917ea2e9c02383f31c9217b482f9779901a21a4bba8e3caeef17fc8285775845609041278e331c8a18441fe862ca0bf00ac13c8e391c3e19645fa8ba7008e0fcc72485ed20da0ff482f8e44aee738e470f976f049a38f2bb8c12726355dbe13c976d8082408a71cc289050638e202dc05b00fd530e118861100ae530abb5c2790c124144b18cbf5174d53960219340a6570cbc84e4a1f888a045c50f4e5b8162277271fc2792656559c31d8e3f1a5a181472d8467009e0104a72827d1b82390466381152c62392427689dd289a1d0cbb480b30d9a28aabb4c6cd139958c63029766a9cb559c69e4d2da9ca34b413d8d2aa9cb0a1c13e8e1e9c7f34cc13e8e3e9cb709e4ada932a8c77559c99582791c7234bc1408e212c6218ec02795b48c7709e472882811c4218143a1867f2ba6191472d863b1cba394c1408e211ca209e430284671b861d0c018808f2b6a010466485f30c0a119c6e1946306b608ac18f82670fb21db481394e520da38d41fe82451cad58c669782811c42181472882792c625d9e39f86dd2ec7176433f563184f218142338dc32b6a3974a26804f1ca613b44ee80ad01622a9aab3c27901a94ce61f88080a65709e45fa80d5174d484e1988ff78d7e0bba5facbf505160a1471c4bf59c8e09f472c4ba79a5e34e413f8d2c8f2b264c556412181c2064405682d302421e4c3ca932b216658c25b3c6772e592c56112933893271dac580976318020e4c0aa9207226621443d08bff0b1e42a45fd853d2431264636194308ed70e4c4c88993155a2c545ff92130afa1e844278b6721662fd47fb8507035a06c45d3816f02e600a40ca876a97eb05545564ba787262c545ff8aad0f422d9c5168851109e42cc42688250afa3fdc28393bb221606c428c83ff174e154c8e080db01ee120c5fa4b15aec6300458a91f714592c5658a8b73155a260e0aa82d3015a260c0d64b15aec630045138ba717ce2c545164be783ae5d6a58acaad032e5d8c6008155162a0e6c9198be700da06348d591072e9e1e743cf8bfb0a9220948599641035a2fd40858c4c962b2ab40aa87f90ff61ff441290b322664eec0d6910b162a06343118109022e152428c806500da2f9c241956717e95b96b729162aecb2d847e55763955a5a7e2c4969f02aa42cc86891e323255a7e3cf88810d9a40fc58a529da0421422909c17f155a15f42d78be7253a2f3c55687a110b2200c1cd823f10a2484c5fd853f179e2ab43d088591006214442485a9072a0e6c1af823f27761c140a886c3227a158488c529d955a4a743d04b6790a244cc40a88490b52041c0f3969f17f62d9c5f3806d095a458c0b8903f1602479c1c58558ad3f2144899884f216616a455681e72366055c5d3920721be2c025b3c10710a221242d48aad03ce2d9c36191d5a07e4e4a5b3c53f10a244ccb4f8b0123aa481c2c98b66ad3f15f429f884f21660e2c86f8559174e5a7c88c576183ae437a8eac19123aa3002adec361033a56f20dec3650379433e2be8197015a3b627e1c5110a1e3f0a25dc54109764df49834fdd91421edc3898fdd219d5d7e2fb83c5268b4d140f45753aea64f0aa26c04f28995d761a993ee88ef033423b575b81ea54ba7f5c58302ae0d847f5448787c6128c2435759894a5b82900c6cb0dd24802babc5950cfa5cb2906c15724195d560f08062a4130d9490444cb83aa132aba9c835104a39e2ba8c1d507494f5eb12855527ad054e2c18152ae9f0554ba781ad0f5a42cc89987fb031a046c1cd574f8232045c8eec39b23ba0632ba6c8811112222c859909710065b32ba5c3bb08055b360aa81ad2d9a0632ba4c15528da06329a7c681283d3cee0578f3b0f264d3a5abc19127c512ce01e8081002603420d7c58302ae06ba0c9c81d216615f45ab84b3237e17b41e28193032a001aba3c0650a7e108aba2c1d922a9))))) (q (q (q (ReplayFast.packedGroup 6 0x2da615b83a696cb18fca894b538f524f8a5a6c10b19552d2e6b18d4304f6355a5a3c3e3077a10bcb1a921b09052b560cb83bd015e28060ab8fc493ff1c4c95090ba93cb48a479c82351dd127260fa81f301ea0dec162493f822a06b23b5ccf725e2380a0ddd7892e8901be1e7806f0375145e0aa91dc837746b453c858f0b4224fc0dd8be71402272438e949d238206945bc80db13ca1dac28b8b7f13f74b84368851b242d145eba784e30ae610b44fd879d104a120c28c851707c647245b549fb82aa5d3c4fb96cd030e1fe428c933e93ef1ea43d68825226646f424149e5ae9a5d3c0aa9569015e2dfc22681ad0d86560c3d649c994f20e4c5008b5324662dac03691ab16fe14f4409879501aa02bc4a0c3551b0d06ee8d68a7915be064449f91ad0b1e05c40aa90a923be481c5bf879d0f3e14f480890b3037606c40d685870216264c50084cf0b6d24fe8d680ef127e2b7c0b88191128206140ed853d1402055482f494195a2487a49fd74503b243cc29e818f23422dfa037c06f079d1236897913700fd01be03780ef06ea279491986e90b1e123410d831b1cda0c3c0c28ad50a7a50c4361815523191236077858f24ae14540778751010e27dc66c893f030a2b545b98b6c80df01bc4f2923321e212341c083930dd239240aa81651c1a0d949708ad8891b2b3c4a08b4680df2794374858f07162f9c4ff89c901de01bc878821b13e61c74a4e91c1034a03ec970848d13f5272637497450a7a4b844e449ffa46627fc07781d916c657d45a4c31b1cd927fe5f3838b13ca48cc374858f072601bc10d89ff0e3a52748e081a501f62d24970848d16c92d2606d858f0b4201b45a48b4b07c62d340aa8165031a30ec3ce8573104a43d25a6c58f09192d2e970848d16e92d2624c84a321d64b845ba49ffa1e21ba45a389ff094612a45a58b4915bb040c5af49ff968e01b456e862327062d2c1f18b690dfe1b0c5a6818d0f46400420183bb1d3227fc2669442969b05440ab907d16992da644388892002425c201818d077605440ab942116992b760368703110e222480090972dc927969198add17ce26f45b480ef14da01b41c586e90b1e43c4534871d293a47040d280fb01fe2dc418e821b091a29cc71d89e522f52dc667b893f25e20204ab88e03226e38ea5b4ca6d03b22b44afa8e3b02ca0c6c6e34b519986380c18d808695bb29040b8923314da1ba4ab6924914d2145486a938901dd250e0aa8942891b138c29e85a10ae6204c2468655058d29de03690be93ff03545a38b4928e646945a649438dd2489a4a0c1910a9d24fe0438cf6879f4dbc5c2806717021ba449f8b512ada2b741e780ef06ee07642ac817f039a063c5b18a7706b646847338b7d063614f42028514927f0f3c077806717024dbc5c286e929de0db456e817124862df429e858b127e481c8c6879f0d8642cc4a0943714ee50c41878191043606c428a858724922dc488b8b689283019c5c0936f170a1ba41e780ef29de2b740b8924316fa162c29e893f231a1b0c8879119009a49d4a1893c8927f055453b43cfa6de2e1437483cf15ba24f60b895608f97054490343cf87260d743e58b51238203fc0338b8121be075c4ff8a77034a0e0c0bf839326de2e143748943127e5d3483c8f670e061bfc5be831d0c461b0c29e858b221e446410d9431009a0c641a286f91ff20f3c305808104b11f2e9b790f11709019e033979115b9064e0aa87ca80cf16a4bcc8b5107060694b6b979916a2437c53b87a110a22124427857d128224f41c981d5030a27fc275939302aa05cc81f85070d8601b40338b69222e2dc42558192af33464453b5797a6fe56e61c7817f2b7244f2bcac6f305d20c4abc9c0af1f663f8c0d6579182e24e4c53b578f81b6470279dc49f1e752d8e5a28ad116ca4eacab48b62aef70114bbd578d8ac243cabc5c1651ba15e262939124a18f160c863920caf0f056c9035785872606123ddc3e30f755e0e07084a307c605c4964d2c922c55e06a2583f2a56b003c1c292b4aeff008c008816125693efe7df834a92631654498577d86de0eb2bbcc37507594d7635b935d0d69437686e82caa5e300fc978577581263eaabb8ca6d077a29ba882d1b3220a457aa3cc02f28f15dae42685acae1b42cc9f14811877a204285fc15b217d564e5a2916d0b1606128f5c19123d51a462c88690a7e70d3c9d65319803e008c0d59376a60f12f49834cdf8baa18e2220c15f0881336ea3194750e8d0f4629f910f22320f4466f44418b06110256ac393030a076456a4b6d95a2076c29e90eb0dd206440b8851502aa061c3cf87752166222c66d89f3102601ac98c91bf16d9336e56881db010e14f4271858f0b42145438e91312a821b0c3808cdb2c82394e184830b16292dce0b8818b0f3a1e7c80890b3262e42a49f98b1b16fe2e0c2c38ad10a7a2dcc0ed94771ca5530603594c0a9df076486f54c1833a3f2290ad475289a408a866c5871cc1417e903879d0f3e4044859934d237e2de4a3b8b729ca72dac53c8a0116f201b498c43f583220fd2724cad1242a43aa722c5930e2e433271ec4d321d538ee0ad815514e538e60aa8e358b0e441a5b6c4c116d90cae194832b20ed2e9e22f92988c7717f498a4267812211f4b8682668bdb18ec2f6828504fe38e413c8ba69c670c2c29d42178c22) (q (ReplayFast.packedGroup 6 0x137c4c6800709a254844d888f309aa2244873939d136a0ed42c483b908620294b3a847089ab162438783b507724a4439986cb0cb240ac4cf4431832e196a01cc4d101965c62003c16701ba22fc45683b100da556448b80390ff21ff400390e7102a036c9ce91af136a55544934039872a0d8c26a400780da128c1f187f90ffa209442488152266120c2019163031a10c40b9816f207e216c01c800689bf059c06e84df124e13844148629909244cc91c44e1893610bc1f18e7909061a0406d90f1136a5a6c270891689bf126c21783e30b3623cc0cb858709be245c314848301b655544da87130ee118a6b2a882c89bf43c426ad5b91369056691189b081bf01fc21140dd89aa037c0b380dd12de137c0ac8976833f132433c913882b31ba438988b9094a248445583b5076200441db801900fe01ac2d8884d10a2439c424881522661d4c37f8703235e47e40c686850d06188c31489610a2205cc0b78d03084e132429f896312ce51743628159033e4a5a26fc0dd12de059c26a88b9094a34142d380df12420edc7ee85ad10a2212440a91af12c24d640b6851b0dee488c833897316ee259a06ec0dd063e237c26f91dd12e5037626a88b902ce25dc38988df032e137c4b9923301b9341626a88b901be24840b3890701c2530226ac0df21ee25bc5f3890702e2237c682896109aa48cc875897322ce259a682c9210022175c2e7801907e218ac0388639010a341287bc0df1242059c87b92271fba47f2913c4a1093a25844b1952112e64934b2f86c3222e259a8fec9770dd21c4c2d6884d10a2439c42487530d0216bc38189610c4647f287bc16721ee432c48350f7a44e258426b922312c20ed41db89730af6597c4b3853f0846019492690f70a0d489e250922312e6433e2bd9064a1971cc403140df81be22e40b390cf2195482e0eb962ea37f13640eb9012a19f0ed49ea896117ce25bc25085b1109a439c07a838b0436555416689770d021c4c96c50cb920e05c492e936f12ed30b6a1088411d311cc62d481e089c30e3c3b044df8e1e0ed40cb85892226259ca108e9902a21b0c865881687831cc4868920a81bf059c9b789770dd21c4c2cd88df032e037c4b784a50afa16b48679293109a213c42880ef06be209487388490ea6086c340847f059a036c241842f12c619e41dfc6af0c461c0a06fc8df032e1c4c90f80dd92c20f8c46f81071156166c1da83b10022007c825896301a210bc24f80af0b0e489ca108151237e1ea4412926d1086120c342868309be138461680dd01be0efc1e0522792c6161c217859b12ce545c26e93312611362e1da90eb2a2e362a90fc3b5076e15042699638a0970ed400883b9003e16344098fcf099a14f4825846f0cf2033a90dc19d02e255928eec5a5231b1c5c2c790fda4464c62832d43f109e43448ca4fdd8afa237a7e1c38f213e05fc9b14df580da26126bbc19d2b91325625088ba907b20f46fa82f32dbd26767e2891693370df41d34999822a52d24cbcc951ec925962b887448f6f10bc0ce859b0afe54d44a887b7262e231a4a8c1712c3924364b181db1179239e0368cba906f548c76f47ab885e23923b8c3631fba3f0c3b84089811240444268feb0f551ec688687b123661eae7db88f282cf239c41b890d02ce26743d5922313351eae4cc8d770f5625441da881725aa1eb44cb884922664be474c4837933225944cd88e71aee20da4b2c1b902ce26744cc85a10b1e1c5c98c87aba0ca059e4cc81670f3a1eac48692071aee239a3d5c7ab133626642c791a512a2059c3d4887f076a1ba437f86c31d3246320b3c9990f56266c2c7816712ca439c87e890d234a4e744a851a58e3a249287ed01102ce25940b883652676239a3d5c7ab132e43f49ba8896a1fb1eac4cb85810d96429a3d5c3b513323a6436188e70f561ba487e4999a34a26740b389651332239c3d09209109a243487391dd162625428eec167273a25928d2c1672b7226648d2890ca37b078405451a582e24e4c473518d932e46cc47350f5899a05aa85fc4cd0b1a19e423750bb96ee1b2c9a58880a0cb45944ce49258b4e06949bb4167924a266c0b3858f0b2626644739295132d059e0b389251336494c4ce8e0113321ba41da80110046239c0b081550afa4b84ac2927d132d38061a7871d076a00442ef80230b9e1d240b094210dc12496473892525022662492c8e70e56059c00880231aee580c0b086cd250a3804704890d0746437a0b3c951076a00440118167132e24947e08998924b177c2e789250dba494c4ce86c30dd21bfc444910d0f42239a492c3b50022008c4928ec38b2624de0b0850a924b0ed474c899927ba266a41ecdf51c020bc4761416792a2008c2ef82ef02ce266c387883c82cf13acb5286d10022008c2e790650636249410781671bee056c1a98ddb03f624da832c4eb2d4a1b44008802311ce05a40af8e00a0bf0944b764fc583aa5d6a7e0c1612841371e2d3817f2a9d35de1da815102ae50844cb4b57a1662d5a6abcd431aae0a0c6bb4ce58ac23392346c71d1b8d1a2e34585c50d1938ee2be923c9c1b57140d64dc7a3161d2a6b1c593221d2e162c685b6970304dc06a4b7f816602b45164b7dae56213a5bcc67320c92dd62c785b696e71fdc3ee4b718f42055495d4b6d8d7a4094ae680231f812dae148832d2aa1) (ReplayFast.packedGroup 6 0x5842824159800e0ed400883b9003205642ba85790af6155c47288f711623b7cb51952311c202041a9865a82b3001c0b38733116212942d6884d202235dc465837b0e5222c425285ad109a40446bb88cb02b2214489988151092439c412831f0022006437487530d021d5406d8763058e086c03f88cf26b201ac8d785191a06238424184c90f551d8e18f85db003e09dc83288f70cee5bc4357475582fe0ed400885db0046007c00c82cb059a074c13b821b0ac215c4467975d00d623dc0c6932d16ee0544361850b11d51cce7e288cb113e1ca69bf88fc8aaf15e42bd88e52a4223da278d0cd117d0566389870f11fa494c47b40dd800e059c00885df0046173c06e815903b64f9c9f2925709b245fc56885750b7e1b6c0b185270aae23944c5939509e1155e2ab9125121d155e217859b09ba175c4c288e10e1e461c0cb85568baf0ed424d83bd1f3a383c365815711ed056606f801100320204825801f01a2037400381590bae076446588b312122b54bbf890e8baf004400c8081076a008c00f8ad102c6175c47088eb11620ef40368cce8baf175c4ee90c912f9175e1da81571b9634541de80af117505664858979117a0764afb40dd800e168418f81670372067406e81db01be412cbbf85d7263215d42c7872902e20674342873302b22382399c19d2226398446045d78e0e4dfc2eb472991ca263c889898a8baf175c3db868591de27744be806d1e75175e472911b13290566ad188b081bb0374008802315a2058c5a293ab03720c7c0b383b5003e00640ac810501024ee445888bd117628241de85a582ae372a0acc0dd000e2d14008801909b2050c5a4808481bb0044011800715a2058c5a293ab063e177c00f85d70b9e520406884d922fe1b6c06e82a3053a1adc1778639063620f206ec0070022175c2e780192bf60eac31c80850d6a0b0c0a040898d962612003c00701ba059c0ac85a50a7e02243d0884f216615f48f985a9215646cc48795b9135102262d480110046007c00c88eb0aee02243d891f31196226447e922326ce23da2d2c5a90b4a1a1437b8dc703c2232c894806311611a161da83b711fa1ca41b1931f09ae224a2d2c3b5032e1e842be884f10a247cc85988490362054434290ab0b4a371c37386f70dfe59cc4d445a5876a247448796750a0905661da83b70e661d542d286f70ec6135c0ac854122da553c6e384230b1605b403291052ab2243a0acc7550dee065c0ac47638e661d5437b819701be05663b1853f133e3fac8898159122d1d8e6e390ab122d037e1da8011076e00642a0921f09a6037a3aac3b500220edc00c87630a82487c269875501bd1d8e87889b48eab135c1da83b70a82108c03290f1235655644d4891d0b163ffa399c3b500220edc00c88f30a82487c269842300fe42ac46581d72cd11ca6458975911f91a161da83b72366055c8d587ad2776019469144e18b12205c3d9889b0d2910ee8c4899e872f0ed400880231f81019e76d8d9705023c52003c0dd02ce001c033839708760f8c008801f003222c482584a301a2239421784e111fa4e74452882b0906036c040965100da042c65944e1a096168418f918d11ca5dfc270465b80da33fa270c8f7076a177c2e788ef0db646da26ac3b521d63e7c1de88ee88770c7c1da85df0b9e136421d90eb11de135447b86db0d963e947d1961f07f255ba26ac5a10cb510ee21d88fd273a229c3de84d511ee47dc98b88ca89ab4e7445090d1076a0044011801f003254c42c290a72c3223aa21dc5a1063e00442728023003e006447288fd0b1a43d41b1872911ee48040d5920b11d50e5e21d868509b243ac27090f5072e43c426a89a88d0b168418f84e10cb747dc2c787172631138626c90eb09c2196c4c5858d228242ac487465b832e3fac88984f1931e246c0eb93e489c3126c87584d521563a2c0eb890e89ab161c1de84f088774dbc8258397209610ec87888c68877161c0cb83b527c61ea43d790e710424e74984843b28420544218c06d220d0e5e8788994871b10bc24d85872c4a02cc97b4067800e03740b383b5077223840cb806711760e344c38363273a0e5c45082d3216624cc9f190bf12f10e3647080671176065c2cd8011003e412c4bc80d1085e161c9f180af1cc21ea4484838d244626121c6c70f185e210a033c19709b243ac4be91131fd626148fb8908800f037400388e112fe019cb10890880cf25fc2be91f3130e488c9ee8984800f03740b3800700ce56dc4268851104a2124899949f1cf2036c340838d032e10c426a912306be0b3410d923912511356adb884d104a39e434086f722460d7c3b14431ab6e2134873871306c61d54287945c871b001c033816701ba56dc42690e7273a4dbc47e406782ce001c25080dd0862019c45e96bb10a220548d7892301ba5b843ca801f00320e3487d95550ae25b5c082406782ce03740038431094213540cb857d0b62213c85990d1221606cc0a880a51dbe13840568edf2dc2196c03389b70cf243ec2af96b68cb715f4387965f0e661964b5b855f0b2243ec4d444e1876a2304926965f0d8650d44ee44d582ce037426a800689bf3c2c79c827f1f291356250831f2dc223f42d293dd11ee165438b90fc8863128418f83b508625484268803906b23e32218c431219e263a218c8e52dc246b44c9400781ba))) (q (ReplayFast.packedGroup 6 0x5ac0ba87b1031e48cc87a84d921d606fc1d883650a9e47ac4be43b18f2a261c4d4817124bd06fe0b591d1000d05d691990f511ca238424d81751162136426a41758f62063c0709333105a1efc0df916506ca23f20b5c0df02ce05ac0ba8c71162e23f20bac9b506ca22b41d888f30322175c0df80e1117e54840ba898c8baf0d94856418389ae18e20b5d165000f001c2eb89590306252c06f88db02d61264875895525aa47ac4ad835f06ca46744af416b800e175c4ac818301be1ccc06f8183037207740b547338372004401184d91c9225540b187328baf060c06f81b92196060c06f85a90372078c0b5418381be06e40038167003e00642eb89590f6e041445b88db01c212940c8857d030650442d68681129e213442896bd102a0d7c6de84c9059a253410d91af123d1ede00385d712b2037c0b388db0f6e253425088b3a4d21eae3d5884e8f6f05c426b87b7093a253ca90895b2aea459c0a891d912a91ede2be83b5076e40c42d5974712a9175e00381670022177c01185cf112625343db81db035e4f948bf84d912aa253c36d81630bad1ede44980df0372001c0b3801f003204144a688b701c2004400c808111cd05ae06f81b9000e059c00f8019020a22dc0acc0e11b41037e00380df11b605644ac88b3072e25540ab80110046058c0b583b51ba2384c0eb904b24661eda459c0df000e256c00380df02d605644ac88b312be48fc46d48b391b6488c4ad92d5121e255206fc15901be05ac1dc84e5120654a4459898d2ad2267a481c0df02b223cc4d8890325aa267a491c83f1fda1dd448ec8812351240e0b5926302d6037c0ac89b111e600440118019117e580c0b0890302aa1b344bf808100da330206fc16b034a1ec4a7790df03ae037c487c53d1201037e0b3904b01be243c460c8c111ee26944c789851bea127c1f183bd218d243e00880190102008c0b185df0b9e1b6c008801f01a2243c4b3972711de262c4be891b815e01b4659490f8d96056c70e46fb80220064040801f01a2258c46f88b9219225820acc16b02b2059c37d8007121e253446d857d0b5e247c18d894d0942236c9348851102a004400c8fc5043622dc040825b00da188c8a2490f82ce1bec86f81d512460044011891b02c616a41dc85df09ca173c370891d2a52289c4874923894a3252490d13b0ea5247648d87f311de4a044d2491ba1be07540d286fb0b520ed400880231166580c0b0850b0abe16449d9897b121f136c2e780110422232e7d28e1705ee3b5237dc6fb034a4fac465490b93161b2c4c748cb91961bec1b8839300220ee4272801f1206549ca94834f01a2436c5138185264a361c05880ad11c92426252849d1179232e37d88cb120722cc29f8901876a004401181612c061422465c7f32e7a23ba37dc0070df62402463c15711291bee00386fb000e1b444aa48ab86ee0e9a37dc6c3076a14fc88b8509221e236c4a781510ac243cc0ea9793116d05660b5800702ce0ed41db88ab0df6231c03288cb249e214448186c302b2255429f84270a12188c8c241599156001c465924f10a244cc42790b311b6457c0b688db0b520e2c89e818f02b1240e00389019196493c42888490b4e0edc37f903f0dce05fc8338955242e236a465c57d11b5231e46d83b50afa1e84283885102a2055c424913312aa062c29f9673207d1bee4a688cb11b612842d888511092475446d857d094216c44278fed118e0ff49068955076a004401186c3126e1bec2be84a10b62213c7f683fd241a255442888490b2645744ad48cb91b612842d8885102aa4eea463c4a1253d22ce2c991a4915706942d483872dad0226044897c82d722ac48b8167000e240c0b5891b2502232a0b5c9171166126424e816b121522ce4599165123922ce0088023119622cc484865b121e058c0ab8e171ba2135c0ef48b3922e232c2be83b50b5e2404459938903c23a141fe81550a0d22ce2be86e9215d22ae00389031156246c45983972d4922ce3d8818f11960ed474c91a1121d22ae1da801100463f0448792d5119522862c692572095224e2a083b500220edc00c8b45243e134c21181db00fd205e24f849b11751ede4a683bd129d1ec62d083b909ca163c8bc47aba166064a3cdc6a71b22042c7a0477190b21e6c08f476383ce502a3aac34d27f51cce0ab8e16880f498c0f041838afa12940c1976a835f076c56841598afa44b206ec6cb133d001e06e815911e6001c0b383b500220ee400f80190e6622fc0d7898d0eaa033c20389b10b2a5a8c1a9808112fe01b44798011004605840aa8cbc880f19e43aa80a5117e065c1da8011077200648899373133e1eb42c8819f102a11bc040897f235e12641f1806d124e56242034755917e065c1da80110772006476f89b12226267c2c884712d6e132433c808112fe24ec03680ad196506be0ac80dd0e6622fc4798197000e059c2cd8011003e10fc2178587015e127c06887550ec626c4929865b136a267c38984dd251e06ba3b1c49f015e161c21781970b361c3c9b996650f521eb432c926d108644cc34085110d5e47e431b89268eab22fc00880190102136c4bf806d19611cce06e8159000e1ccc4d88fc5122e2c649bf89b48e67001c06e8159133a056406e800724a626d488d88f282b346440ac47298c721aba32dc53f0aaf164c1da80110046) (q (ReplayFast.packedGroup 6 0x144c23f4989805e523a4c3c0372015261604996f2902f00ec40b473183721cc24bfc03b2ebd25f629e972492f717bcb8f495f851235124adc2871a4125562bc92c691cf13a44734265850a0992449c5f71125253e13f94e2929b5b3c5b5494b8256516a49ac2532e1d17ce2f9906c92671ae4b7b49298b1e4ed245ac725116902a639580a8923f0a64b364655854251f2050c0a10ca9243e4c48006897f449c25f490da24e4d92485c3812af9242612995469207164493348ef8b525532473c52d2a7923062bf914a84cb18fc13248bd819659c245bc07d285122d6379968889e71be427948b38b1e4fba456c58b2c4d22860258160912700ec1e344878ea645ac243487d844e0c5a437c03d263520de3928a6a905b00f404b9508904751d494e48178bee4ffc0f447b780920f7c235941b26811ec62f88fac817302e49ec8a16817300cc223810d01710536197814d20491936995864c8eb30a241458d2a8e670bc417a8edc8d0b4d0c7a4465b9d820a2c6a145ab8b2a0d6a2d2c64b211113c6a338ddc82eb07d4005801f013605f20b5c20b2046172c005827681bf037c1bd816b0136500413b85d914660dec0ba831b061d113e28d89ea887717c4a5b438d86360eb20e7d5450d5d05d606f816b013609dc32585d30b960deca0080ff2a0e0aec07a86b30d5e18e420e841109920354105805082d70dec06f85a7039e15842b585711e1a0b320b3c76d0425037e06f82bb2a5d05660bf95fe81bf0a64148829704f238dc1bd940102ce38c41c9822d02b20bc417b822d06f650041c98e6501be539c74841679b86388417882f71c9a037c72e41599a2a3734090d06b142d037e86f9024800f001c0b580df02ce04840ac81910f42213480881b90e62018c05495c9117105ae06f8121000e05640c8816b02ea05c44878ccb134905d606f9285000d05ae0dc91bd12dd056606f8121000e05640b89285272626c206ec0dd136105662ef81210b9e1b7444980df000e04840b383b51d320044011816302b202244be815721ca373c0ed88ba82b30ed474c815902d62284485416b872605ac4508011076a3a64011816302ae43944868dce82d70ed474c88a1131505661da8e9902b205ac94289a482d700441da8e990046058c1de81571c21056621f80110046058c1da81590d960ef446081db0b49056624d868503b61364745400782420ed447b800711e6056436186cb1d3223ba0acc16b02b223840908175000e23cc47283b50022177c011801f0b9e00641c681db0dba3a6474183bd11d50e360ba88e502ce0564470849b07c6037c0b888b101c24b220acc16b000e224c479400782ce05ac0ba88e5024223dcadb8851109212742c2800701be0ed40088023076e007c00c817102b20e3447084d70b560194211842b0a7e113a0acc5a901be06e40b3801f0032041445881df02b105d609088f702ea23cc06f953710a244cc424817102ce0ed40088023003e006421d849909422384aba818b02a201948ec842b089f23ac31186cb0e0910ee090816b11ee05d447980df000e10ec36186cb11de445c1c688e0887704840b5817511e6037c003838d11c2177c2e7843b0dba445a21dc0110046007c00c875911d50e3647b953710a244cc2bd85af119e0c6cab889011b8a481a0bac8a102d7237c09080df11ee05acb3088fc82d7001c0b591d111e505ae090800701be237c47b9537109a439c95f916511f90486003812102ea05ac46f845111a505ae0ba816b0242001c38e80df02ce0e3421d834f09e2113c49d44f1800e059c06f812102d605d41c6843b2a4222cc24e893508a30d3c38e844f8cee33949d9443baa4200442e7896f01de258c1a88677085e1274adb884d104a10ec134942b070259f4107443b90fa3af21c6c0df032205d40b58121000e059c1c6843b2eae03ba1c6c0df032205d400381670022007c1a796c501a2113c2289411071a24d2228c34f071a22d2227c011003e001cb6280d1069e05d40b5893b071b19dc9fd417582d6048400380df0372059c00f801904f205d4082838d106e113c278898c889f1ccc0c8857d12123b6221dc96f12c6504445c438d871a237cb6288e4871b05d413c8011003e10fc06988b101c202c4689417584f205d41c688df0022173c1a7925311e623f4adb86e910a2212489982110dfe414c903438daa4223920bad52102ea2c5c4c641bf8f56493a0bac191016605d432d844f0022008c0b182792a4625bc4cf834f2d9105d60ba849d093625fa0bac0b3032254840ba81bf0b260e34227899f08762802227cb7d2b6d0e36059897f23e225f20dfc34f0166161c217871d0e96196422788230f6658920bac19112de05547da416b8242001c39581670b1e43d491985d700de548c0b5925709b2237c4b189610166126c6c5416b81be06e439580070bae01bc91990f50e3a163c0908167003e0064082816b11be23941a79131102e1d2c1cb86c30cb211420b5c5d72a461cac03790f50e6605ac0708d1282d7163c70088b88243001c38e872b01be06e40b38011003e00641c9816b0b1e1ec487a9233031e05d40df810501a2135424c85d700de1ccc09088bd117610bcb12838d07c61ea432c88250e961d14240833307e61a04b278d5710de17b2399c0ad19d9175e2c78b6689ab163c1d8c1dd0b7906fe0b380df000e) (ReplayFast.packedGroup 6 0x6c00680ce95bf43dc56f50fb8166383287bcb17170543a677a82811ad93c967a3828d1ad93c3e2c981649def002ca3244398c9a10e26bac0972135323e6a88eb304fa3a9a326c3a3069e0d4c6478ec51e5a324413d8d751e021d0c39d80d8887310e41d183530a2a193476c8ec51e5a0bcc11c8f5119ee052c6e9c03f02c119361a9843907460e7c1a787410e723cb476a90810a2a323c7628c911d0608e47b58cf7203a00fc371857288730e8c1cf834f06a63bdc3a087391e4a374c28a8c8f1d8a3cb46488f0f045a5c0c11c85fb1dca07dc0a686bd204a43a467b861b26ee005400d800d203a1794a5d864d087253d26e9cef70e7e0e8c6e94c77851631da874cd7721ed3c9677b873f0e721d041a7835307463b146e985152e06323c7968c91047240947d88cf7001a04cc0674ef787463afa32dcef70cb63aa277fc28b1d813bde17b8deb050e54fa75fcf7b1bc3380c17b8ec48b97172c2e6925904ed374e7968d759ef20a247624d478c124142519cf2d1e0209ec13f827d1d8a3de49e38d7a8a67091460b43d3a4a60e8c1cf834f06a62a2487d853307a63c9453c83a3073e28cc13d827f28de09f41908d7494670e7c1d1830f1dfe3bdc17a82f31bc23a7c10d955c8ee3086cbb643d38a66494c1a98a7907461dc41e9814b02c201144c743d3a4a60e8c1a98a7921f614cc3b883d3146623f447c85930a16446429f898f294e4c5422f87450d661adc30a8a5487a71dc429990fb24a60d4c53c83a3069e1734af482ef003600346a38abb0b26142c1e980d7131d351e1a785cd2bd2374a519cabb0da23dea3b8d0fb24a60d3c1a983a3073e49dc51995e905de00340bd902304360c5c292877094670d4c93b90fb24a60e8c1cf85cd0de6119c105821b062e149c3b8cdd30a122aea299c35321d2351c1a9834f21d235dc80e90fb24a629e41d1839f0ee2006c04f8a33258a14ccaff821b14ce07ec6334a33869e0d4c874839f0746494c87d8771003628cc35f800b0e8a164c55d81691ba51dc653c96e32bc609dc3a28b210b961764328858f0b262ab4af482ef157e2aec00680d729123afc0fd8a6704360954166806501b604b44e784ab01621dc275fcddd1a9e13b475f50e9a1f6494c1a783a3073e0d4c88491052dc61d142c98abb221643a441e510ba48a05aa882c00b220a49148115109869e0d4c87d83a32bc6002cada91059dde20f287dd253069e0d4c53c83a3073e1d0439c873f21f607ec5339105051209ec77e92451dbf40746bb814d0d7a3b7a882ca7903f6299c1d1839f248a0e8c1cf8d77029a1af4776901d1dbf15cc2988ede9ddb547477650fb86a60d3c87d87d521fb0e8c76250fb873e0e8c1878ec5043651d287bc14d0ae543d602497209ba713ac1a98393030a0e8c1a7835302b63abc6f5873f0faa37fc1448dd2a1d313ac0b24d479a8e5b3c2e682109c1b055470650e58236043c68850db9f360a241438d96898f43ac2c5853d09c6168489b8081098e58f420994211dde1b8c9ef50cf866641da566cacd250a2d0a865c54b22e51dc63b8936aa193162488450c5931e518c50450bf8b021c24374922c86870d0caf244f58da245ec8be84f481730a3405c50ad9aae0a141468e9ea0df3cac75482f31e3141b60bf838b1f9941ae74c926520f9419e7f393c2a0cb0e8c72f5053902a44cc95850398bde00d41e14cb5a072044c08d8cb4a07333240888d9ca063395466881151a6d40ae2f5823d1f59406611b8ffea017165423a4fff805258327fac74b0b2a034230fc05503d60ffc015861e9fd7181414f84669fbb09fc087894f1f8340e416d4fb5a8b233fa7d2c56d0abe525a7d1c17f03a53e760aa8e1c9ed70c8478048798c2221e27abc53d285d1c867be947b1ead1c7e0f981f5058d1a3e38f87210d1e505a79dc03b255d3cd600492ee9e5305548624f0d832e4682111c223062d3bbe00592d28c3b187418c42578636095a76fc31b2b9d3b66acf8f989dab3dac1d18f7c9d7b056c5484eaf82b64e62752d26b0d5e3a462fe85fb221d3a0ea018f509cc30a2ca554e1383c239ea708c6cd2326226444b9097109246a2707c21b0631380629e88fa9beb0e14b7e4dcb85823ba26e3c04b2dd537163028ff49b870b8c18c4d8b82fe03d40e94d7789d25cd26b5c3871f99359e0b293349abb104c4964d4ba0320b6a6a2c10b10bd34fe31e84490cc134b60fa84e709ca192c30285e49a4708d4a64452d8a5614b415a82b9062d34862e282628d0f190ca6d860f0fba1fdc3434d058f8240b412f4ced89ce138c9e64ccf8082093403f4ccb901a21cc43494a50c593306a88862c9963093cb754c9589c614a428f84270852117c4fa4c2f89c613a48fd4b7d808649ca118c5eb04621844316498987fa262219dc4e709c60cea5bbc05504252dae08a82da96cf014c087807296970114b74450d8e7e14325a4c51f2b8d2b5630994d52d421a22535cf351aca0a147774a1facd63abc13e8efc941359ac7944a0194020a1c145827d1d4928065008d4b04f63572500c27f051234fa4f5c795179d1436300850c936f157424749a987f6287a4d2c4d503c50cee2fd86e086730cec19c499f8052045c039499d8de641ba4cac3f9102d264e6b58d66931f2d2c4c78ea904fa3a7a4c7c28705023bb24c5cd2d29c1144e87492da88ff)))) (q (q (ReplayFast.packedGroup 6 0x267435981810dc20ad4715c6bd0631227644e8ea9149d22760c8889c962b2c5444e91a11822446c5d74c6b84f2057cb648dd52a0637b22a1c66f04f24f3c6358133025204dca9183df1d6a0b2c16286a50d3e543418583090856139c2a1468d839e02e40b28ddf07263b540c2868d00a20ba4b7e4b15949e2c1c7158afe8a87150c58a40518cde02e41ba94452d8a1c749a49169231650b4173830104e6014476f8eed8d3e001ca864edf8d6a04c416640518cca1a94166812d025203e40788007004a5ab4af980508d1b02e43a3868d0e460ba476dd1e9271a1b8276ac67728552276554889d156d3ad600e95049d53065c5734e3b9e6e361413e8f089bbf073c05c8ddf0cee1d1c3048e3b018e51ac1074e3b839e377c33b8eb501721d1c30486c303e2076c92982ab1d5256c400680111d3a126409884d71daa1a3476d86af0d020ad4b6e83750e321bcc36b975d063215d40b692b71dda3b7c6088e3b15753bb65d7939315053b7e38991729db71aa41ba86390c360b32346c36d0d193b56812972d0b26403275ac13920be1ada754c1cf017251aa74ec13d05761aca6efc1cf017251ac66d4d8384fa361a6acc56d29362952535ca6b1ab2377c13e8d829bbf3c1c6acc28b04fe35620e7c375039d34e600d800d01ad1dc60b283851bbd193e271970a839f0eac1d68353069e0c6c0e7864f0ee21abc3598c171a7204ac09780672306145269cc3ad06360eac1a9864f069e073c16547718c9e0eac1a9834f075a0c6c0e782cb07561cec39f864f06a60d3c1d6831b039e1dc407580f901e20b1c00381f3044e3a7421247719a72089c3b84d398022003c1d5873b0e7e0eb421286f30d820c043b8c64f07560d4c1a783ad0636073c163464faeb60eb41d58353069e0c6c0e78d390d321dc4075869f000e3aa4a3186750c9e3ad274ec5e10de63a740124eb58cea262c62180d7001e003421281ab09ce4b12754c3ab1a721dc41a9834f075a0c6c0e78ea90d6e04acb184ea9875634e41a9834f075a0c6c0e78c170fa93a7e17583189d3b0bac3604d39875a0c6c3b882c107560d4c69c4e838baa1be4aaf4d398a2a397c71b8d39046a305c7464d39a4fe397a692c2092046010409d4771a9260eac1a9834f075a0c6c0e7917f058a1a7c34c81f306020c2c0038d250ee21f5469c4e7f9dea0a2478a4e599d4e24fc7594d398a2a39fc72f91051c611dc610487710275349639f873b1a49073e0e7908d1ed2422c69c41cf9cfa04fc72c84d70016578c13b8693039d39f604d82bb2bc634e413b4e59827e04ec26b80850026017413b86930599391e26284909c57057c8ed81b79fce06da692c6c10849064e0c98d249bbf29548d84db1812e541a6afc15f0b063fa48ed4d559e323ad41448f4c82fb2d840be4d259dda3aa20acc21b02b11f562f68d250faa39626a7c03d01ad34e635986af09ae5512692c5ed1c8d1f5613d8e2a8eb31f543ac8e2b050e34e23eace211cfa34ba06fc0df056654ba033ca0100cd122e0c790f288cf164c93b97811ac502e61a980b924ee0e8c1cf834f0faa2104233848b2baa358a245c35309165e123eac353091602e493b83a3073e0d3c1c981850b26346c28287d52ba9346e2c9850a9a33377c1458d18943f3bcc6af828b1e2525364a6827d050a37c24a6cd1b04fe3492233c4670b9a57a22e5d2450096421a245c353069e0e7c1d180b9091607544a692450436172c0ac800d21ee56d4504448b89160d4c05c834f074625341cf92450436172c16282c7025204b450486a520ad172e2e596cf0421282650f8a0889170d4c1a780b90746077c245894da8c608240b5894c9a835e04887494d943e4312245c353069e02e41cf83a3248a1f5410d88e70b42163c0ed81d90916484caff87450a4e03642db86a7058d122e922821b002a006c0bd894d062e0b1c1628525020a122c2db4b6d858a1a7c082464d843609543268133007a425249fc27b04fe3b6a32dc27b050e3582329d0e91d65019e0338653051a3a72329cd4105063552326c255058a04cc43744398cea03520c9d51f0c9902e60c984390746194c1a7819303ee02e421c83a3073e3afc35e90250046086c12b82c70bf65432329c14b1ba653b2326ce9f04fe3b020c9c0b903260e8c1cf8e831ed63b521e9d7031d8902e61e98193087208ac1d1839f069e0d4c922825704360954326865316da24fc2c785950e86164c0b28edf0bb20bac846827702b2196c045809b03be353c09c8f711eee35e405c8db09dbf059410d8255248a0bbc00d800d04ee035c328865b28d24a2409689dd015a35e25b6c71924b25b8a49fc7450c961a94acb4653869e0d4c3a087391dbd193621c83a3073e0d3c1a98393030a164c32686530c963b7c3a2464d8b9607d413b8b6d1dde3afa1e9c3d30dd2064c21c83a3073e0d3c32681d504ae086c31b825502b2005400680808c9b0f4c1a9864d2ada29020c9c353069e064c3268a68832719341d1834f06a61cac0378b4f0afa064c0ea89f302aa1e8442790b31e5a24fc283419386a61cac037834f169e15f456781930e5601bc9908b4e88730d4c21c864d0a2910e61d18f2d06a60d3c1d1843921fa076c0ea8ec5220b08e40fd8a69169e2b3c0c88f4ea1fb10e41d1834f06a643f4116823903f629a40aa8ee519ee380c02e948aa1ef) (q (ReplayFast.packedGroup 6 0x22f25fcc1e31cf52f962649614954f40cc45e43698b52066c1b48a83154e2c4c54885a903c22934638806315762774b25868124e25a02553caa716e3471455d4aa7ad8a470c55c4599971a1e8442690110b520784572920902e20644054806317662ec44ee8717269a59fa1b4c36916e22e343d0884f216615f42d4815522464e4c2cc81b106be05b45538ae497430d7c55381b096e30da42d48b7116261eaa5b8c3690b522c4c2d4836903c205942be819b0cea2cf43d0884f10a22164859880302aa4eec0d681b10a0e37341cd823f0052065408a8e60967b2c5c5774369974206f45d0819b16e205941b491652502304a1b4d0df03aa27748e081b906d248fc5fc43698f422134873839306360e8c3748b3d0e124af43a983690d021fd4485876d04d20acc0c28f391dd20b4410a4b3d8afa2f9459e4bfb82aa380a5fcc57d02aa141c0368beb1bd6132408d8dfc97ef19e43574b7197421eae3d0857d0f562c24b998b709743066c3d0884f21662e842be81552b0a1b0c8cd848b8172122c0d84bc98172382a5d0d6c5162e2b925b7c3812d2d2ce606593fa877f1a041df4afd88be0aba553c18f22791b2605681ac837b2ec49408a82833706f45d0819b17ee464455341bd837a1b24553819b162e2fda364d0df15f906f659c8bc90d922bf40de8bfb03362fdc55387a1224648fc42c8f8f17f2200c4ee8a272ac62dba59cc1bd17f62ce45fc8709033646ec5fb4b3981720db40cd8bf72dea2a9c028937113ba2ce45f2c15500d6141a0dec1bd15fa1b249bf8bc8837b06f49118bf8837b066c5fb916527ba2e820cdc19b17f22a9c91f81bc8ddf45b42af909e8da71a7c25d419b83362bf43648bc924662f943698bfb0dd205c4924925d16724e245d0419b8da62fec0cd858f23ee07644ee90f30ae20594553975d02aa2dbc06a80ad1a29066e0cd8bc88da7494c38b8bc90d92427c57e46c9a1aa06f69b78bfa8337066c4ee90d517ce2bf20cdcaa724662f94036872b21e22e842eb806f05a6145a0ccc17106ca1c2490286c90da61fe43fd87fd21ae428480881bd21a244cc377819903365ac46d5818b240e18f4029802b252d3e3e1b183651742498c57e4695a76a158460986cd0b121a547c78b0b03b243ca885c49b180d3e3e2c48191234d3b267c78ec9051a3602884c14702c144161bd80e8a1fb0cd419990fb814215ca877c58d2371224e9a28892a0c307d40fb9060a1d3508422f90eaa18b368c17b8d9aa15b1a5c8885019808e5baa7e0c1f703e237da795cfc1276d3af60aa8ebc9e33050401e813e9de73bcca0981409dfb5bd49274d579bd63cac17a8f18850342b477e8d5705023b02766cecd1e6e0a1c6c24f51a0323d4266fc5cd19bd42362ca86392e0e17eca0450879d2a0bdc6e850199d8a0bcc7bd4fe99b2a0bd46b84fe7ab6a0fcc3a34f71846a3c4a7b5c7b708553da6004801301ad3d3e02a861127ed3c4e7d794c88d1b0d242b7868d20c53c1e38e83489de70ee43464edf87fa406276dcf391b07360c7854ea99dda0b1a73ecec5268e33da723c425227d37d678596111e71377e1db83b9091e001a6a7c24f2a0131ae1db83b9000e13149874c2b812e422cb71874a98374fcc13b4b15812e353a56fc09704ed22760df85e48e5318c42f2471b869e5462332ceed0d65155e0fa8eec839f3bb43574051839e02e402893488a871acc30a86b6837f164c38c86d70e9101466ef81cf01720e8418d81bf0cee150c028834106020b140968129279e145443586a51215099e321826680a301442c9854322621b0c45a81cf01720e84a22871d037e199433786750cee0c6c6ef81d503b6494c2ab82b30602089c1a284250ade1a361db8e47000d155ea228eed09c60b3476f812d025203e400380a12d5a267460d8573067a0c64293816d1d2e1454b7e81510aae1014536455795be4e4cae88ada8a8706fc332866f0cea19dc0e783a100a2150c0fa95e3003e155c36b8eed1db617922abceef0036002c2c9942f1a3614fc9a04543837e19d402885931bbe073c05c85430e921c649e495e928620bbc68d853f001a4d022a1c1bf0cca19bc0e783a100a2377c05c85430dae1a3416383012dfa13ec2ab95788a87014436b81bf0cde073c6ef80b90e3506fe18d81cf074201446ef80b90e8e1b6436b81bf0a861c6e776868d83ee37d22a1c6b302620b2a0dfc1f51dda1acc09884d7059a089c39440519bbe073c1c980511d520612028c1cf0172377c0288747113a1af43464051839e02e49a48375162a05940ed82791bbe150c02881bf05d21a32360d0fb17f51a360b296fc837f073c6ef827902ca02e40ed934906ea2c542a180510de6139c332871b28d61a340ea92531cfa422c61580d90e7a1b0418095970d4a1a9ca43813d00ca06fc7838ef3032e31ac5724f0783223c4a0dfcf071e265bd40df4f13adea3c4c55d889f15053c4eb7a8f0982e243ba783cf4f1de7294c9bd8a4c80a307d4332866f06ea0144779471b86ea073c05c9349162a09e46ef81db0e3a1c6438d889d0cde150c0fa8ef3abc6007c212950d1db7089cacb489d8e8e3b6c391468d9bbe073c0ea81db0172494c1c9868d1d52061444e8b15a1c24b9c33a8719271a1b843a3489d913a2c52754c0b906ea19dc9e882a70182031c3a391e9026e07d413696a5271a) (ReplayFast.packedGroup 6 0xf345304599831616645d74a61967a2f620ddc1bb16061a74b2591ad14c2062c14790ab176106ee58189dd03162f64577836903763eca581c18b03c2018c8b28a61960e464457243cda1563c621bccbaf21e230421b9c1031ff90a3e0dc81dd015106f61e6906283772d5c42741b3a8ae0a9a0c5c1b3031606ec0ec8b45153a0dcc0cd837b06f25b9c9e98aaf21720c6c06d80f5085e29844ee8c4d105220548d741bb837601444ee8373033606cc0c581bd1506175c53980b101aa0d3c9198a9d00da0dbc9b8828f14c106f60dd81b3225106ee0d98ab90dbe1b3476c41b3831606ec0d981a506e207640e685270b7e13640de4af99ada344c0898d90915719cc31986b6836706cc45581bd86e6066c4ee80af03760dbc0c58b45275a0eb41a6831b01aa2ccc0de48ab83162be434f84bb0376130435993830bf20dbc455834d2b424dc4b2b4af983762be42af8561276622aa57cc18b22da0dcc0cd81bb03662774057836f11560d34134937126da0d045998087196657740499423020922ae1b9819b03662774057944f07460dfe0b28bfa836706ec0c591d106e6066c2c381db00a213649d6834d225a0dfc0c88171016606cc3d487ad202244cc97a92ce8fbf272424746958d2a304a1bfc06f250a2b62147c08705a232b20dec087195506ee0de81bb051d0de60ec837b02064f4a0ddc18b0b1e07649d48373033606ec4ee80af1a7a0354259835319b257ec599428f831606f41b9819b0dca0a3c572923300a22e644ee84a900da0dfc057837917511ef60aa8d290966330a1bfd0cd13b90a3e1b9819b00a22774057818b24660a3c3de8af906fe2c0a1bcc4c106f11ef6147805113ba0dcc0cd80af031648cc92987bd2a4a2d4a3dec9dd0336301c5f6837f898212a403683799b2212cc681428f80a227741b9819b031648cc8668af906f202e402889dd15f201b402890f4837b062c1b981bd03b22d141bf828f17d50dfe91f818b037a07645a2837f06e62fb4147c28f06f3066c4ee80af00da34f42598cd8851f0764bc69140837b0de414781bc8dcb06440cb8ae486f30dcc0cd818b06f227743728c1316121d748668c048dcb4dfc34ad28516150de692b81db09b24f9c2af8e8b06f22ecc34a910b17d90a3e3a89285225906f65d895a91611062e0de87bd03160dcc3ef418b8dca1ef49298abb0dd22adc1b98a4d1dfa05c4428884922661c0c0c5862300ca415c530806b051d1ef637281bd156e0dcc77e885110922ae48ae86e916e11b960de83730dca1f7c37280510f7a06f23efc051069e0e4c9f98a27115603540c2831b19b63a5a3dec1df27e51b961b981bd0dca066c86f81d513ba1ef40aa97928f7b2cec0de46e58f7a1b9458b8b088dcb1f7c3de86e5225927262b6856f0689229e86890b327ad1f7e8e281bc8f7b1ef4583428f80a227720dec1bd06e6066c4538579051e2a0c5d887a1109e2144859913302aa141c9038ae509160ddc028937113ba01ac591428f86e6066c4538579037a464455c925315761c4c44f86e9149a3f144ee84ab1f6642bc426884f0c46439c3ef87530d0237ac357831b0cb219dc5308a7303f602c4168828e9263065cb1248a7837a2adc6078165139205545e441bd914e06f49ee8a82837b229c39593870379229e39588a7156d0efe25b893119ba35621b9cb7b27560efc5bd81d9099a5b145c2852506e644b45bd83bf099a2e1429283730a4e3f3c89c8abb153a05c437492492ae6298289ccb7b077e13347e781db0b1a0e4c8a291390309451633c8475227f15b42b793b2a2732774893c0ad1c193e760438cfe877f0efc5bd93ab1f3a2ec405c91ce9f3b0efc5bd93ab03b22b949428a8296f710fc1b483bf175e5b1455b8b3b981e471491f8c10914f059436f96451f391ef69428c0e877f0efc9d583bf03b22dec89c83bf03b2076c4ee8b7b1026148c7e784cd0b1a0e4c59d9127030a19e423a86b308661a043de8af91606128c7c647bd8e260d9c3ab88a70f7a4c5a893c279015a457c6c3931b01260024988810496f70efc0ed89dd26fe13345c28fcf0a462fb459d8f8d09464c446034b3ba6fe449c1df44e184f20d6a1dfc3bf09c210fc1b4937f18225ca489f43bf89c210fc1b4937f182244fc0dc8165077d27268a58ab689c3138421f8369156e4dfc608913f1392277459d914516f52ceeb738e5f06360b4459d49c986f62722270c43f06d213828afcf8d1b76044c79c515980da43d667f946b010d11d635b846f21ea11d28a5c16527d1138605c84e1156d449e05c83a303b20594896817117f6449a8a2c353247e303a270c155181e5914270513fab522c1a89dc3672b5544e6ad48a4ca25b2934585923f16110efe1df81551c150efe55b81d914990da60cd8369222244e41df922322590efe89c83bf1522293489d8ab92cf21b0cb21513b949a5a14a9b5139877e2a448788aba877f0efc896d3dd15710efe894925315761c4c02889dd0cea1ba456e8aaf094a16c4426885121ce21241df5129949a05c49299127a4ba2aea892d40116c2074288dd15917b944468c883689e332c2c8788aee93931344b6a80071392075407480f51e310efe1df87529f1f30ac9554e618e261c3c609468f871e1a3c84f4deb86ea4d240d4c0b9075903ae0618437035203acb594d1585063d1a45ec0390f9e))) (q (ReplayFast.packedGroup 6 0x2d2c8274bb9893e486a5d6c5eb29852e96300976695af056c56b4b4da6c25cc40878b4c96a72d4c56841a78df2069a5bdcfb120fd2d5e7fc950d2ad52d4e9b79329180e5a7c5a98c1121e230325a9cc0726525a7c0eb8b530dd243c45068ba52e9a5d3c6e480af0dfe0d7c3618bdb089a2eb25a9d36f2652301c1c9969f0a7a28f45dc89eb1bae05545bd81970b0e1b0c218910716ae2d4c5f94c078726301c7244c0d87262c44b3189ea980f5a7c994858b0a7a0e4c0eb81a51bca1b0c83e8f571dde05e483f838717b641f4777853d0b1650c4a2489010b42138c5df8beb24d6301a5abd36f072628f44f58c0d2e9e2d5a6f2d36f26525a7c0eb8dd726be222c401839b1112425c44087eb21660e1c5ed81a50b1614f4a24815505fa061c0d6828702da02948e083cf01f62faa6ebc393147a27ac0aa974d235202bca364dc98dd20e5486b87fb0aaa5c32626c38717b5069e29a86f325b905ee2c5853d0b42138ca188f57106e48440d3817b0c3b2ecc37c861c9803162c7ab81a702f63002609c10b1975143e287859a98232e94b318ae8981f21249dd8dd70e09301e1ae806f0e46301693b8c2c824b01b425181249803162c29e84e30b424844a188bbe97f7527400391c1034a0e2c0bf867904d22f245b082e709e60d2c7d28ff897d7001c2c5853d09c616841348beb1d3250c45df926b17db182c4d04beba646001cb0595d3087a454a5edc1030d3e1304a0f4bd187163df25e4d41928960aa25ccc42f1731060ea3085930cee1d1436b950d2dba1acc94482cd0c36060a572c38b01ea4a2493d95c28ec3173c2ef8ae487230e4434e80f50ec11ca631a8728977f20dc1c084f317673fe47df85e497634c9c83190ee975f393472e82f31c412ea677690dc9733126c6264b7b977230045a181970b0e3ca2246c4e309192dc699f879c96af02bc2264853834a0e1c4294b5380ca4ba2429d7371f99121624e885309092d1e371880490a7214c2d64b3d809e10aa248c491000d2cee93b90a4967307cc0fa82c4954f126c5a340398072215455341238b1a048a591c69f1261166e2cd92fa961715842b89246961319dcb6d4b07864e0cb41894b038cf22ce2530c0af14c12b9677683b92716001a56cc0b314512b1e1468d3294c3419c0d649a78d8650224c1cb83059e2d0222ac45501a9254e1de8f84928358a4b1e4931896a4aa2486c1a5070e4ec2402c38b2dad1ef63c780e28f5718dc0ae450387c6126c281479780da128c68146e58b1a12d490e46c181ea0b1234ac03d1eaa0342231c45508c615ca2a7c2a720320aaa23fc2a72c120aaa216c67d16410f362678b8486d319cc31a86b683771cac2eb806e82471334b54411f80da128c091411da6de04740c583cd03ba277408f81bb06d248cc494842d16162fb4bc18c06885b27749d5819b015e48cc2168d3d0bae03521e6c11d023e0da423f83cd1766047c0dd872b0bae01bc08e8b0b02e205940aa86c11c1a477c33a828b1c350f360c583cc88ff06ec26c8b750a4e14948bf92330e56047c374842d0bae01bc23f82cf02ca24f41c09693158e086c0aa83191c160ba419695c31d5237a4094866f129911fe0b281551be510b68788ae50dca153c5cc4369823a1a5408f811d0dd224f489641d1887e516208ec11f03760da48fb89dd0e560474513898300dd047608f81bb06d247dc4ee92330e5604744d38bb317da065c036817f071610b403781d11c72066a216c06d2ac602b416987fb0ffe42cc3cc8931024a066c2518add180d047608f81bb06d247dc4ee92330e5643c44a98b9900da05fc1c5811d00de07440cd8165015e1ef208ec0ad05a60e6c3ff8799024a047425484a301b6066c5af8ba886d3047c0dd842d2ec2277418f8369182652748e08c0501b6260c037826902ca0554ba6974f26be1b3c23f80af085e16664fb81ac88ff066c26686791bca385431f901510090da6bb089dd0d9a0554ba68369207e1554864442d823e10b45d890f1182510b691f8bb31cc20da62c481551c21074633b92330b1e133440984750a861adc35985250ada423431a8b21043638ac776411f831606ec9b78bdd03a2062c5f389dd06d252748e08bd101b648fc5ed9233144e2efc077806d094602b475e8797023d0da65f389dd03162e341b49233177e01b42c78713032e0e2c374847f01de19dc216819b27c602bc25487a90f5a1ebc873884922661e643a99239023e1a047f78b2e885b2efc2668add08ea1acc5e8842d0d020f8c251930c88ff2f9c4ee80ad04f2062c23f80d5128111fe0c58355239d0da691f8bda83a3062c5ee818b15de56a45c681710dd20e040e88bdb0b1e48cc2eb9219177e03bc292852724922cbc10d816506323af47058df31c1a0cb413e8de883a3062c9428aee837707440dd859906d21e8442790b30afa062c1bcc38b2dae063c8a4436983162c4c1bc41d18b3206ec0c58bdd03162f642be924f109e42cc42690e7104a1ba41b4817f071644f40c781a5171a1c4c498875301de1a043d581d12eb6036c08189dd17a211fcb1947ab83160e2c0bf913d03422f644b381e7038a4a244868b2f018e16bc5df84d700f604f22ccc1bb031656e20ddc18b03c206ec5818a610b322c2458383690f421eac42790b302ca05546e481ad06a202cc56c4b0982e24e4c86a8c109607) (q (ReplayFast.packedGroup 6 0x2b2c18d881312fa33da388c1950316055c0b281d91ba1145e37492e0887b15bc40242e580c210f417284b997be125e91f8be0887b0184579923f15e90b9603080ef05ca0474aa9815708790b96172923f0dd205540bf8061237e286c1c5849706ae2e440cb87131ece0c7410d84b90f5a228c0d693e30ea602945e686810cf21c445fb44b98a7a162c03088492266303c37f818d0c461b0c032806d28622f0c18c84d32625125e1c58bdb237e162c29e944902fe06948e080fb092e41fc5f544978a7a162c2668bfa88ef1bcc1748c1e85cb0184b4f8be28447400c66b41ef86f607641d5415986f60c6c0ac419583b22b420c1d43b08fd05ce1bd93e10206125a0b7d05f19fd029e6b3818a80c3029c58b80610dee05bc38b80a702e206444d190a080c301841c980a7037207840b881910306018c85083651706449c51d416f814e01841c981b903c2060c0b7416d8df2088a053c0a7140a46440b6416f86ba39ea0b6c0a70f4221644018851109e1fac859857d03064e4c3f991232d3e05548c79585073605bc0b9811d06be141c9dd81ad032a1b1c11f802908ee0a1c17c81ef05ca1fa43b7891902da23fa23bc3cf0a2a05b610d816c85ab089c74140a7a6de029c16a806110410b5651884770726060c1aa8061100a15842b881a305aa0b4c16784b921e2260c5728a3a89732c945728a0a88ef060c030922e85ab0b542cc86c30e91029e8b2831f145a060c030839302aa0e045898adb122e244c58786e925c2047445a80a705a60b3c4ef8ac9043605b43d688a323c606b43a980b30d022bfc163871504ea1ca20b6c7ed22664eec0c3818d0c4605b4032825903f2119c17c85251b85029e3748061122a24440c18adb02aa0e6c28b91df0b321fe43fd87fd02de05cc36386cf21ce42cc9dd91e3035a1d4c05680290166029c340860f13be2bfc94b84b90d062c120c1c183235a26020c1c4770f422164401884f21662134412857d00c20e4c0c181e113024e4c58b912302aa46448c7839b0a320d7c28381ad031e154c03280a5022a3f644ea9691027603e45714821961e43c45734477930219dc03083930306078423b8b0f12261ba4878894325c22b9c1af811d06a250ac4fb88b5208a399c12088c288ef260433b806121aa42ac7068bb7014a5b6a218c35f10410b5628d91de830728141c98061100a15c40c7838b1626260416a90f112ae25648d0811d03060e4c0308805031e2c4c87891a1023a05542b0838b02fe079c9b48a0b2a5e2eacba7974d01b64d7c36183d1173610c403683e30a922dc40c642d5872601844028571031e0e2c4c09223136626d48d0811d03060e4c0308805031e260491191a1023a05544da89b30ade15841c5867702fe079c51d912505aa086c10189fb0b0e2ffc1ea847693f70184883843100ca2fc431b825885ab0e4c18e82d51681260656c8061072628c43d0884f21662134873857d162e28140f089fb130239b472f81550dd209a418e8507035a478c725822b022a52d43a94ad9a50228c6030936f145a43c4b4f8c14945b0e4c030969f176a305486a8b131619281e0bc81a1227928163d0884f216615f403083932726448c0aa816d17410b5616a8e4e93f74dbc58849f786a209a433b847f1031248e75f88c5a87a0f4a461c35104d2206476a8ea90db24032410c6c310330d445858fd88feb3c841788eb28f5f1bcc36e470d834a35aa385c60317d91c1633c966e8dd702b456c436b8e1a1c2c1b586eb0e0a1cbc3fa85e710b91dae2c491948e2b134433a86b0830703d40c147018196596a324c4c109a919061a8972d288a19ea2fecb790ce6175e10f8ea88b33206437f4539a1520472226c6e925c20472030c06113f6047221ec92323b505de60787ac813b09c41a340698a724d7a030c39316a639240bf92230a7a162c2db84992c8246fc409916d072e4ad451a897d013a0184503858702ee065c87888c3118a2894518842f02aa2c6c8e991070f521eb43d789f70a22146c0b7817300d220943f688491042166c73c87070e2a1904a30906b0d860bf438085eb0c4a0ff494b808d1fbd05de29e8b531026162c8b685a10726283c5028943080a0d7c4f3821b050205dc1aa94731b0d0a0629e858b221e41ac81a85fd04b105de33b84e30dae1b64b6e8ea90c2e09b4a1291b0813b0e4c5a98e49244614f42c585b7093259048df881322da0e5c95a8a3500c2027418e843d015e161c1c5897d0b32065c878939f0f5a05dc5f4842f089a055436b86d9050227da2ccc0af1ada32cc036810f172e10bc0aa859882ef14f42c585b7093201b4218817720a510f63ca86e921e22e545cf81552e9a01b41f186ff031a1b0c3d1910f20025d2a140ceed1fdd02769d2879521e22e540aa806d0ed501860bf96410a7a204c2c5916d0e56138c2d081a50e3a175c8e08383116a15cca30806f08ce027430e80a1087a174c3248281060a018429d4a07945a43c4503497da5e225f251ac53d0b1650640688eef11591a267f78b988c27184c344422f845e28d237acddf0de937962e492249baf179ca784dc982524c6a411d55d104508de11b94de8ec30edc3b04d75852e35d26c5c02d20553046224903890df049c4374c0d8716362a2d2c2990b49301e2c1920c92f700bc4bd495b8bd6256a548c18b15212e9e0248ba697e7) (ReplayFast.packedGroup 6 0x374483288a102c238c402282871a790fd691f8a3882f7468c446406380d205ec13c835500c22c4c57881e11c1a018c0568a1882f70fd4226827906aa05ecbb08e4882f705ec22681dd15a105ee13c835d06aa11340d2871d07065cdc0bf858f124a16840aa84e30a7a22d4327817b0d861b6430e82e305f61fbc3f59097123905ee29e81a507065cdc492943102f60d2ca4e80a087eb09e41ae835500c20fd450e976115ea42a47068bdd016614f41e68bce87eb01844bb89750b1e16840aa80ad1c1a06b47658af50f5a2f741c181a502fe212489984e30a7a22d48d4818d0d8601b4a188bc5163e18721cbc2871dfd0ca61bb975085fb1734bb142f983f60bf2172c1fb05a23882117c6f910f906c603080ad0166284a0c3c32d248902ae4208ece80d301a405581b1030e08bcad48b4e845f055403080ef247e145cae883cf2e7e062a0d8cb83030f4a1403740ab845e01a417282f901560ca41cb815502e2064470695a90dd257440c383f5014a2ed4361879d0f3e0d7c80890e721664b3c0d891e301b6161c3a98ba30d0219f45ae92892d390e5e0aa81710dd2061c1b6879d0f3e404487390b3259e478c13480db12410ca61a9834d2b522ed2117d28500d102ae9428431035e055419480ab072e06fc70595e902aa57447b386c3063608bc74c4397ab52100c50640ab865206bc29e858b02aa0dbc13480ab0e3a3f64a358e0b2eae403c92a8496865306bc29e858b06a60d34a1b95a9141a0ca479640ab86da02aa17cc06905ca0e5c0aa817103225a7c706818707ea3054052879f06be0d4c85987eb0362161c5ff867d055e07e417c82fd05c61b0c5ae959d0f9d0e5e9428397086342a40c5439782aa162c29e81af098e10c41a98397037e382c79a83852bd256ac1af946b1e72522c67f8329141e27c43908405047e09b451296ad1f2110c60d7853d0b1628f42188329286e3cb2263c1af0a7a162c2d08155069a10c4898871d2eae382c36c817704d251ac24bd5ef054910c651e84039e720ca60c88e0d021604547e442e580d20ca4201806105ca2f7c0aa80612b5257441fa8431171d100e29c81b91c910ca6034806117c206e403090a91c922f72172c061092d08be3e793c882ef138c5bd40ab84d20d0417494312b8250ec15340a786520cbc18940698156100c0bb8155045e2b6c5878353014e164c7b3831b159201a4573871305ca0eac02881de85cb3d9c1af830713c901a6587836d22621b0c03482e3208908be0aa80ab080605dc11782e51c163cd47b3831b1f8a145426389fc85cb0ddc0bf8939127602e487985590ae25b9c18d85152a82449417293e8845f0d4c053837702fe0d4c2d38155144e08bc18d8e0b1dde3cd41c28fc51e72522c67f850f13da08e411f8ecf1b8e3e42287c1bf2bd2138c035811500da249c5928d87166a1c8414d80451fea2c7c29f924b284a1d1a263c06b291633fa117c3772d8105de395806f06a6029c0aa8e0b1e6a3bbc117853d2e8a06bc1a981551c16163c7b38f390636522c67f881320fe361c08a89db13aa27442c38197047e05dc0d8422f870a3cd4777872b00de0d4c0df81af072e163c38e913106da5cb428785010c8219ac0c08f850c1a131c0258cff1d9e17dc1178ee906120e9a287c53d2e8a0e1479a8eef06a606fc0d78397193a163c2d0871d22625d5cb96850120fe19ac33d8f851b0e131c30b8cff1f225be41fe89d9015e2bda201c06101de02ac2888af117c2100c287806117c216245e585c70b0e2e3c2ce8bd3098a03dc38986e916361ea487392610ea60d7c9a7459d8e26161c2ce86828b8f169c38e81a506a20e0c8e0864f068e03dc0504589819610f4744440380c202ac2888be10806143e28b8bd8880702ac288806117c22bc4077858900c22f840f390df171e1c4c2ce84031796161c287842f26d22f4a201c06117c21ba45e081550805162603080ef03ce437c5c7819702fe28640aa872b00da0634883879d0eea161c873888b179619f4389896f12d225ac4b686e924c24d7c381875306be1b1c32f91251b9a00fc66a451180c2144403080ef0b12289c2e3458980c203bc51385888b8f047428b80611e1a2e4a2c4cad103ae16242ce853d00c248ccb20881312fa28d42e38a03142a284c38986ce8b8f16740aa80610b8e065c389862517762ef4367c5870d0710bc287462580c201b40c68cb319de441c3ce80af021615244129743178d171e0308b8712362e222c4c53d02aa01845c98a1d032e01849198813178a27ac0368e348a232bd4724851715dd143e0cb815516361ea43d68843226614440c3409d9ff20272172c03f230502ae172871101562c3491f8b0e815702ac2878fc51471143e055923f0b122e0c51d85c717fe3d2c60584cb176e065c387876b274e143c44845c783aa26d44d987010cf21344976903a81570554b4f83cf182a1ba428b818b01562fbc2018bfd015e06b43d6913327764e840c6862325d62cfa201d117079219e426491c90d8611cc81f80a51cd102ae28b86e9135e26ac0aa806d031a1e743cf87a30eea439c85990011116478c0d6935f0e061d4c05280ab015e1b1c36786230c4a1a045fe85910cf259ec3588c0909320f8c34185c708051dbe0ab8a608e530d349b647118e225a7c588851703163f448b681af13c214f457d806d080a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a4a578ee90b7a3e5c15f942c84df01fc26c8f8d21d609bc2c48a9907fe0fec7c88f850c6a0f5a2fec1331cf5167609b8e7a84bf041c12f861684df162454c807114b901fe30b8f390bfa272c2ce85171f1a1a546c3881528b200f46dd80d1002609bc25984bd15620384527807f0ec5205634a8d871e7217f44e585171f1a167447888f30c2e33fc0878dbb0126034400480471d9e08e4531806d153e12f431b8269020a0964153890d043e19cc7fc46959e7217f44e5859d0c2e029408a810b19fe36ec02c8269054a19066678f668bfb3ce42fe864101aa361c34a89bd0d9f3b6c74b828b00825b2c7ca46958c8203546c385fd1e72145c0858f8d1cf636ec2da85b300b2134c06a808125fe010489b8f851d2e5dc453946418bfa3ce430b831f04f21b3c4e2869522da134c2c58f8d115623fc6c39459007a20546dd8941209a3c2c4e38f85276e11f4221902d1f2e3e543f086a50542190416d48ff922a11147ca8b7d1f091a5636782790bfa3ce430b831f11fe361ca2c803d0d2a36ec068822b04de3cac78548ff8d9e27142fe86170b121e8e13480a504be0a9401a94b11f091b3e2fe8f390a2e3e3426986cf1e72145c7c684d304f217f430b80a5021636ec02c82691e160aac152808f0d4e01047cb808329b608ac12187d91dd21db410a45fd9e7233fc2fe80d51b0e04544e289bd1db63a5c1458f950c0a192c33f92331386162481a87a28bfb33fc79c86171242361c2fe916d09a63e3428b89c511fe2056137829b01a23e540248814924b2d9c63a93b68bfb09e479c8617063e17f46dd810f00a6474413489cf1e164edc04887db205a1e3c3f080e305ba0d947dc45fd9e72249426080070c2e024c0688009001e011c0828ecf04d224341c38239054e1c942fe88c2924b43ac7c683d90a2e3e144e289c3077a2772490ccff1e72185c08a891d8052097e13c831f04d23c2c047825f206e02d248dc0a51f2a0abc22487ec92331ba42cc4915888e11247c6891188263e1247fc3812859230e4dd806d14b52236182853a911709a430b4589a1d616247c64821888e208243ec2bb1b75210e04681090169208608b89c4902b110c7c247efa08e40b49db825f04c236ec00285c50c8608646e58f968fdb40d47c247e99f2e3ba431e8ad48e2349dc7c246f987e2136a341d02d10ad19ae0998e96833306648614589888e11142c446178c2e1a0c3888e7b03b23ce43f4866b03923df49b786f9139e26fc1b189c08df339ec0ec8f390fd219ac0e48f7d26de040c06d8c9b193e145c7c685b30df21fb41b18a7f150229f41f18b990dd255a403688290a3a2a0c42488152266479c81f47ed955a2a8c036956919fe25f455d46f9951a2a2c547806d19fe2a9c4be8a908cd736ec37c89bf13823f0c33589ce8fd33ce473d81d922da134c2af8f8d213e145c4e789bf0cd6270237cc10f02161be23d6c4ed16651a0e3d68a850c2e39ec0ea8a9307221a0a3d6c61713963ce428b8f8d0f5a39ec0e480ff0206136c0f389cb1e720e9c3f4946b14c51fa60358cff083a333c32047ad9e72272c47888f30c2e36ec087810b19fe361c01e80d12e72006c836407f86f601fc1d3824705891e8e35587008f3b51fc774476b807a4792388c1d71cf51c06b7d8f908df333fc367c4b31b0d1a0e55f866b86c62f4230bc66b0d064dbc30b90ab21aa2a22363d5a701f21a7c43d855d0a46486230bc61714f51a0e3358a4514864dbc33dd0f114a519ae9bf8c9b193e39ec33581db0cf63ce434185171f1a134c26086c7227629f4540817125991b1e5568a89156a2a8c1f18bb88d07273cad489be8cf7076c4dc8f390a2e3e342699159148d145e08c81130236145a335d37f0cbf2afc54295a9149d19067c8823b1d9d05be11a822d04663e440b78ece8c4b292452383bd1499185ead48a968c1b42742b945c7ac5a29ec1b38a968b3b29d455489cb01aa02c46c345899f2a59247c2458386c6275229cc5851b55145e6dd8fb51b0d144681b94da8a1f02b40598a2a82eb05d4af141b58b0639ac41f88390f66225c0da8555273502ae5c686cb172101a6034806302aa382c0b2837f0b2609e4055911f008a3f9c33a90e31f1d02ae13c8d870a1e09e47ca8747051a02aa287d5ed1d2d12e60b086e32bbd125e7288d33050e3892218c6d11c110fd673b8ac71c490e8601e92a5019d0dfe25c83f500d2018c0aa8e0b092e09e41bf8f6708622c3473d8e0d074202949b8955d1d2d10c60ea972886ff48fc1fa84b900d2018c0aa8e0b092e09e460a84310d9a07547cc837f1082011474b43f580d2018c0aa8e0b092e3bbc13c92e31b0e02b41fa8a3a897301a403181551c16125c03084b8892f3bbc0b28279180a100c9718e9688071364875437f870a0584011910482f71644a0c406382aa018c0bd80b92f16018c0bd80b900d22b44736831b073a055413c906508063744a00955d1c6207ec1438e0d159105ee031815506fe0e8c0bd8ad12f1505ee034827906b6018c1bf83a321be0c6c0aa84031ba20b9caae8e651c620bcc0fd817a86ff125c1bf417b967e2b245a0819102f5125e034815500c609e41ad84e306da09e47018f2d092e3b14aae88a105ce4912263c4cd0d6d125e648827905120a1c13d8f791af63c0488f8335219d11361198e9a88632c3c9428c148807) (q (ReplayFast.packedGroup 6 0x26ae3528f9680b700f464e8ca113560fc4207841f135e08ac1168f671dd20c2c02d853a935f4f2c40b87c3095642424d5c03d134608ac116808300ba3ba24d1d3cb0f82411c816935321063ba46dd824b2a7125de7678f39007a16a409a89a32b6625da4d1c5a9026a0a6c4bbcf0b12721aac7c885eb047625dc1f8841329b23e1443287c3279525de3558f910476136ca72847b1f0a3ef4a0293ca927733fc7c296fb10bb00bc2f48b6727ea536240acecf0bd633fc0298f39047200b47c296fb16ce53e43bb877f1bea411c4238d2329b21fa677482b51f2d19061f88239005a1a9431b8f970a2a0a6c78594af05b60014a62461f8f82001414d902d1029184e2f582391275106e76785eb19fe3ce411c802d0d4e3e5c34a8f852df65364431886510d2411c3e1877d03d22d9c6fa885d1b751036115803d193a328409a964d1e16184c7c882351dd23d9c02e805b0106103420d8e328c2718fc09a841d130e136ca9c805d0d5211ec6dd8ee91f2e253c5b9861289fb16a410b86b71f1a3e54a4682511f0a110c35989e9094a1a7c59b4217807a3e5409a94b11f0a17bcb268f0b09be13f41f8841d12ee3e446dd82171dd2017432044fd826a3e5426d847b0c3e36ec27e8251130e1aa402e87e8930f00f409a94f69307110c40b4981a06a1a0c7c2802f294625ea4bbcf951f22179c02380930256034c1498f0b0c7e25d477482c10d5d25d6308862d108e1f4a4b6c12b28a525a60238fdd2c9a3c2a493d6872d42184a42ed6870ddb0acc774463bad0e3ba403f810f05b517167ca8f8d12f63e1431d86b68b870b6c3f287e110ce40b413185c30b8a18b2137c0290f0e1df413780b48d8b00a4421962316cd1a1e3be80b5000a01ca0f6cf0b03da023c49385790d4e3e5c321860f29b61a1c3ec902710ba0f1437686c5277901ee79c8d871f1a04644b482791db653f47c886b500f60aec0468dba92d3111408c8035125a02fc2e185e90f023e448168eb729423c2a492c3f1122a17bc608828b111620344968927021621cc7c6808f1b76249478549599f2e21f4785494392b608ec49dc7c9108e536449cc6a71f2d24b601a8119088a4d5405f4927806a5cbc1e14925883a0aec7c88dd71f2d248611f88670ef653640398b671f2e247602a88ff9b9636ea445c035051611246089029017d21ee6c38f39022a00d47678e97047207a4a7c87c7000a53a2417c2bb1f2d2056a6d8f0a8f5704bc041468d806a099c34687850f02409c81687ab1f2217a41fc83c28f571a9475b8f970f473c2c04794da8f073b3c0f4895b045608b47c88ee90bf2595a367d4db1f2d1a3608c8267017d18ce7ca85ef1e720a2c01a802b0b52136c30f8dbb20d21e243b98d3f0d3e3e5a30fc04100b2514412880828c2f04e473d43e99f1a00a408a828b0bde112405f87850f12409c3b994791a7e3e441a4c6a91f2d09be002899e84bf08fc08a94b51e1600a41fe85e929b23d3c4348ee90efa5b4403fc2b31b7501ee1fc84450bd252e2015c61700fe00ac4798aa911e2097c79c826f069201f403b807b024e298c83183e90caa3b3c11d8f910c661a9425f43e989ae3e347ca815d088652347c2434980fe09bc26b8f3904be00ac47888f30c2e33fc30f868d0c6e4f5435a83df0c0601243db864507ce0fa42f28ff920c606fc33f829b2a960bb41a4468d94c6195411c8ece8c3f33fc03f826f09ae3e3479c825f00562aa47ca87ab02ba110c5318f850472012420a84092dde3b3a137c25f005623c455488f300fe185c54f826f026a049c01e8f8d2a9242b430f93411f0a0fe47c885f90d4a3fe443d86f500be34e414d8b7905da1a3230fcf8d1f2a1adc221861e8d2b180c98a426f99fe01fc12f802b153e09bc341c3ff07f63e4430fc63b1f0912c66dd82cf825239ea137c59d1f19097e0158aa900fe361c12f826f00fa298c79c84d71f1a11147c2948d1f2208ec3e78ece84df097c6c3802b155201fc083861709ae3e342228f8504de29d493b8e9684df247467f425f9b0e00ac12f8f3904de1b3c53a426f80fe00ac55482671f1a041c3d1861684cf111c2228f9529ca3e1212fc02b153e361c67f826f14ea3ce474b828b206a3e547c296fb07f63e443558f8c805701fc0838617063e13648758f8d04be5c149f382cf026604a479c8cff1b76014c258977b1c1600ac785942d04ce3e5c15f8ee90466187c7ee8f910d4a3e52015c07f04be4f9c167813319fe136487584b12ef6382c01581291b763ce41f880972442035c767804904723e145b389870ef112c612f807f27ce0b3c0998cff1e72185c26c90eb1156031c8268f8527aa10ac44586950a9d0b3e03f825f27ce076c1f884d91f1a43ac0838d870d0601f409688ff1e7236ec2588a8d14ba023441782cf0f0602ea341cd8700fe097c91984d9020e185c18f8cff005209bc79c813d102a3c2c6c1808f016a1a0c3c0481585761acc35a82750b1317e433f426f9242361a12fc07f04de33fc2fe807f09b243ac1378cff125a3e147c68d870b122a641fc8f9104be29bca7e8e9684bf01fc26c90eb04de33fc4968f851b0e00d412f426f9e7201fc26c8f8d21d6185c1378d8707b23e141fd8a99153a110c7ca86952ef6056c705469589b23e341fd802f020e0c7c13c829b05423c2c7678239124a53e46dd800500aa) (ReplayFast.packedGroup 6 0x3e5ca6d87db0fba1e1c3fb826f1f7a041c23d84da81db0a8409a80d480f7016c79c80f7011653f4a46827905423e146c3841b1f1a01ec1f8868c80b73ce407b808b1d9e04c47c6805b1b0e3a5c01980ed1f0a5234a728f9107e2256c11d93fd0f8e1f247cb8787108e41a411888fe81db3b3c0198517011617dc222892d017e0fc43c287c50f05016e79c81311f1a145c76780f7011600aca2c803d1b76016c7c885eb04760fa41f8841501aa035c03e80ed09f9105613c829b1e16024416d87e50fc2219c8168d210c590fa67c68f9101ee022c01594e51f0a0fe454c938111dd016e07b81311f1a3b3c79c808b005617f402d80d482633b3c79c80f7011600ac4bb8d8702620fc420e8f910bd6250a098cecf005603dc04589771b0e00cc74b8f390b5253947c287830f8e1f0c35587870fc63e44834823b1b7604bc73d82d90726079a07bccff011600ac79c80f70262361c1f48f8d0b3a16b47c8842b047e0ed44fa853f21a610a41f384a1088e10543258d82894316741f8811504f212822d6ccff01ee04c46c383e91f1a167404585ad0c6e518a2d6ccff01ee04c46c38f39022a00a40458279052a09bc7858781011e40b4a6d89aa8b3b40d47c2844507f62a621f4ccff1e7203dc0988d8708363e4404583e90d4e3e5c12f871087d30454014808b04f20a541378f0b0f02023c81686a70d9d09be13c8295016a023c785413181ee3ce467f808b24420a8402386551e1652048ff8dbb026209bc7c683e908561edc4fa83e7088e12c632286b4888f18140f8889d0cfd1056537849d14e10fa635282451f2e3ba4321847d124d09be07b808b0542167406a413181ee022c150804701ae026406a8cff005616747c686831532569c47740f79e7233fc64e8ca11d9e08e4098810701ee0fc41f48f8d088e361c74b887b04de3e143e3895b29663e442fa841508123e647f896fd1ece0c0c446444799fe04c407b83e907e23b3c79c84b11f2210ac024844704f24a1c6fa4447847200b42238d8a89630fa47c68f391d9e08e4045802b096209e46fa8eb51a723da4a408097004a01249ea90d909fb297424e8a5e8963041c3208ece888f1f1c3be89d887d30fc40838f391d9e08e4016808b07d2361c74b887b1f0a10447c885eb12b624843e387850d0d0fa679c8ecf047200b40958dbb16ce1ddc3bc877f208e1f0c42386ab1f2217ac6c58d2329b21fa46fa40f78262041c67f8f391d9e08e41f48f8d088e361c74b813d01ee3e441ff895b04de1f1a07bce971b0e041c79c8ecf047203dc250c26f0fce0b6a07bc08b0bf208e401584a709420fec47188e514ba29bc5528f850cd219dc07b863124ca1a6c5558a491c160bdc85b8aac888f0fa47c68cff00561a0c54c88ef27020fa47c68cff0d0600ac54c88ef1e723b3c11c8a5b0262041c04586a51f2e111c6fa8c572115111e04586951f0a08e453681e90c3e53e21f4c13119fe3ce4767802d01160fa46c38e9708363e4427e895a88371aac04543e9820e1a540958dbb0d5620547c8413199fe3ce47678239011604c46c38e97022a26f44dd841b07e221ec7c283e91f1a09bc3e3895b0c6e3e421f4c3f108220fa220dc02b138a15e404586591386129c7c685ad109e1aac33b881d21a23e444e683fd104d04c67678f3919fe022c01580d504f204c41f8841b1f1a145c4e2849d138e0f943208f6a88373b3c79c86ab07d33e443098d8a82633ce467f808b02623e3428b8683138504c6355841b1f21022e0458d871f2a00ac79c828b02623e3422386b30d6e0fa4a468f850bde24b4250869f15490fa60458d871f2a3ce414581311f1a111c53782af0d6e17fc35984b1020e33fc09e8029058202fc77487850466409c52e897b040618dc1ed8f84826312c4098861719fd04c624c84b1020e022c6c38f951e720a2c2e283e907e2222c7c284111f2208fc09886c51b750fa60458d871f2a0fa43f645c59b0e00a47ca8f3905163b3c11c8a1709fb1f1c3c388431b7604c60988e7a89633ce40458d871f2a12c47c68517088e2712258c4b119fe3ce40458d871f2a13f415794b11f0a249431944fd896233fc0458d871f2a3ce4145802b0b5226f4537810b089224546dd8f8509b65234a2844b18116361c7ca8f39051600a408a8821138a26f47c6844912360aac7c283f108223e442f3823f1e9e3ba415a86ae8117022c2fe808b28b200f479c8f95005616a406a80d1012e026415384fd081a3e3428b89c5093a4b2c4e3408b9e723e5467f85c52442011c78584df011618ec7c8823f1fba12c231dc5c5008e18ec11596ea8c773e5479c8cff0b8a488478584df008e022c2ce8f8d020e3f746dd86b305823ba402a898105b60fc43f287e10ef640b4039800318c9022e01585a901a2022c0498dbb021e014c4a787db205a1e3c3f080e303720b741c98bf88b8b33fc79c8f951d9e00b411c828908761f1c406877d0c76167479c85c507e227665b384b08c7733fc7ca8f391d9e0a2411c843b0f92211c3e3877d101a00b406a82a7012e03440248f8512f63e3431d8f970d523e44b7d823116ce23fa4eac2c11b7518ee67f8289047210ec3e187e30f82411c31d49d180fe3ba24dacf391e1637d4a6549b38bd61844118886310ca411c3e1821900023eb24d7d4db00063eb202dc29b1e1609e4a468f8500b6))) (q (ReplayFast.packedGroup 6 0x11747c280351e7210fc1378f910476256c30787c10f8e411c3c39069017a36ec002808f1e160864376426f811600ac2328e971d9e361c22e8f85006a016c79c843f083a1e0c3e087c7208e1e1c83480bd1b7600140478f0b05663ba411694cc846f1e1c05d41ed85763c2a045c1ed01161ada10ac86f1b75022e7ca81ed1f22179c79c808b00b600ac21f82671b0e0a2c13782151f2e08dc77482350c2202dc78582bb1b760d26085947e846f010402e8243046d08567ca802b00b6022c0f682671b0e09bc79c828b1f2210fc6eb886d10e6411c3c383491dd208d410a4349808200ac21f805d0486097c0418dbb020e023405d426f80b63ce4492891084cf3e547c88267026a179c79c843f04de3ba411a8611016e3c2c1498f67049a1452137c04100ba090c264808284cf09e441684de84bf01643d5423789a2020a0f6c05b20be022a0b3c1190066453c4ad41319e1602de31f93a30fa5022e7ca8f3901163e340158ecf051217c421f80b71dd208b40768f9701ee36ec15d8f0b0c7e19844368871205a1f1463280030f6103de089885f05b64124a5240ed845a0a242f894f110da21c482387c5299a00043d840b79f2a3ce476782890be200ac21f80b705820ad46dd8f0b0c7e40544a740b78d66022e7ca8f391d9e00ac21f808b1b0e02dc77480ed1f2208ec80f863d0c7e3e5c15a8f0a816f00cc79c82890be200ac21f822d0f621f043e387c9205a1e1c3b98b65016d03b602d841d00ba092c7b3830129065bf205bd06929e22562045cf951e723b3c14485f100b600ac21f845f1f0a00ec0458f9104761ec444987c909d61dcc331872b0d964cda045cecf00763e5479c82890be201ec774822d0f621f043e49047205a1dcca788f9701163c2c6328005299d022e15d94d31b7501ee02e824b130d016e79c802b087e33fc02d807b01ee03b47c6811b0262361c6c1808b1f2208fc1ff80b71b760acc7ff8ee8816f00a404696d12c4602da045ccff00563ce402d807b01ee09e40768f8d0262361c0148d83023610fc2998ee900aa08cc0458f97057636ec04680b702ce1e12045c23300aa00ac0988d872d0e1f443be899f07f63e1404590208263046c21f846b0caa3e14115802f07f604c47c885e91e9e3ba41208f6681db24e401584651b0e11747c2825f01d903de03d805b19fe3ce4015843f01ee3e3408d81ed1b0e00a405f87850f021db43bd902d046e099c7c8823f07fe267c362891c84cf01ec015805b1e7233fc07b81ed1b0e00a421f8f8d023602fc3c2876d0f0240b435282379b0e33fc79c8f972d0e3ba43d18f971e7233fc7c6811b052a0acc6dd813d2d1e11f44fc41ed99fe03dc7c6811b005610fc23582a10caa3e141fd8131085629b2098c02f04560914774805500e61ddc3bc904710120f0c2e0821881ef00ac21f845d08ca3e146c3802f022a02fc3c2902728f203b63558f9080f7016c67f8f39005610fc7ca807b1b0e00a41458115017e1e143c087890eda40b43b98b651e1603b43598d87051600a4015843f022a02fc3c487730f021e143b6902d16ca3c2ca5282b51dd208cca68887c81db10fc14580ed1f2e0aec6dd8053056a3ba4119821281db53c4b438dd70bde3ba47c88f850c360914208970680f73e5402d8cff1e7201ec13c84df01ee3e3407682b51dd25ddc7c881eb297e08da076ccff01ee3e3408d802b087e3e5c0769021045604c47c885e707fe53644318869208e20c4b43971d13a104c66a78f6681ef33fc015843f08be3e140768f97056a3ba44c497771f2103b67c285ef19fe00ac21f97771f2208fcb7d947901c75444a6c407b80f6038c35b977700b5038e79c8cff00f63e3408d8f9500b600ac06582931e161acc35b80ed1b76014c4a780911fba1f6c81682330f1e1f8434e8ee901c60b744e782bf163903b602d8cff1e720b0477482331376022e1278f6680f73e5402d8cff1e7200ac21f845f1f0a17bc03d97771f2208fcb7d8ccb28f101ee015845f1f0a17bc02d8cff087e0a4c785863f00f63e44405947880f7016c0158f3919fe0d2422f8f850bde10fca78886d10e2411c813968728f23ba47c882452031016e67f8f39005610fc767802d0472016c03d8d871d2e045405f87870fce2daa03dcf391d9e08e4016843f08ca11ac7c68f85023617dc1fd8817078637d4407877f16ce01cc6dd80550dd9016e015843f1e723e5476785f1051233fc01682390f621f243b994f11f2e1f04816904700f636ec029894f00b63c2a03dcecf1e720a2467f8239005a1ec43e0904705822ddc774405b856a084c774402b81ee022c0158f3900b61814020807b01da3e3428b81ed0262083403e89c5093a1ad434f89c68263016c09880ed01ee022c0f683f11b0e3ce403d8f911f1a145c0208279052a3c2c04785c3045657620f6c1311b0e03b47c6807b1f22016c07b903504ce3e141fc8a98826303b403d805b01ee022c150865507d201f406a40ed80f63e4407b805b0082022c30294b11f0a17a409883f101da1a9c1068f970456090c307862d1dd2218c823821481db04c41f880f700b652c47c2808b01da361c01a807b1f2217a41d98499005609e414a81ec8263022c02d8605026203dc0208231841a09347b34131811603dc02d80ed1b0e0a54785808f04f252c47c2803500f63e4401585a90d4e) (q (ReplayFast.packedGroup 6 0x1626f8f39000201847748003045600147c881eb00b6085467f400589be3c2c79c8ee91f2a000c31f800100c208ac16c83150fca1f843f18dbb0f8a1db4816884b10de024c1318cff000a10ec10c8ecf294a011c21f80d681db3ba47ca8003045603b47c886111e7203dc6c3828b000201848174349869236ec00080610887110c67f40f781da000c11585c30a2e03dc35b45178b8603b47c88f951e7200040308ee9000608ac767828900b636ec09385168b8703b47c88f39000201847748003045633fc12c81eb0262041c7898dbb05761aba0f5cf390002018426f81ea805f3ce400080611f2a3c2c26f863f005d03b600080611e723ba47ca80ed1b0e0a2c001822b01de0abc1288cff046e3e5c15586a91cf63a740f340ed80063ce47748f95062a36ec076825119fe01542e182cf0261170e79c800100c208ac26f904105b1170609586b281db3e547748f39062a36ec000806104563b3c14480ef054e144467f9459087e0aec0768f968a230a240008061088708dc4174315800201841158057062a3b3c1288cff021e410416f43158002018414485f105b21f943f187c50eda212ca5b81e929a233fc7c294a5087e5232170c24d16d1097e6db827f1b4d085e09993f082df3ebcb43415d808e43dc0b089028263025c149939080bb12fc798400380063ba2017c10f2959000e79c8f9500063e4435b86af0c2208d4017805d01ee361c145851505560aec6a28dba81ef099c10b405d9e7208d47ca800100c23b3c1448515054e0aec6dd805ba086348a017cf3900063e4411a8f950bce184435b8cff00b60174083815d09a240d47c296fb005d01760018f910d6e184479c823500b633fc02a8f950002018402e8d87022a0a2c17087e50eda496a02ecf391f2208d47ca85e70c221adc02e83f1099218b491088471e16137c288405d808e3ce47c882351f2a179c308805d1b764c6c4b68279052610fc098405d846a01744b4405b99fe3e542f38f39000201847678289005a362c28a92af0f920abc08788471b7618b44a596fa80073ce47ca800100c205bc2e0800319fe016c30a86a9082e3e347c2844301ee36ec7ca8f390b821aa47c68615082e3e1482f85151f2a3b3c157898307e254e202dcf951e72170428a800100c21acc7cb841d2b7e36ec12f953900820aba001c5c10a2a015411b8f970d523e3408d82e10fca1f843e2877b205a10ec767831507e2016c0398d8700060a4c6328f0a8b8309e414582891b0e5404767416f82de3ce2017c02f1e9d07ae82181ea8b5b09e4067459d8abe1d3a299c561254d145e0f38e7a8a2318fc3e944fd89fa3e041ff8cf889fb0fe41fd8cfc87d3090c12083e8897f04446d443db80da2a8a137c3db04dd12862c88e90888f05c48604445a582074a20fc2b90de1106e81385f287d3542c1d343db823604546bf43c386321bcc77643158c2a17fc31c430b9b4636bc1788d9a82cf059c67d811319710c260c08314817f24c42919476817702ec00180be84df32bc08c8d028497046c7394237a0865a1a079c61b06120c2c079423187e20f6a0f6c3fd10b9059e08d810f1b69039e09483ae81c707d47fc96e281171e143b681ea80bb10fc22f89891f09016e1f890270ef630444cf8f8508223e3201dc60f19fe10fc2358f852df617a466094788057014c08880e48003016c04580e30082181400082790461000679c81ed1f1a01747c880e30076022c02d802b087e00046c3811901ce3c2c04780bb0f021e1c81687e710ae0b6c11a8ee91ece0afc180872081cf18140208295057608346dd82430f39000621f846b0caa3e1411582430bd20fe477486110c5a218c43290471012086400083c281c700ec0f68f8d011600ac767805d1f22038c74b8df5056a0aec2358ee91b763e141fc8bac81c73b3c79c805d1f2208ec0f68f8d011600ac21f816680bb022c352803b83da3e34045805b0056377c0738279007653f435a403b84f23e5c79c843f193a32847678e971bea11ac7c2803b0bee01747c8823b07f2038c1e1405d88da116c845833900ba21bc166405d8bf207d402e82b304dd039e0f68f9701ce1ad40f68f8d0116016c79c802b087e3adca7e8f0b0542190c6c394a10232023c11b87da81cf07b47c6808b1e7200ac21f8ecf01ce3e4411d816782ce361c23589951f09039e76781ed1f1a3ce47cb824b1b76044c07397171dd1039e767824b011617e407382cb060e3d9a073c05b00ba07cc7cb8f391b7607b47c6847d0226377c045802b087e0ac47be826f1b0e023405d87810f0e1e2c42287e701ce1a2c1b282dc84df00f48459063097d092e0f68f8d1e723e5c045805b005610fc1258ee9045a0fa46c3846b04de3e14785881707e2268a1f4c0330232352c05f426f853614541298f66849707b46ef8f970116016c015843f193a32841598f0b0496361c019826e8497092c0f9803d012654e40c0840f083e14ec33386f32d5907b602d81ed011601041f4841584f256d21f4c08b1272022c0f6860500b6010401584651b0e11747c28035087e09bc7858295046109be0478511017907b6045802b08ca361c22e8f85006a3ce421f8ecf1d2e17dc0f687850f8a409ca42878283db09bc7cb808b0056119474b8d8708ba3e1401a8f39087e41a405e8dbb011e07b2137c08b0056119474b8ecf1b0e) (ReplayFast.packedGroup 6 0xe64b41920687d31b440ad91a8824710dc062812285631ba403482b115190f062d480e500750d261bf8a9681cb42fc07243158afe2042170c36714050b6638486e9246d0b5e86f8356857b018485f8a4c85631b348ae8585278109be42486c30dfd099e2c2819a846f0184b3089b88467138c2d08c0128623a6483f870b177d08660308ac121aa29420b7c113023232a2079c1171a1903961bf8a94811b16041e040738b7214dc4db403b823a2a42001c5812735000601d8cff000201840018f3902de01cc11c823f1d9e3e4432a861b0d4a1aac6c38f971f1a016c0468dbb05663c2c6c186430fae5282046c60500c2014c046847d01ca1e443c588330fc20b7405984af07e218e2039c16f1e7200ec67f800100c2000c0398dbb05823e5c10c8107022a046c6c38f8d08ca195406a86ab1d9e09e414d8f910bd603cc785421985823e5c79c800100c2000c15982bd1e160e9ca5a82df0602361c3f093c70e4237d43f7407382de3ce467f800100c2000c08782191f2e0ac416f87e50fc21f143bd878b00e63e4449d96c304663b3c0168d8b16ce0b641334233852a4082039c053000617e43558f8d08fa01cc07283f107f602347c28d8708d64c5210cc10f00a6000403080030d4e1a947c68f9107fe01cc3be87e705bd05be79c8cff00020184001822b02de08cc7cb8219020e045408d8d871f1a11944a580d50d563e1413c829b05423e442f48f0b01e63b3a10cc03b02de33fc10c826f1f2108ce0b782c1007505be1158f39007633fc0008061000636ec087816f1f2208cc7cb86b51276117416f82370fca1f143bd82d71d9e00b44ad8b671b0e0b661f8869485af013cb6542339b763ce4087823302df08ac00186a502de3e5a161c17125850ac679c80031e1626d4a5a86551b0d09be79c823f0002018415982bd05be0e9c3f282410f8a3b3c6fa8d8a846f3ce400080611e1626d404882d7048209e46c18b81075d08ce79c8f91047e000403082b507d237d476788751b15086601d8249057a0e9a0b7c24504920e9c15889b480773ba467f800100c2000c79c823302de3e4410c8f970d6a5a1c11b904704f21f8416f81151b0e39ec01d8b8084333ba467f8f3902de3e44308823300aa000403080030d4e3e3408d8f131b7609bc10c416f8466000403080030d4a1aac7cb816f1f19086682a821884df0aec6fa93c71b0501ce001899f00e6361c01686551d9d099e13c8cff1b0e3a5cb6890212df505be08d816e83a313f40e842638b92098a132c8090fc5098e2e9867e805f00bc253849d1779072e0e588f083d71a8c00381f5083d07467c38cfb07fa3dfa076c1d101da07aa107c041041d072e030896a82f305e40e54215876e0ee424841d183a2343a0f5cda9021a3cc20e8cd65022635fa090c013251903de24480a081db04640858db480ff0e1c166407b812e45da02ecd1f1afa13b46c2405b84de33ac6b281171e6100be5e0849b17a5000e001821b000600bc15a8003005e01fc7ca8003005e016c79c8f970002018402e82931b0e01ec3e78f8480bb3ce40008061056640846dd8f8500ba01ee2f7828b021634fc82482dc80b7016c10d800280b73b3c7ca8f39051200bc001805b0a2a0abc7ca8f390be20a2415a800100c201ea02dc05b1d9e3ce415a8239047633fc7c882b107561acc073c41d22ad016e7678f951e720a2415a800100c203bc1578f951e720a242f8800100c2016c03dc6af0d660acc5d3807b1b763e1467f810f1e75016e79c8239047633fc7c8807b0d6500be001805b01ce08ac0768243048233fc1d3802f057a36ea076c0e70456016c7ca8f0b000201840018ecf050617c479c80f301da3e5a079c2d90fca1f843e2902d135d03b60768247057e0e9a076c22b19fe00bc4ea40e789be3ce40768f0b000201847ca800301ee0aac07980e681ef3ce47ca863f000201848108f850bde03dc1608dbb129e1da43ee902d1b0e1dcc3f0866105ba10fc08380d481ef40847c28f950d5e54043b48d8681db016c7ca8f0b0002000c76782831e720a9c28a823904763d9c67f8f9106ea186c18084170e423e14132974880b7000c10d8f0b000201847ca800300b63ce426f80ef055603b4079c2c11b76253c81687e105b20b74087811319fe3e343548267081903b602d800301cf3d9c6508c9d0d5e1acc2ff80f280bb51c46c3405b800201847858f951d9e0a0c15380ee80af059c02e8cea800b002400980ce8007000c11580011f2a3ba403080ed1e7200140738d870516015c7c8805b1b7603dc170834880af3e5479c8d870456015c6dd80f7049e2da207bcf951e72361c145800100c20484767405785160004030822b00ae410482c40e79e7200040308ee91f2a08ac0738f9101ee36ec0e881eb0262049c22141eb9f223ba41158ecf04b2049c01e89b307e24bca0e8c22b1dd23ce47c880f71b7609e4144886f1d9e33fc663871081ef00040308f1300b6043c089827919fe20b47c640e79f2a3ce411583151b76039c767851119fe094c5b440e78262093c07340059e7200040308f95000608ac78584df0c7e00146c3905b2a25001626f8f0b1e7200040308ee91f2a000c11580051f2218442f381eb00b602dc67f81d11b75001600282a71dd23ce426f80ed00020184001822b04a2093c67f83a7005e08dc6dd82c31f2d)))) (q (q (ReplayFast.packedGroup 6 0x3bc06a803b016230c48758ad10a7a403c23381dd1aa206948e0817f070622d432780f70c3a3584a188283174a365a08fc11f00c2041c00b8125051e07ac3ca8ab5098255a411941eb80c206640f54233a1d62aea0f5ca49189a2a92092c11f00c2005c0f5835100de04941698ab5073659041f487fc83d72acc55584c12ad243ac55c412580c2041c00b80d500de0b4c1cd87fd10920af4552964120f2066a08fc01703d608cc395835100de0b4c1cd87ff0f32047c16987950162049208fc71d07e2246408f86c30a7a403c835411f87361ff43ff83990f32470406d811e8467018400b82330aea162c1718ac12d0645d455d42e38dd209bc56b84368467005c0f5835d00c2041c119828f05c61e5452991c101b62e644148849089e4572171c3f108f6041c2d086e90e1209bc271853d1c9225f48e0838301b6121c34083f100da56847298cf684df099c16c423388f6001c030810711ea2b0455582190dd229dc0d291c102fe2ae406d80fb0a7a2e64119826f105107ae0308107002e07ac395835100de0354169923315320af60588d6c83d711ec0038107002e07ac5a2916d09a607742c582bd093e0b8c36f84d322da15842af855b0a8216840bf8383106e492cb9b8b7911561992171c2bd00c2041c06a8d910be602c453c90bf079d0af60308aab155a42fc0cd41eb80c22a645518aa10333161416c4189833a29ea072c3652ca641e200bc0e5002e4f940eb81db099e43ac0c48061023a06641aa867d0196167421686c3233e3f940cb8ae0833316a48b280628313039400b83cd0a4a4f940eb81db099e43ac7e7818906aa19f406584730b3a40cc216860703d60af401d84dd03310af622182bc83d7032c33e926f03d60aa215eca89157656f45294189802e133c875816501ca1cac1e685270a4a4f940eb81db1f9e5d5c03782bd00762914545815b0da2167c0b8923103110af638e9181057a0b8c86a8aba85c70b8c36190f885c74b7cb41888f2f0e0d7c3cf87eb05f20bec53382e31c1d0af62f88a5302b61b443078e1d0d021cfc3594199a7ca075c0ed8a4502e2167c7e78a8b14f6171c54b94ff0dd21c4c3dc87bf0a3a22a41f1875b09062a3a072c01727ca076c1ab83cd0a4a075c26790eb0b5203948c0815382a600ec08e85f1157623a4476819882a74b542c086cb02a6291415e8a5281cb10dc8b280e489071a0405f4475956601845ea444195e601845284437823a2ae2072c21901ca2f8a20fc69f017d0ffe9bf837287b716a40314017802e4eac409853d031602e41d182ed8dbe0594757415382e24ada00bc0170b1a3f3c4098675099a14f40a9843308e9054e9d58017099a2694409853d0a4a16347e782ed00760f6c1ff867502ae054c41f87b3241e06b40cb80a5170e2e2c23983bb14060f8c03684a3218d054e33a8c0702a60eec4d343ff807619d4b96911d0e3a03bc0b28b210d86055c0a9883f0eea1ecc0d680ad0b722874374818d1d6211041ff828d1c290f6e54589c1151e128c4e08a8b00da19d40b28ebd083d0bb600b82ed275613344d283db244610321edc017275613344d288130a4a44041768061275613344d288130a7a412c7e783c1086e43c41ed8a82886f01b403088130a7a133433a8ab509460594b41841f997e37f449a86b687b73f3c1e088130a7a149c29284cd0cea1cac2c683db072a0e6c1af82d32d261adc359854308ea01bc349856d0ade10b40e985fb058238ac2f243db80da018433a87f90ffa439c424913322c6063428d903f0e061b0c276862321f2414c356870709461a043a98ab48783018420f42eda75613344d288130a7a149c292851f209619d4395858d1f9e5cb4a94911d0e3a01bc21b8b210d860bb40b280610782273c2dc89dd0dd2056c70b84f507f6330a1e0c16500c20b4c48c8aa32d062ad41ed84a3197d0bb68f68612802f005c9d5881321fe077200bc58d05da0d5c00b84cd21d600ec9d581dd1f9e0f0454b8be3143a2f145eb9113230e128c1f18553106a2094bc784828783005c26690eb07810dce2d4806885db12d4a3b85bd0a460dcc0ee40179026148c5918017099a01847e7861705da0d5a30bcaa3139e1e5c55a42eda75607740d28fcf00c2133400b86171026149c875904b0b1a0d7433c862d06d211d4359856d070e09a4b9b834b0c3e3bb417688528c5b0c7485f8b3319ed187e33c80cd08e640cc4d04617954227343cb8ab2802f204c29393ab03ba1334875904b0b1a3f3c00b4359a5fe4b4200bc61706b219e49768475010215bc00a801720d9185e0d2835d0cf24bb40408015002e35aa309c59d25da020400a885280bf017c7fe42678b02099a307c6e915ae1b4486545fdaa5a42ec44c851b26ad17d633d8a428be7066c72d8a728be32bbc0308a4c8bdf018452145e9940601844df45c593ae01844dc45c395d6018452345b9942201844e14583ab8249122a6c19115c11206ad48a8687c30f842404517ae36398c17b8e22847b332472b823d1c410c8e389832285c30b844eb45118dc624ba27ecbe715e505f6a00817c895f0d942c14491866a43ea0ccc365033215348b0448980c20e4c4f5847da1e229fa1ccd133109201841f4839920f22932221c06121e24354521441f954610768788a7c87d344cc424806107d22aea206c061139e43c44df439980c2) (q (ReplayFast.packedGroup 6 0xfde3669426840f15ec47e95750ca60544b4182070dba0fda32dd69f1621194e32989ce847308f411d823919a5081e07894152a96081c9d7465380d619021fbc269285a142c3e783f68c8305c43d3924e87ef142c88c93af2856180c29f83f68c7b02748c89281162e2ba230fc28b1e61140e22d92c48917062c04e815f22425ccc44a4437aea6545428141b383660aba1bcd0651e7105f61bd817c813b02742d4837903ce018486f886102fe05542be87a123222144501884922661fcc8d48507023a1b0c0368593170e0e2c1e8437199b2397c08a8d3c813b4dfc04e837106ee18f21b8c09d02aa0ddc1bc857d0f4246444278851216644cc245937106e219dc3a386c32b090dc60aa8cdb06e21b249ad437193ce563c4f9416d9bea30ac74b409d86f6187c94081550f42213c8598379086e1b241e7834d04d20d0448687250abe511442891332742171c0d2884d21ce05fc8e082e70aaa02741b88b42813b0d34a228269063605b4ab8809d16f22f221b8c34d121a1c1c1bd94450b8e4dec374818b06e21d4a21bc7a110a244cc0aa8849109a20942be8a3d2382036c21b937b272646a40c5818d2776146436180650c464ab482b8a2b13de445c2d78a2286e31a041b8461f8f4221448998379250219040aa919127422c9c30f818c813b0d34a22818b02ca1b7c4638a372a4e0272320d191141918f61a781a50e3a0d1c2d387a1109e3fb48ed818b0c9e5274b6280a086e3470407f817f06e20d3448682692b42157c3928341044e086c1738b792eca11fca2682a6813b081404e463b807e4012319d295031518b607a838705950de63d0884f21663f142be85a906f1187e032806d2b162e72257c08700010f362bd83cc8383127c0e042e1895e0b821dfc3bf21c1039624d80e483db08fc0f6461d80c258b20f7c01703dd00e600b80388c2f005c1d745f1831617c2309c1270ed5183e00b91ce8be7005c45945ed88d61a522e3c5e30ec1167e59c8ba88b3b01d494543bf921e0efa242c579090900e6b178038851f0e4c147457f86a23b522b6c58b1c011556081800716c1154e39393508aa3129c508454b939a29441b386e9113e5afc44185791566036c5af8aaa8a672acca2e8aaa8a3b19e406584d10a6505ce34f817289eb23cc030896e89df294c0308af481530e4c05444cf80c22a2225ac2791316578c3ac449184f253f44c587d510de1a941644483a1b63c947cd44818ca6196c647444f95e20184527444397c601845604437820628ba216d5a914a110666f88f3d09da3d12054c7310151100e25684ab17750fa60dc975487b70a1c71743cd9fc254da1e0c5ed1d1d0e6e1438e30873335ec796828b1ef10e0e959851485f719746ca40e5877a15fc07242f98e7e3d1a171c6a32c250af674284491d1d005e9b78016856343ac0c54281a396592435b423787020d2a0e0c0e103821e4c05896a68433304c65941f98e121c4c54341b78ffa558a0bbd1cb2c921ab20a9c49b0b36206c7ef401786e6005a08fc3bd02ae06dc60340e587c641ea00bc0e5023e005c0a980b915a2062c8bf89c52bf2273a0a9c0e5023e005c0a981af138a0a044e7415381ca005c36f8153046e2b020a9c18b0dd208649e28aaa81cb047c00b817701ca054c2c797051c9207e44f59569157507e637481f9151a4f1454841f98dd207e449e8a4709de29320fcd0d51491054e00b811f02ee03940fc840302a508de36682b081cb27144dc89cf13820d943748237139a163c26a849901ca103486b839513ba1c742aa854b0aa21fecb1b881d0d863a64aa1874482ef047c5f38017138a273c0bb8281833227320bbc9c1139e1ba400b89c50b42163c9e289dd0a7a10340d2871d06a205dc4de84670a7a1c7480790eb09c6163c00b85a12466130483584910d861cfc500859884330e4c85f8a9083f3086454a411f87b6047a092d2851601047e08f812515a2076414081f9057a0d342c290eb09a60b8c260858505f22c64387819d12a22ad217cca812f0629f2171ca4314a61ba49d342bd802e041c08f812515a203540fc828103b2162c29e90eb09a6130415e865d0162365c9358ba520d50af65208a712f0629b20fcc11f024a0a0456880b907460764083801703f23cb4366834d1ef603546028a6f174a436a140cad1017207645288ac109022b4400b83a30b1643ac27181070b420d3406a8c0500de263c19984c1092107e65568aab14922c6453f4125823e041c00b812505021cac1a9816501aa01bc0c580b10da2056c20c8d2703f21cfca9f428186e6047c0c582810dbe2b0436582b182ca5a0c70e4281823e062c37493c5024b0dcc00b819b023e041c092858f017205949d48a9902b601b45a84125802e2ab400b819b217e2aaa08fc1250b1e0a0408f8107002e16842d482b104f2018c54b8a8d14f61ba438993c50076138c29e9233151625f451a806d080a33dc659964119de2a3c729810b19ce539c24342b1823e0d52140c11f002e04941aa810709120ac456881dd24660f040368a3512fa14f427185a1196633dc18e86772c82341c7298cef08920a040858d010e7232ec81a81c50552028432742b180c248cc1e08a77157607ae8788a82824b0d5c08fc11f002e16a409282b100c62a5a092c11f020e005c2d085a900c6237c46e8a8d152a163c38e83512ad2) (ReplayFast.packedGroup 6 0x86651f8a572b52299a103c7f30315039e07380091bd5056689988492e7503eeb288219021e045468940e781ce03ec00b946a81f703ec246936f02b20f4455e415981f6123431e89cd150e4dbc56080e70012081c374937b02fe0ddc0c5821b248a056418b814b05d63eec292810311f62acc2ba8591094a42bc9de86230d86415c2848de129623dca103c54b1581060e0348abc81f703ec00b946b01cd03ee07d937f091a0f4207dc18326fe039c10389cb157e1ba4366837701f62a148ae93a7284e21fc2a485850d02209455492890cf22b745f280db15625d0c54f4207a6fe131c0c180fb869a03ea0c1d37f0306293c55f848d033f2c645424183a6fe123426340e781ce067c309862903b22b2c00b855906ea2d0cad48b2704d24fb410382e905ce060a314c19f0c2629940738b3f013a077a309c3750c2618a49bf862b013a0dfa315c1df01cd18a61ba86290c27005c3094629833e4dfc5318519a386299a0c1c1832872062a246c0090e51067e315834d033e4dfc1e8419f8c56005c07381df0b4e0d34004937f0c5201ac67b8087090e067c55f8abd23de1b34374818b1ef6509c9d3853f0d0215d475287af0919067e3158017069a4dfc24380e703be00241cf817f0c5201ac67b80871e5a48d49ee8ab30fe612940c585b11ee6067c4268851099235ec41291331556042c8fc85192c65121e2438a848c53273432f89ce8c2700241d345598012266a0cfc0872e22184c9f8819f03a503fe4df8629139d03ee8e080ff01f6171c004837502fe08bcadd847727da0b9c2ac465fa386272a32dc8492c5518ae00493488ab309a45bc80250eaa011c1534451a7ba2a22073c00901ce5b64315801708a218f4b4f8b3e88a318ac00b800901ce5b64228454f941628ecad489de81cf153c9bf800901ce18f42ac454f8012185c00496e701ce4dfc32d806b0a9e198432f454f9582153c54346618af619049ee8a428cb726fc4dc89cd139653ac4e7465380c639ea315c0090751156603183a881cf5b64004c0e700120ffe0d781650316005c02886df0da2056c704400981ce0144004423d94ae299c7e295a9147d00269bf8009047a0f4631e8068847b039c7e2823d26fe0d4c55e8abf1632293a1a9d3dd07a108f60048a8500122a1c9bf823c81cf0d4c1ff831b06a6039c0048a5726fe299c37481ef2ada28fa1a9c3530a0e0d4c004863d013a194a1a9c0e706a60c6c53143538636039c00488cf119a295c9bf8a6727ba4dec532818b06a619dc2c987472eba1b0c36c942526be150c4448499221a16c22abcb171589144e929806888a3295c53293dd14c505ce2ab86ae81cf039c0b9851306e5088e04e806882e705cc07381ef0a260d4c00486770be648cc3a387070d86156431584510dd245cc37f868110fe1acc87384c12b0e292c1118a4688a3294c551817108a2335a315c9cf1372270c31586fc8ab32a2452195d714f9039e0b983530456196c1bb83ab02fe002433b85590e8e339423f81d305761acc35785c704da0acc9c680e7133a0c6435e82ef001a56c4226465b82e6194e1a981df2a3518a6ad489b88a27494c0b9c51307fe05ca2d7c5a906fd156600e800f03e207d4af080d10cf20a9a2a7ca51262e05c4ad6451382e600240f7837526de144c1e8854f002e08ac3668f7d1f320d9c36f89b90b1601ac8b68f9c8a9f005c11589cf14a601aca608cff01b6038404389411569144e4df8a871512290cb15817108a10f462168ac082e705cc1e88507a6fe01a20cfc56f033d0f460b98009157a272c54286cd26fe2afc3748b19284e4d7c9d38a4f0d022204443858521a24004554872f0cb22b7455891af153e13243594173801218f49bf8513150e2b044e686e900d655b48da8a51031605cc1d183d10af22aac56e8ab3094a16c442891330c520634a2f8aa087a301ac2d78507249e2a840a888510a7e47644248aab26be12ac3618cff1f1a104c284417382fe1ba48da818b06ea15640b98ab3094a16c442888490c524d7c55086c307a1144e004863d098f4f7411e4487950e08f68e18a88847737746f9823b1c3108e611e8239198a08fc7144451a13247e2004c4510011113628984872e0211321fbca6726f6298a103ca6521522b2a004c34d06de09a4a16820724ae0d341b782690682081c18d94ef12160ba4180834d06de09a4162898520c23bb41fb867300121d542a784c701a1146e6848d0109da330a289c48719c208b4673448799de5c04759448588ba2bf21fbc26916da5682103d1c5040e01a410391c5157a2afc134834d07ed081e10391c50636144c04e91c30dd206949f589cd069a24343838269227e4704a4e890b0fe6036c5598681031612142438aab033e2a82289c1a527d602745608a67139e54dc4288849226647e428d915c840f0d348e28269040e0dfc55f8abd07ef242c34083f6840f4714103848b0afa0d341b78269068250b418d890b06021a0416280db0a260b0c56585af02aa2becac2853f1321144e32985130f41194e32d87a12e824b0a103d1c50636081c53391c314c9081e1a6836f04d20d048e2820715822944374817124922a84485830106060c1434082c526f6036c0c595a523922acc2428aaa840f0d341b782690682471418d890b05ce0c041748681058a081c1fb8a52840f0dbc1a69061040e))) (q (ReplayFast.packedGroup 6 0x204c4be8cfe8307060c0c3c0ef26fe061c037872b0b5d061e0c180ef00de29e43748171163229a40c385152492564c536418786da01bc395853d0636086c2638257183a09520c1c0610306061c0cfd1d114f1061e037806114d20d848f04183acc201ba0bdc18b01de0184539415d97960184554412580c22a9207bc1f504e1039e0348a62814f4e14b12406b8012014421c4005800a029c073831b00d618f40ae80f706f200241e782d11f8a273207bc00500d6029c31e8a8726fe0d4a035c0a7001203dc035809d162e4644567406ba4a603dc053800914f229a4ad48a411f8a002407b925314f2039c0538a692b5229040bf85a726f6062c2c9831b11a6234428a85a9137a01ac09283a3095e06fc2c984e30a7e2c7c9258e46824b336481d863b010d03de0bd817f06ee029c073831b24a6049402883790b5203dc0c5818705a20fda07bc0090b26485407b8e31214609ec14484b51c96422c747417b814e039c18d9253024a16a402881df01fe397c1688218824b18cc2c98009242a03dc04e8e3103f646442ab40f780120e8c0b640e79bd6039c053800906b603dc1bb937081ef0014053863d150e00241ad842d13362b02073d37f014e18f40028a6500120d6c1e780e7139a0b4479140e7814e18f40028a8700120d6c56083290859029e07b80510012039c053831b06da19340bd40e7814e0c6c0bd80f701ce160c053c005001216a4053815d03065db460b81250001060e00280a702ba00241e780f706da067c1d194451bea328474b8c6b026e04cc2268301044a0ad411382751392462c35986b50bf219fc31c81bd22a5029e0028009079e0db41d380a728c6305c10486af03062822053c36d074e0eb400280f700120f3c0ae817b0a1239f40538139026612040c1864b0b121ad2092c3a3024905ee176818a82bb05ec53240f786da0cc40ae834f2d8a4dc41a7800919b6035438e836d072616a41d58e972866077c4de818514de0d1c2d391c10c9e12ac07b8f8c830f4dec4e7415d86da0d040ae9371030e0c6c1b680092ae2131c1034187800a0c6c00483cf06da061a0aec005063600241e7836d074a1fccab8815d098e062a1a0c331000a273400483cf14ca07ec168806b1d665db46774331800a00242d4809d03be0cc49f983ce866302742d481df27e602742d481df06da0014198809d074a0c6c0bd83411ca10cc604e85a903be0db41c6809d000a0cc4832817b06830b4458b89e08663027430b417b813a2c5c565415d86da086c92294ed04ae0cb42484005800a062c7db884f1fda24aa073c31b06da55c4922825729da240417486350c6204b42cf4005a6fe0014004928101cd04968328cd9047e3a32038c15d01a900160928009000a01c4395835b2046518c0b5804714d50496038872b00120d6ca354005a6fe01c4395863d0b52121c0bd8fc50e560024038835b024a1c8c95580d5000a43dc04b85912a0e09dc97183d52ba6142a0bdc72b06a5049639580710c7a4dfc32c83cd08a101c639585a900e2132c8e0812502f60c6c23b957f0636002493b836d0e5616a4263853f2baa11e4a9b82e7048a213c28390d10b22149432c945482f7002493b91c10996437c1b688232046518ca3a8c170a7e0034283859102f611e41d186af05760d020bdd1c105821ac4a4e84da824b049403891c1001216a474b886f0001049603890df074647040d284cb0b4e0db427180090c561644092817b0906575423c8331058215cc22a86b2824b196429296b5113101c61b6800900e20c6c092872b0c9b55c426345258d9a1cba092c36d00e20c6c00485250249160e18d977c8ab349dc268933d0d6e18d48284341868250b417385828a4b4dc40c3c64d030d14662718591019255ea114cb7f1b09061e0c38480824b0db41c6807186da4dfc00485a90a4a049428c81fb00e20e8c767976d000101c628c953710a22124004822910465db429f8cd900e258ac55142298a32067e0fd8e30824b00242d4812503be0e8c0cf8000824b0de4271857b001208a48119475008e5134a9b8591109e434445381251b560a2c69e422986f200241d58c631c6209ec14482871c963a3c1148d3d06660cd48c19077162914961b6937f0012185c94083a7075a146429288232046518c10495d52d9e2822292cf2d1cfa3b1409982871af50c4e1428ef484531cac32f40a789c608a429085250a4e57540538b0706621562114c6670ce2164426895bb1202198406180c908d608a40c0910f2f2a0c4c991893326b9198633386710b221344add8481065a060c18786b50566186c4ce93970c720c4c89b910923b1197e1e68acc8c57002406a83a7090612045d28629865a3d421e6c7090799185e2d481df2ef9172e3919095255505ee86f91c10996002424180d502f637222c1d5c10a0d1566a319077090114261d68483026639f2283d44d126d131e93b85830b961422246d2771a81067ebb6866a83070cb48e340e7a38629e2004c4c7033e0024073805126fe060a0cfc55926fe123426380090c2e141c004819f149d185e55f9285161d131e0738051091a18f42638a8726fe2b047e280e700a210b2263c0e700a2123431e937f098d002607380090c27076c30b460f964a56a456445599f8a039a2a5c57d18f50f46994860e86eb007400780d12bc10d364e2809d1451) (q (ReplayFast.packedGroup 6 0x67e63888f8832b018447a418383ea060c39f83c0830707c40fb81699c6239941798e9482c71bdc0f981f7071e05fc18c40dd834a3c1a069c73309e1033e01085e103e217440fb81cb002e0e146fb80cf0dc2005c059800f003a43a487580d7026e0dd2059c1f503e257849e7806e81130a9c955806e80430224069839d01660d3c004806f03ea07c42408d8919c63ad406e80211d663bd4179828305f23d22010c1f503e23b4400b81f10042007449f827b06421cec22d8c6d18de255c46b8573013a06aa06ec1f503e207dc75c8efb04f63c82069c089016602e41a7800900de008400e81f3075a0ddc47381ab03ea07c400e84b518861f542818eb4816702240598009030502ce04495bb0746005c004835b000a437c47889ad250a244a044c1f503e2002403792ab01121784a1d80b2819f17842e88ad10dc102ce1c28fc081130144004806f03ea07c4007801d019e4f3a011c50108e1007e2af940c8033001c0fa938e8023096cb5c8254800f0edc0038b590032243c00380892c82164c2d183b50022007c06880b301a6008c39c80dd02d200241a884f503ce4c6404e816282d300442e7806f0422120206ec3b90032022400385a30166008c39c864f0b260ccc2e393188167004400f8019121e03442e780b300de084474b40b3800e0224b2080090b8e2fe2011c08900320ed400880231d8500660ca80b318d6089c06e800700220ee400c81e72a66020412b86fa82c7239415e8d3c81bb065406e8163016613d400383b708ca565410a868101b605a447b9537109a439c96d86a311f905a6030809d0586241a0b1c0890b22001c1da8b5a8167058c002800900de176c2e7867f290205a44d888f3131a19740598d9682d302241da8017185a07ba0b1c005001202240038011076e007c06e80cf055606bc479922b0ca503760448007076a0ee42c8821881a702242c980070b460ed400883b909ca1cfc96286e30a1502260ca8163000e0ee404480d3033e03744b9896712c61b2c4aa953312c1037603081690b8e058c04483b7000e2d642ef85cf0db603720b4c1630022008c00f801911ee1b2c47540dd83c63a52069c4f501130374479816901ba31ac00383b92a66067c044818b1f8e2392044c00900de177c2e781630db600442ed801f117602240cf80d30cfe25e405882fa82d3058c47b80dd801201bc0b1848b136203740c585df0b9e1b6c008802302d208448ed815f1072376c0da8897051a1cba0b1c2ad00c206540b184f5252a259a0b1c2ad032a058c0c5863300a2245c0c8800900de22fc0568d5e855b065415680110046007c00c88fd11d64dec4794195800e13040ca4163855a004400f816300120b4402880cf05c6027403188bf001201bc0568d8685c7001447942d182c6001c2c781d92769058e15682d109ea163c8d2816311fa237c87888da82c70b4427a82ed000e130c1138011004601844b3816305c50bb600380110772008c2f185551fa90b8e0ab8061002e004400c8961010201b465e42d1855a0044011801f0032027447e937b11d50ab638b9085000d0aae09b8129042909c6004848300dd095e03095f711c1089e45880611171086625b847083df1c8c03741bd94d60aac037419f800e12dc0cac69f1bbd061e14d9286830b0ab4750806e82f754dc42c8803072a2144424884f21a215ec8ae86cd06d6464a0bbd6ff1c6101be0bb806f00c206520bbc06f00c2089a077c36706464982037c06f02f603bc0bb8a4106ca0d840c28a7882ef05dc931817702f603bc0378a6906c60e4453c406f80de05ee0bd800514e9060e1b7835a82f705dc02883cf002e06bc0ed93ab02f62d8c1d78a6f0d960c6c1c1406f830629d4037817709b2005c7c6406f81de060c53a81bd14d207bc520806f030e5a2c0cf41efaec205da0dec18314ea05dc0de8a4103ae130c5b18a7109364eac53741bda15603ba0c1c0ef03065a5453c4183830606168b28a6883070c7c1aa8183093216a4077817707d229040c2961b079d06160bb88d311a2488c53c861924c227fc98f935f114a15d42a485790aee188c361882b14de05ec33a8715222e1d343408a6d1f4a54ac6ac8a70830743b4077417782ee29d40c18005037a078a0c1c18514f20b8c0c1418582ee29d40c28a41000a31c407741858dd205dc53a818311a2001486f80ef06aa29a41b191f322b615e41e783bf14dd05de4de81830d3e130405f84bb21d629bc536817b09520ef40bb8f9e83070864037818301de06141478a40830b061453c821900de42fc0c34185843226f40c286ef14d906160c3806f00da17f48e88a68830708640f7821914e226f40c18b632f0629020c1c9bd072608640c18184843329d410c8227800a03ba10cc9bd14ea29c425285b1109a439c9b78a7904324e74534421994e226f453a8219148206f486f4219a4e25b1cb5f868114f20d84b258a68840f36ec0e48f7c837b06f453a800503cd06f6030809d032b03bcb4f8513079d061e0bd8183030e06540eb81d90379065680984d9030606540dec0ef00c226f20c3c17b15a205ec0c1818713a629040ed806101dd061e0bd818702f601bc03090ab14d206f48b28a78837b4afc96f88a30d8644cc3e5907c8307060c0778061037a38f45364183837a2d8c0c1858b03b245b456941bd80da0fc4083853d002e) (ReplayFast.packedGroup 6 0x1fe26880f50cce199433481d5027a090c03f41d581ea07c426886670cca19840ea866903ae030c1c78ac28cc3134409f80c30cc119a626880f50cce199433486b321162882334c4d101ea04f424886b48ccf011c020813c8ccb197c10686638bfe1ac2330c1791de5197e302820d0549194e6b98d2905ea3662326cdf31e420bd47a445a3a4d609da003c5912932131421994072936168c1a38329000e599a13ccfb70daa450a0c2c56d05ce50c40b0943b2b8250640c2417584f205d231ec27915bd0bf613c82fc802309e400840f784f236c2037c0f700dd156613c8558891b09e424645cb84f2172a31dd28300dd18e69f6806e887310e403741b3836601ba242c48500dd0026004806e84c709e4131463384f24c120b6c27902d9147628e806e874309e41d0462b84f247b2091c12300dd186613c8b1480e309e4038407b84f201ea30bc27929f5115613c84548c1f09e497140e384f2038a306c279180917ce585806e8bcb206403745e38e0a01ba2f0cb0900dd177e4d0806e8bb72f2403745d184f22cea01cc03900dd173e581806e88ff11fc037436986d201ba2e3d3f900dd16be13c91fe8b5709e469c459f84f23ad22cec8bd00dd15fe2bf806e8b1309e4615458384f2306a2c0c2791a4915de13c96b88aaf09e46a3454f84f24e422a4c27910dd119e13c84668a8b09e487b434384f20d0a06cc27901b1149613c95e2874b0e94037451984f2557228ac279182d144e13c8cda8a1709e483a450984f22e92283c2792111140e13c947489eb09e482844f184f24172272c2792dc5136ead0806e899709e448143f384f20fca263cfdb00dd130e2f9806e896f582c03744b584f257b2257c2792b650db61b6806e892309e4a7e448b84f25402243c2792635114613c9462888b09e4420441984f242d21aec279223d0d5613c909a86a309e481042e584f24072157c66d00dd0a7e14f806e85430a840374203840601ba108c27904210a8e151806e853b0a7403742ad86a201ba149c29300dd0a5e14b806e85370a6c03740cd819a01ba14cc29900dd0a5614a806e85230a44037426d84da01ba135c26b00dd0316062806e841b09e410642a98cd201ba152c67900dd09de13c867e81af09e406b425584f209da11ec2af00dd0866154806e840b081403742158ce601ba105c2a500dd07ce13c835c830709e41aa40c1818201ba063c0c700dd05f600b8cdd0db23a62065c0cb00dd05d69718b4b1dee16447d8405d9c7654ec02e827d1bc613b4781416b81ba002466d40dd81720d3c06e816b26fe0014004806f00c638c40fd823c81bb0d3c05c816b001201bc9bf800501ba005c2a782e5030505ae004806f28c651c40b5963081bf02e4bbc40d58012014406a40dd82ea0d3c05c80dd01be00247e280d50b5600840be8045009251c439f94a7055a062a0bac34f0172037406f800928e207ca06fc009012e3f1497180de81bb0d3c004806f02ea4084a31820b20465574a3a816b1a361734006818b05de037420c8219042a3fa417a827d143d05d61a780b904aa0024037875900120dec0ba425581720a120ced53b00ba0a2c7038f8309da3e4a077c19d01dd07be73b8e25051239420c9c193001201bc12a81ee83270024037819304ab095422283a3001201bc747828906f111161d18e3084ab471412a8005088909c6328833084ab0c9c1d68271026604dc8478254888b0d3c22283ff01cd11161ff800900de018c5548abd0cba07ec7604007800e146207bc00701ed03f600380fc8873001cb91417d800e05f2071c00701c50c260038308885b001c22241a7800e069a212c00717650fde0038b56879f001c5d843cb800e1dc21dfc0070b390ee6003868e876f001c83643b5800e1c321d7c0070de10e9e003899c874b001c5bc4397800e10921c8c0071c890e3e00392c0870b001c8d84383800e566a1bbc00707950dd6003869086df001c350436d800e552a0c0c00703010dae003906281d3001c0744367800e29521adc00722a10d4e003916e868f001c7fc4341800e3f2a198c0070bc9009600380248653001c268859109c65972191c5810e590ab615682a68643002474b806e85f705840b2804d1ac509a6134806e85f32bb40308a4885db078473642e39eea3b147808d7b12b60b460478d04857b078c736428580120a12156c00900de097424094a703161a1413d8edd1da613b46ee42ab9b32363c2768d28854f3c5c6f484ed1e210a366398c7d04fa30c2142c98b00dd0a0e6bb860c81bb0a0c50f80dd09da3462141c27f050a264a12dccb3051633ba12bc009063651d2113cdff1e9a0bd47bb42199e3e35c413e8ef882770acc09d4215929a379a0f9c7d500dd07be1d187d4833f0e8c3ac4195a0de35541cb8d7905e6350a0c1c60f168103767788d5a819f19dc03740218042037406788dd013a2c5c48240dd81ba0184067936f238623e206ec19500c2033c01081ef033e060c0f980dd18e223220f9c1ef036b018446b418380c2060a0cfc1ef019e0184010819f0307235c2d4835100de06d40f08182833f07bc067806103e6235c0cf88c883e707bc06e922312b903760fa81f701b907be03091ad21e223e20e5cfb7226a5e1a0dac061036a488c47c41b580c207d40fb90f111ae1c740d2834b06be5a520cfc06122ca067a0d7c54500dd))))) (q (q (q (ReplayFast.packedGroup 6 0x5d60ba95668607286404e89c085c7005c0f342db85b635d216ec33509c90b6e48f908b066a41da168cc8d05e6319a02fc05f06b2020202fc05900bd0a8e00482a32d3e470c54b42a38e5600248b28356853f09b41634299802e01840e5844f09de45345284261804e00840b28eef1e6a406c0a584ff0bb6009211fc4fb0dbd066e0cd89dd0956127c601411182260434656410982220422079cd11023603ca11dc73f01a508e67538de905ee3c5a0e6c303029a0bfc0e6422f9d6637cc17b8f4883d3145c6df8dce817b3acc7a482f31e4100d601a800910b613b44078789017a01848888bd883cb321c63782f3194d009e1528026824b11842294027804e1a9c117812500123a2c019c01703c1009e019802705320c0417f82c68067049401986ab1ee500ce00480cf06ae0a7c796829905460c7c17140318fea37ca013c03303ca07a401880cf045e00241ab86ab0d4e0a6414f82a3002e002418f81e3020e135c013403383d20a7c0bb40278066009c9a08d16806708e4130823b05b61f943f087c5205a00cc1788fad0bd63862019c0331d4d08ee11d82f11dae08fc67042619ae63bec6788f5f1eb608fca5a41e583d200c4117829f002e00240bb813903c907a60f4822f002e00248cb42399e863acc6b68ef519de0b446c541e980621a9c067800906ae131c00480310d4e0a6400b822f03d2078c11c94f3007e3bbcb0092f284731a9c3558299053e0a8c11c8cd91d26392c4cc8d3c83d3085401884d724ca041c13080cf00120d5c18f86ab045e0a6414f82a3002e0b740f0823905b61f943f087c5205a07a472088571a690b7635380cf00120d5c09784c684c30024117829f002e098416e8139053e38c216ec1e31c61098635586a7042a0a6414f82a3002e002416e84d724ca098216ec1e3198a38b470f8d2b04722662130c0cf00120d5c18f86ab0d4e0a6414f82a3020e135c7538033205a1f8416e81cb0b863b4c76b83fd19c100ce42b82610c863532018c36f00620024092822f072a3fc4067800906ae0c7c117812505320a7c151801703c214740b28e431a6e3a042758857006617dc3ec87c5204e256c0f483c51d0e08ac1f896d2872b005c0f08e548063049414f8031079a3ab2018c29f024a033c0048357063e08bc14c82a3002e0e546a48ea31bb2023c42b80310fb640b43c387e11c4e0f0c05a806105b90e560928395024a385a1e6cf1d05e237ba1e1c10703c90dbe092829f27b50c461b782ca81a7034c75c83111ec10b5e8438e30845f0024067822f05ad0e561788f58845f033c0048419042a08bc06782990012008400b8357034a0d2c3928eed0c5a079a1c3c2c1078508be067829900420024117838b06020b1c10a8eed05d20d5a117c021071605fc11783872f2a0e921c3c0cf069b00241ab431185ee37e20d1ce551a6e042c6cf4125802e00241ca8125054a0572092c395079a072c18881a3024a0d3415289da824b0a942528124869b0e541888017054a0d320d1c1a305320024201810305960e1c067835688070e540d180cf0a710e561e681cb0622068c24c800908060e54255849d1fae171224ec395093a12ac1e680610622271a1cac3cd00c20c441ca8403079a072c0308017093e2ac491a8a4e88070f340308311002e100c25384a9153d129e18883cd002e100c03089ca8807002425584a70b710f3618880170012100c1e6950f095615421e6c4030012068c18882150552033c3328021002e0f32332c009093212ac24e8a151ff648d406d89d705862702201c009002e068c18882a5019e2f2c5098403094a2f1c91a8538879b2a4c1ab83cd06fd0c4618881cb0cca068c14c8009019e005c1ab862d089d0c4633281a30932196400b8009019e2f7c35a86230d9a0c42332c2990346002406783570c5a14e424e8381004200241ab82a9042a0f3414c862d059603e423a866500c2470c5eb4665951e072c5254539854a00240108357055208541e682f903962f348e18bce879b0d4c3b241a38d3e1a7415280cf0d02196400b8009079a05741bf8abf15262af455885390e12072c24f8891089e272c87380f503461d5a1e6c0090cb2199424e84a50cd22f3c1e68bcc8cd30d5c03081cb138a498c524466580120d5c23a8665024a2f1a332c4ab0cca01840e589c724c6292a332c009079a2f5a30ec1cb152510661c383568803448488841cba156072a143cc3f188e0a1c6114395802e272a1b7c3070591072e30e836f072a072c030839518e2459455d439580c2005c55b978722661ff41ca836500c2005c8b28abe86df18741b78061002e4594200436f81520dbc63880612c1d0dbe1568c7102e201841c9801707d20dbc4e792792ac62a8c4008419221a55dc556436f8cca0d7c010836e8c3b19a430e866a8cd319a41af866b80c2005c3328a848cd31bdc8cc839306ad19960b88ff2894319c425092e4886f10bc4608659086d198600b88048cbf1a7cac0451d83c2389a084d0e51a2204246b442bf8ca2095210ecb8f00c22a120d1c36323822a1203fc07f01d71474606407f81d601fc26880f50cce07c415a81a3071e0afc21683410ac215bc10e83510cbe11ba0d1c0c303465aaa075c4d103e203d433380eb0036068c1db40eb80fe1a4c07580f504aa07561c582c481d7134407a866703e206941c380eb0859) (q (ReplayFast.packedGroup 6 0xc02d8855099a404c1e8936f0242076401d805f06462a2c3d28bc480bf404c01d8855020e005c0368e73199a128c02f8a8f08ea1e945eb400380b64cbc2938855099a404c1e8936f0242076400b912b02ce01847398add036e018485f80031511059e030844321e22a1a076c0490b5902065de80611535016e0b381c904063f3c02d8121020e133400b80ed0526015c040801525e2092c14081131d5637b417b82f11e6e075478d42819d8e381417b82f11f1607547a9424b861643146dc81d5a38240920b3c1c9054a016c26680170502092c0ea8167097e33aa0eac01700b6072415281210502022412181d4849708ac0448f311b6a3e2478281670c7e090c1288ee710f23e1a101c1c9019b005c15280cd050107267e7805b099a005c08380ed0742015a079cc7318f209fc64b405b8242005c02d82a502b603340e484cd10261acc35b82c1057602246588478819b0334079405b820e080c24384cd002e016c7e792f28407133400b8203024207241258017020e002c0ad836b279e1524b1f86a52b21080e023820286d706f42a7808886b717542e485d6849704840e282bb02b6003c00584cd002e1ad435986310c6a0d6c29242038082016a0ecc1d92755048620f812080bf10cc2c6805e8243047409081070406092c9b7836b1489092e1b78121020e133400b81dd20263944125817125fa2a421b7c121020e4dbc1b5c3d102bd04861e88121040611d2090c1210406041c1e8832303ba2152191caa100c22f0a090c12104060f44220428f952a09569b783728243005c26681208407005ca35815a8243038425183f1020e01b46818121297a36d20dbcaaf09462a72001c70f000617f444d811b228d057e14780fe82b709542c683d102b6495c101415b823a0a0412a84cd07a2005c0ad82b1063a0c8c75d815f03f605445328a59137605640db415f802e28dca1086de82b7047414082550b1a005c275816522da021c0ad8dd5197a07ec461411d899a0f4400b90eb02ca1b7c08e815f0861080e00b932904050c8e00b83232126181c81e96068647005c51b899702ca052ca1c42038dbe0594101428180120c7400b8255099a0f4487581650dbe28da12ac58d099a005c2d087cf06460a942ce847308de4064b0485671d320a042a0825485030594004831d05010c8e3e78bf508a211ca18bc2b90d610a060438f6319e63d943d68dfa84eb31a464b828918f10956215842123ea14d48974203863a28da0d1c37f138105be1bf8a8a80b3016400c41118346044468581191b3904460899714821332d472a8d9f021e3342080c3230cba271207fc39306de13ba079c203047901ce260869f00e60dea05fc0bf1a0604440b78cb6817f0424079407381f209d403980ff0c961a7c08182b7013602fc2fc938281ff005c39185cb2ace012492040bf84aa130400b90eb097602fc35986b504ee1c742c7864922d24dc466f407380e609b434f84c103ea069c18b86f3020603e407f85230012077426085be81ff040415b82b303ea130434f826d00e6069c18b837704d2002408180f90eba005c2d48931091e15749c18637050200f41b581dd00d2333412580fe86ef026c0fa801906eb060474f436b8012077472842818982005c87585b7050211e449a8f851f1a361c4d48cfe834f0fac0d34317874a0cc431a86b0834f18c498040738012040c15982b701f21a7c0fa838303ba130410a81a700120c7423c8073062d0c8e4e689cf0646277213ac4c10d3e026c13a86b3052b149414a427589821a7c1bb82b701f2040404d801704d209d41b58375078a09dc5ba871d0b1e59043a48523201a1f7a1e2c69f0707130435943778c0a198a1bac1f52552163437284330a520fac302847101c6013c1e7436b83ea011cb57836b0b1a0dd41bb903307050dee24a84930a464df20d4c1a90aae0fcc020850306f6090412784031e8e102c2ab83f30082140c0d4837b0482093c20197731e860f1479f440b8aae0fcc020850303520dec120824f19de100e201825b1a0d100ebb984031b2e04547758fa71dbe3e82201c28b1b26363c14583cd998e354a1e2ccc71dc10e766b0827f1b2d0e661bd83a30aae06a41c6cd3d1d1e0a2c72f437b8aae06a41cc41ab984a31dc64541a98e7e0fcc0058503035206acabf86b90dbe1234293838d0a4a0dea1c6c1f3074642f21bdd23b074628ca0b7d0e502dd06ae39f85090b221b7a0d4c5570e7e06a40f983f3008255fc27086bb0c1240f4281837b071a06ac1a5438d83e60e4c2708327075a090412786b505762d346d083791d1a3dc471b437b83e61384353839d064e0e320d4d7730aae140c2b0856f03521cfc48f957f05fa11c435384d106f607cc1cec1ab2bb60eb21bdc017286613820d5c39d146506a61e283f3001a002c1e68333035613841bd825703510f362ab8a09074658c21e2c5570786005c0c181e1066658c21e1c1a5030509c630a8270872b0934bb7436f80c229441ca836f217e17c21cac06114a20e4c8e1844e86df1d445688061072613bc52881e103ba005c85f85f121e2290c374838106de086c366915d0b32509c440868121a2593c26d872f025218344af436f80c20e4c2778a5121e2290c0f08017217e17c429e858b070228fc1b7840b04d218e41749431287611fa1b7ca510cb61ff21acc49b1f3d) (ReplayFast.packedGroup 6 0x108426981e3189d082e614827d18f100d62718c2118a6317c61a808f0069076e61c8c9905ea320a0ecc4c90ace14a42ad851f08de11c4211842109220a820b6c4e32d3105ae0278047184230646298c4b0482093c6228c4118b2035608a8ede80d70764004806b02da005c105406b82d601ac004848101aa05b40b581d900a200241d182fd2876076c3028211096a5dcc228821f289a062c342827d054d087e00484e10b2e55c42e8420b800a1bac55480b1139507660b680d5074601ac6bd416d80d605ac76d800882d7192c06a806b001205ac1d180b90b4a09dc302819882d705b432580090c0a09dca35816a839331b4637857283333a5c31484e081cf28dc0a5899681ab0354325800901ce09dc3008605033213840d3c32d02d1067669d8d2b05e634c20ccc0d50c96002407382770c0a01ac24b40e781aa192c0e497790202002c33780e702db01ac19041018636037206ac00901aa01ac76d40e78422002206ac0e701aa01ac14240e7801238fc028977d09c10356004831b08a101ae004806b0c3203549e38df480d70024ab380d500d6184c000406b801201ac07380d5278e180413b864b1be9039e9e380d501ce01140c3810081cf01ac18d800905fa098cab393c701aa16ac0b683ff278e4dfc0028df70602040419e817d0bf221ac073416d85de37da080cdf500110356080802706ba4f1c06a8ebe820303541d1802706ba4f1c16b40d581aa574c0d340a18c0250ec98e907705f9027e302804b0419017600b805d07520ffc050805d15a2027c5a28003002e0eac066835f02da0df4080416d8012027c18d80170b1e44c40b5816c82030024ab3818b02020664b2c850f264a36320ccc6cb240208a2080c101139902860018009020e559c02e8ad10316027c18d8b45002e1b440668ecd0a3211440ce409f80ba2b4400182570012005c04f80a107ea000c00483ff2acd028617e95ae813f000c004801722fe559c0af91551252163c0018017014207641d581990e6e027c5a4405d8006002400b81db2ace082c02e82571d2d01760ed80030012559c105805d002e3a5c0048393002e087c01d89f5063605ac28c819d0467192c3028276843f1834004405d8006005c0af81bd0c0a095c02e858b22da41aa02ec15f00120e4c01d89f50636146402e420b802e4d220ccc64b033107ae0f58df4840b1194ab342038d56017a0fbd36f00d107ae26f93c71db50766004871b0b12017a0eac3812b8500e671e80388393160c00441c186f2393a0b1c163077106fe0fa8270836f019c10c41a78a0e009a0ccc4f1001105f61c09445068e0d142a982e90661059e0fb86bd066102de13f80b682b708d44ba40cdac9227d41ec805e810f033426080ff020e01841c9800302b6021c0b38aaa810f03fc03984c10072041c03083930006005c0438aa102cf001c26a4087820e01b42548d031ee6021c259824d02bf3b6c105415b819a1cac07f81070ea2057c003c4c10206001a066c00304de056c07f81070726059c0ee80cd007203fc030800302fa2a64bc18a4882fb00e407f80610726000c0be8aa10b8606ec1b281c082fb127c74580612bee1eec6ae86251d090336066815a82cf056c0b380cd82fa03fc01c80610726000c0cc832315562a1c03680cd2ab5066601c80610006005caf9847d01fe018420e83bd00da033479f417d80c207aa0b3c061034a05f40b38ab882fb03fc0d2803900c20e4c0018167064629dc55541678dd203fc0838003002e163c0dd871d2ace0b4c3a486c3200e0d7c1a2900d1d2d056e01c80ff00c2000c54d8aaf14ee2a9201cc06102b600e436990bf155d00e68b6857509a648cc07f8003002e3e3424f803882b7134c91980ff00c2000c00b8aab0da62acc24f8f8c82430ef41ac40ff8ea24354090815b17ce03fa0adc4d921d601841c98003002e47dc91995f305f2170c3128f9f09361b1c525412180c2000c00b815b139a48cc09089dd2be6005c1c992330b72000c0308953138904861c992330b72163c03088af0006005c29e81bf02fa048420289bb12fa1a6410f863104b21abc24680ce82b7018400181991389048e34b81a682430e5c08ec3670e950336553810b0629017e391823c80b7086c1ad8ea9074a0814044403980c20b6455540078d3e0dea001c0070072000c266805b023a27048f782b080b7001c01c8003099a0f444e68a1b0562076485489e0800f163492b83d100720a3c02d8039000e42fc01d400784aa00e402d805f02e21ba42c69257239a29ec46e8007151e4dbc1e885a902b6511c366962b02de21fc440917121a2151c853405f8b1a495c01c936f07a216a402f803b237e0dfc522405f8b1a495c01c83d109fa42fc02dc05b00064dbc2c683d1147a495c221405b8072000c9b784cd00b628744e782b103b21b2c8cf89e280b716a41e8936f0b1a495c1a48039a6de13341e8839300c2016c221803901fe05c4860823280b70f449b786e9007224f407f403997ce00e4030800326de16341e88017139a273c37490bf13ba14f4bb4848d2c56166444090d10e5e19644af94190b9500e69b7800307a200e40918061002e273445789cf02be03341c793bf00c222bc1c9835f06c617a41da82e70c7100e6030936f07a2005c01c81d701fe016c85585cf1511016e9b783d10072075c86a80fe8007))) (q (ReplayFast.packedGroup 6 0x7840b441fb865a034c19381f303f605a2177cc8518da0bc461d42e585a22012170c45f009212ba16fc061010e2aec22384ee823b005c2c7811c830b14f42c5801704d218e41748184805f00bc03088ee85b7035479c42d9a78e37048f442d18ac22592162c6d70db20cc2160d08b067e41da06cc5710aca15ac2b0833d01b10af619685248563010420a429f84d208d213cc2b30279018e00b861d089d0016031800504f228f2060c1290182031c21642998d020f82149c1cb00c217d2137c01715222e345ec809d04dd0a3e126831c84e30c94ae141fb802e078450381fb1585029e00b80a704e2072c22784ef26f617c20fdc52705f5029e0308069014e07ea142cc49186e0bd46304283865e060a0edc32d05ca076a116c0dd0469065e359968d098a43f20c8c01700120bb41418191008a005c0048b4683230a0c0cb802704223cb40c8816509d614047628ee50fe23dbc116889283230a0c0c881970bf6186c013826d079508460138218832f06441568283004e3d44af486bf1e1e1d120c4c189032e15320c4c1891489064611a8191106e3d4414180270421064600b800926de08d414186230d8617ec499903d183e0af411a8c1f02a2002414c819085073afc004801705da0f4c0048017029a2012077ca9714f603bc522426587160a7a0c8c01707d2099452240a7880206440534271802e09c2140c21d157e43c45494271952e2a449bd8a9284df065c1378aef1f6e3f8c907426fa242446a11fc01715260a8c54a4227844e08fc1458d56847f08fc68e4211842257a2132c061002e2bc495c87a084230cb483981b682430b4464040d5a1b6012c1ce8d971b0e06a4bb982650242363c10885ff1b2635ec1ca8241079a32ca025c28b04fa3e5478a81a91f52035402596cf0361035614597731f42084440385ff1f4e3de41ca82411a0e0354775412180960482132c8070a320486b678652819b0184875808700e6033455d8aa3155a048455a42618da2062a11fcd7905ea35ba11bc24f0a2907fe2b981c905ee30ea0fdc01715e2291494a85f0830306a42ab81bc82c3058439f8739004200cc080818303f6059436c86d7039e18c4127838504da06020fdc31d020304040b0418182c21cfc13782188293328c63f828918dd00ce0b082ad088a1cfc3a0871b002e00840b284e30db21b5c18e838104360524838803307862012019c0330eb105260a4814702960c6427985310849058611f801700421b7c27f81fb063a086c11a8f351dde07cc1c0802704d2136c2ed8261058a1a7c0b08181140e0e1c0828369025612da0fec181063107ee00483990dbe0e8c1c984e309d64c8c849823f004208d479a8eef04e20114838835d0c1e051c0a5843f020e128419484d10dba4c7435c823703f60b6c29d86b30d6e0fbc15d840f240507ee61f8c4718aa07fc0fd81fd05be09941e3427180120e641d181c1073634f211bc149046d09be01087390e7e09bc3598165062204ac18e86af0c6209241c282c9086a5dd2137c73f0e72008434c8693070a0592131cb3100c2298a12bc83b180d092e0f881f50111068e7e9875f0c8a0d4a03bc07703464dbc50e423d86e627020d1c23d138101de4eb89c100ee2c5c50c4077943a1ba4ab68a030b52068c03b81ba847b1d44111423589c20d32114c041167903f607e86f4843f011c319420b8e3a13920edc2830685076698e834a83633d7417a8e1a83573bec6f482f51e2d018e00b806282ab005cab381f30306078c22a952882a7001450e8061139d04be32886450111047e47a806112e103ce07f89ce814714f42c594310d7a42042b64005814603cc002801703ce437c2e281cb162e2702079c0f30bd203cc08f801721e20c0a08fc0f305c2047c87889d6823f1c4c05181cb0a962702079c0050147005c3a8806380c6272a03bc0770cde000c4e081b1246616e40019567002e055468f816524ca12d497890eb1afa080c65783fd290d01de00189c10362559c5098587246616e42c780170e961c1c38e85e9032e309c08f89dd21d6590429e8467142a080c764815307fa5d22037c18b171900d601a84e313ea01bcbb9829d00ed01be01a806f0146013c65840a3806a5dcc01a860b09c627d40f884e71dda178a037c12f00de03cc64a80a281e704bc079803508261ada079c12f09c600d44fa85290a56147c22e842903560d4407982431a5a14b431041ab806a138c15289f4825f00d431b87ce81e7138c63980f307be082a051c4e3006a27d403bc5670ab618ea037d7730069014e4a7810f00a61ef43ed403583b201bc0208035082a0e540d5403583e2076403780410a52147c82f842103b60a4403b8c73004e33b400b8c2f006901de2b5856709d201dc09780a3004900d600481e70069076e00485290a3e01bc82f8421189e04e4981406f843e01bc28f8529084e17fc2118c2f03b2084428a8909191101be28f85290846109c355851f0a52109c19d821f185e07640de806f09d2139c17781da80df139c2ff862f00dd087e28f8529084e17fc21181f10452009c148821e845318dc28a421f8d5218bc2b440359842316c6298449006907660ec85290a3e087c0048bf509ea17fc213807d2acd087e02385290a3e087c21386372ddd087e294851f20be108409a81d9008e559c14e81f10ad613a41db85290a3e) (q (ReplayFast.packedGroup 6 0xf049e381088097004400b81e7016e012c14e93c70781012e01b8cd918c6004471882d71cda05dc0a6831d060208ac71b805504261f343e180d500960f0206ac03719b2009c21d8e8e816f005c0f380371dde0594839860f1f5613ac14e843f230638c40b488930a023a1201bc03701aa02dc0908e6c816f00dc05b8d7a81ab00dc05b8d7b001200f406a8557278e048c0aa854f2ace3bbc265826082ab035400493c70022049e09983c08247004478b8fa904fe3d2206ac0d5007e002206ac03701aa040675f90731ea103560358465001200dc286873f046a2314648832b01aa555c0ba40d582660eb201bc1012bce00dc00483a3021100fe0088e5901aa39fa01bc101006e00fcaf38123026605da091c101006e049c00882ff2bb904260088e4b021238c201bc1012bce00fc00882e31c9637447188037063a08ac12382531cbe38dc746827b0245042613d8e5e82030404084831c82471844a6e92a281df004407741098022042201fc011007e040418e810980120e54240403fa0e6042418e824d024200fc0b082f0807f00fc288412182660b8a084c01100120e8c1ca8e4b2b1a0702080c011049a03be2408210816f004405280b70422029405b8011090102de02080a501be002414780b681bf105405040b780223cb4780827d004e08647bc905f1eea02dc3e787691edd02de7bc85e70c7e08ac1218ee50c22056c05b83f1087e40d43f840dd849a083a06ac0111cb224fc68a40a1802203547a383131ad902160d5865304fa1932025c73f0a1a0282019c6850a36045415540118066475c0088009009600cc156801704460a040198223002209b4042800900960ab414880270042005c06e8a97100a05fc1c586e905a205340d091b507a609bc18e82c504363a0a06ec03304460044004804b04da0ab40138021002e03743f98abb100a05fc1c580de81bb00cc111801104da002402582ad004e008400b80dd26f620140bf838b1506037e16881a105aa0b1206ec0330022002400b8363087a004402582ad004e0a5ca4890ed0af212648058488810b02140b080110096059404286d70db20a44013819102e5021602580110066009c004801705c900ce008804b055a0a440138009006605942c9808502c21d1438c95e905e10216008801700120bb2019c017002200240f08e6d0066005c008800900960784156825d05fe0c148cc829327d203ba019c0110012005c0f080328097004414f4033852205da011cca703920bdc61e40118066004428580330352008c2414033802200ca011c011004600ce0258182804700cc0118164806700440f987410e7e06a40088183065a459406e85fb0d6e0bbc042803281bb00440d480230e7e060c196832722ca57f43a0809700421b840b686b900660214a5486b3056a43f406481fc810b00440c1813709a2131462e90fc806700440c18333012e0b74ab381530c5600cc0aa8c5d08c500ce0088183002e1acc15d876303c60422011c09705ba004401084e300661cfc36c86d70e82060c19683270666008ca0c8521169210947768543032e1152011c09701ae008c2d64033802207ca011d68d037e4b9a008c011123e01ac01180972116116c236846b057a0b745a480850a1a15cc06e85050066324206ec0110046247c04b82dd21160af4042834f0dbd0216035845b08da2d2423593c7221e05940914023810a037c01181a902d6098476c4023810a008c11a832d07a5008e04280df002212d4042806b0ce2008c0cc823508ee1b72011c01100d603742c88235065a021425a819509a204042b1802302410406008810101ba138c035891f08ae021411a832d064e0654268819f096a067427d8198833b01ac2c88671221e067436e419f828e374c13c830e833b5e5411a4195810a08d419383ad002e077a06ec011096a021436f8198810b00441d18085096a065418d8ef701ba0af436f8261175e0f6c0ce41958022021425a83a3050e0044035859109c6021425a83a30202192c0ed8343006605a2042c31b010905ae008806b0352189cb654101866a1cec11a4085845a0cb40088451074605da008c011045a0c6c00880df0469004600881a9090600440d4832d010a0e8c0808176810b025c00881a9069e0c9c1968021075a02140c980c9026e47a43598933056a0c22042c60f07a500461968011010a026c15d816b032a04a41d1860f107906562e0860f03d10216008832d010a05ae0cf8194810b00441968123012e05ac19a8333008a0d545a5860f1e6a05942c8911703460e8c042814108c62e9caf5408584a602120d1c0110c5105ae008832d02d6068c1d18195012e47a430741a38022069a0b5c011065a048e41e83a303d100460258009002208dc35782bb009600441d1800902d61604091416b80960c6c0084123801204c41c64011809600241968327075a048c11385770a321abc35b82bb0022005c4508fbb03bd00460048139056a0042091c2d90261012e19a81fb0522012c0918feb164207ca091c1fb052207cc02581fb05225dcc19a8333064e00845908d1b0c0a068c33080a680970cb40fd82f300960a4425a841508a201040b581f30e8618143258021106e0cc4142812321f9012e17a81fb05220bcc0258e5e85eb07ec9108d3d05e70b8c00b840680ff078403f81e683f707ec13442f1802e) (ReplayFast.packedGroup 6 0x140af4173800a22120b6c0051b0105ae0028d7c82cb00147c24161800a3cba0adc0051ce10556002874c82a700143a5414f800a3e220a6c0051d9d05160028e0a825700147374125800a324a091c00518a104860028f32821300147984101800a32ba079c0051ac903be0028cea81d3001467440e5800a361a06fc00519fd03660028f9881ab00146dd4001800a002416d800500120ac400040cd8516019a063c28900cd030600281ea817b001430f8d7e817300147b340b7800a3ce205acbc1013a2a2a053c0051ce502460028ca080e300147be4053800a2fe2028c005060e0c34b03402f800a029c03586591d2e37d404b908b22ca01c4028807b2ace035c1aa86190092113401784d9284201cc35a842b0d0203345948b2b165e0394596402f800a014474b80a71bea1864226956700f601c4035802f026e04ac029402f800a098c74b8df5012e035c02486190d6a00fc215869f005d014e0028e97014e37d430c809701ae0124ab38053028101ee00280a71bea192c2fc82771d2e422c03880510d4a559c04b835500f61cf438e8ca1009602d4048402fa98e00bc0308a5c816b422c32580d9066e197c881407b800a37dc19b82cf0599014600280711d2e37d4845864b03ea01442fc861b06620ba40484051800a37d415982b51d2e029c35a807b00a217b426b82e080e300146fa8e97014e01c4355821b04b201ee09a807a80e300140538e971bea025c325808f06aa510405a82b50d6a09240388a36816b001474b8df52116510404780d9014e05f430c8dc4811f001404740a7800a0a9474b8df51942012c04780a181b20b02048c00508a2023e9e480552df9022e02e936f047a01840794089800a0222042c3f10e6901c62fd816680cf00147ca4063800a3a5a02fc00503a1015600284451d2e015400284451be9015602280550cea061a02ac6010c9609dc22d846d03ea18f404b932307ee038c27380051942001402283390971014e00286a70d5604d4028cf851e7236ec7c88f9703da33fa025c005193900fe0028f8c806f00146fa4031800a097c6d4402d800a39d2015c00509bd009e00b95670006009c0f38010805300143a34027800a017c00285cb2ace000c002803d0001008e0028e7a802f001402f4011800a07ba005c2db000b002c01180170372009c002803700223cb47bc8cf700563c02011c00b0046005c00480050022014418e4023807e00b40a8801700160024002802100463cb418e8029006208bc17f814d0182073201fc005001603bc0168151002e0024010803f063a012c1808221029e0db2016c02d002e05fc0058009000a008418e805301de031c0258307044203a4094834080970044025405380160024016831d002e001400880518482012e1c586c0805b00b401fc017000a06e40088f010016009c7bc803719ee00ae01580f51b6500b6011800b004e0024002803700220084796831d045637cc77a8cef1e8e059479a84eb00520a74065907306da02f475981451fe200b421d8f3f0f820ecc4bf876707f636b40958f40805300dc002800b19de004477a8027020e06dc6b68241049e023c0148ee11e86022c05a402b8122014a011c01723ae088a00bc00b0012005c0118a4500560ab49b782928057002c00480170046018c1ab8441238645942774023801600240e58017047e0ab453d8063004e46b454b95f12a4a188c42693790b61005e00b8069004646b411a4023802e4594034401780c2002c00482a3002e1104156919115c1005e0058009000a005c1f4400b8046002c01f84b501dd002e025818300560cbc011805503e60014008803f051a30cc24092c501be002ca0e84c501f2199a01fc023014100ae011804b03e6028439f80508047008c015803f0aae019c038864d024609fc0d84071809600fc02a80470b5e08240c1801104e1019e015804b03e600fc2ab97731a36015402385af00460b440c1801103560c947d19165014d00fe011803e805701541ae402380aa012c00b802317e6169c0f08c628047012c0f9873f0e864f1c02a81830e3a0014008823b00e208e4a53828307be008c04c941d08f6019c0428129026e232c117827b1b4a3b4c6ee809100560fec20d878c810b012c0f993c70e7e0b5a033c04b03e64f1c39f801104723b7413d822e8047008c05b857280ab012c0f981830e3a165402a8067278e116c39f808504760a0c0119077016f07fc652408580aa019c02581f30e7e4f1c00280c903061c745a590730dc6079483b406780aa012c0f981830e3a2c842ab803e80ab015402581f3002219d40334055800a012c0f981830e3a00dc008801701420a3461981a9096a0144197812500fe050a028c0110109012e0028051000a08d4025806b0326028416c8054809708d405c8671009600149e380c9002204241cf83a3016e040483986e303b102e601f800500961564104404b8142004424080df03525dcc25a862703161a14153827d04c23662002c0370022008402580d5024200241cf80b90902037c05081a92ee612d4302865900d60ebc313818b00660012090c2e301ab0044725804b1a7a0354004827d0381035601b8cd9009634f472f811526de054a038c03719c2330c17b8d088097012c02a804b0012151483883a3017202dc2ab93c700e2098409140b7924600fa02ac0090022)))) (q (q (ReplayFast.packedGroup 6 0x21dc67a8f271dc65a1c7b6402780d6009c018804908d617b430183df0a7e167c06b809501320174017852f07ce1024084864f096209da017c06b004e00c423595670bda0f7c29f805d116e1edc245802e80bb01ac01380310bda11ac26b80d4808f06f40308ab0806300c4013806b016a014426b81e900f6017a018c02700d601dc018805700be024c2a7807a8063009c102806a804f01ac013804700ba04c4243806701d2017403b8031021e02da013c02700bb076403581a9006a01740a781e900a103a6077827f01d107a602f93d50915076626881a980d6053c910802a80d7002c03581948213157c32383670b4502c610d80c680d702c4035810109ae0424028814f206a02d2080d017027902c605880510c6e031a058c0b507e200d481a807a815b1654105815480d701dc03580f301de040412d82d3015a02c4033815102131174355810881ab01dc05b80df029e043c10f80d4821313240d4805081e707640f48109022e03ca0f4c11b281d07660778d03023204020add0eb13e9044609f811100ed04ee09d82b3169a01da016c0a702b60fe401640b5816a06a2086c4d700a1022e1f2805080ef022c086936f00ee01844e789cb02ea31c486f81d8821b4dbc206807680e71504028404195f2010408681191b5901063cd8dbc800f01cc0208007011101fe35882bb03250006000807e831300040c44077800201da08fc001023d079e000844283cb000410e41e38002113a0aec00102b9078600084ee83bf000423a41dd80020fa20edc0010881076600085c48157000405541d18002281a0e6c00113d5072e00081e2839300040f041c1800207720dfc001151d06f60008bd28373000453d41b7800225220d7c001128906b60008b88834300044a3418b80022a4a0a8c001151904a60008a9481f3000454b40e380022912068c00115c1020e0008b9280834e0c00384c100061a7c039819300821ed41f2854121b25c22020c0730d3e07c402082c9048a0542020c003000e01cc0c9869f098207c402380fd003603e40684007800e4e0c02086a5098212ec028800321d6592402e4041a7061a94260855d091e0fb42c7812909760dec875812d00824b5c128825303163afa020c4c127061a941bd800328b204a4096855d091e0fb425d80830082038a0c5c25304a240241e9416782ce0f4a003c001098216dc291800716b20ec2094c5bf0b7a148c4db40ed84b2031a071c07302bd028601a82a50a860cc40b380350d7606bc05083c90dbd028639a8182806b00d4235977300c500d601a9773002d00d601a80030092117cbb9808901da04a40c586b101c606940d080a101ee174c20b80f50282071c11282cc81c70004071418b8002022404a82bf034a038a094c03501da5dcc04a8003031604a4000808903c2069415f929a83175dcc00840ed806a02540764149837a11ac05940e383c2004201ac0352ee600ba01ad773002e00d4235845f029e182c01580970a86038a01ac46b029206dc271803520650526235845908d215ccbb9814882ef000454b809d17c1017e02f842b00a105be0008a8100c22e2a0b2c0011009058e2f0857f04d20e040cf85e505d2016cb044151aa8a337c30d85ff06610206010818a80a300040b185c300a201840408165154205443ae95b882cb46b4040416382ca01440309676810302040b1805082cb02040288061154647440b2408180a201840b78a7d010201440b281bb01fe056616980b681030004028806102de29f40bb815915420e0403883650b86001c040417780a216a40bb416fa1e20142034c38b00e1014600080510b522a2c03491ad26de000402885a902dd014600081591516014458b85c2833b0004724417782ca018420e416582ca06e48b2817682cb00040b285c282ef00040ac816318e2170a0b1c061154505660008bc100c22a7a0a8c0010102170c000806102a256e455141518002018454f857b23e62c4c53e4081810201848f78a9c810300042e180030002020429e858b0b76075c2dc84e300c22a642c281510ffa225cab181592c8e29f40bb90a71545056629e858b0d86443c835804d206a08540ce415182a20562040c0010a7a162c2dd81d70b7243ac24c8061284241f41dd86c30c0e000c4569035010221249af8163154502060408061153210bc2c287fd103e225cab1844b2c8e19642ef8a7c8103000404041758002079a0b2c001162505160b884a516aa4d3208ac1570f5206b2063c0b90183000418e40b58d560172028c0010169012e028830d060e012a050c0170c7a0222048c14505ee0362047c00101fe0b7c22140538002014a035c0b7022a039202ec16501be0fec01f4055818208cc017400580020012004c00107d200040dc8052800301740008008809701547a84009801200dc063804b0122018c04780a100d5053e01780c7816e031c0a6400182ea00245fa8000817b02f40a74005800a384a0dec0050495039e00280e6836f001413a412f800a04ba0d9c005092d06c6002820282fb00140be4057800a015a02dc00500b506be00285c6835700142c441a9800a1c020d3c005035d02ce00280b283470014103419f800a18e20cec005036506660028484832f00142f94195800a3b6a0c9c005037906460028512831700141c84183800a5bf20bbc005071105d6002946a82bf) (q (ReplayFast.packedGroup 6 0x5a037c60300dd01ce02780030256019410a86ab04620124021815f01da0acc07d4065802e02240248064809f182c0278077017201cc05280768173000c118407380ee182c0278073170a056a03bc60b00ee037405c407780ce035c065812f000201da06bc7cf00ce013c305823100fa043406686b7054204f2064c10702510026004803880af015c065402f816a127c05f4005800a00ba019c005006502fe00281be817b00140c540bb800a2aea05ac00502a102be00280f8815b001455f40ab800a038a054c27300a101ce039853d01d102760238139014d011e2518046800b0954002409784d2022200ec26b29ad003e00e800f29ae02ca046c26900a1022e136865680131b3406c4005800a0024b4f8038810f181430b40098012078c911808680f701ec0b240878012088c0f14047895a011a037c45d04610106053806f0082046c03b4083811211ac0af4081ac860782037ccab199201dc08c8cd08083010403b4065812e535a030c38100a3031c028806503ca02ec3f9806100de002c040808318e202fc0bf821b071605940e88571022e3a0ca3086d7058a3bb4132406f80ca01440f280b5017a00e405491c302f5019e09b802280cb01440f281b90afa027405f81c903120b0c06d806700de022c0b7814502620194320406f8372019c02881e5013a072403784ad014d01be0dc806700a2079404e80bf0586036c3d0884f216606240e4857d222a04ca033c05103ca06e404e80bf00ce01440f281b9013a02fc161810d01ae03840b74051800e05bc02890eb014a0f8c046806d033a14f42c580030192127c217936f0106024c374930d00be031c340882900d30e2c3444051800e05bc00180c9011a127c217936f0106024c030808703721dbc03480af00e602941dd8b75022a2094028862300dd014635a829900a10236003816f000603249b78083012603fc09581b90b0e023403084dd02ae02b403985bf16ea049401c81890b3620d48c3408d825643aa037c0610dd200e4055808c80c32a0c030806e8117022cacc413f854a005a09ec03100ee03d40e44107820e4ce209dc1070df1041608381048273041c0e54137820e05d209ac107038101de0a18076826704fc03b4131828201da086c10d00ed01f603e80768197032c03b412f89a201da096c13700ed04ae26c8076825304e403b4127826a01da03cc07900ed03d607a8076824b075c03b407580ea01da078c0f100ed030e0618076824304cc03b411f825a01da034c58700d1045e0058196800b027400241098016069a080c01f005103be00581ba81d70fc41eb40e987e20f72028c42100a1035e25e805081ab104402840d188260142067c3c900a1033631b805080fb01f402840c9835a018453f40bf8bde0342041c4cf010502f60d7806111a902ee0da81a0816b06dc03088d8815b126c21b40058b520012052c4d300a1024e38387090072024600584c280ff002c0b14063817e00c609e80768057005c00fc0cf0017007c01881530e3a002c0d5802a8017002c00fc0270562018c33a801e8083332481881171a5d007eab3801f01260104031407b838601ea020c0b50122005c01486090082029426b807f045204f403e820c814b0244029c099002d01060488017015a007c0289035014a014c04c804080a70fe402940ad812200d499e40918126007e05e83c1017a02ec00f92210021007e05d80c9017a030c00f80cd0159007e05d80bd006202240c0977302aa024400f40cd87e6004205ec6750176009c01e8187278e00da05dc38d036602d61588026813f04ec076407b838a071c1a0403382a212ac0c540318066164c2ca814f13ea01ec04d809f0062014402083f9014b05ac066816080830484066816c806301ec0a780330136009c020858f013e0e3409681930932158403e803103920c5c0e9409f806616540a7802700824884093409b829e02662488026808300cc2ca9567001500ce2c98595029e01ec2c7855d0e7a026403b95670136014403b89f50932010435a9307092218dc04f8033033501060ca82bb0081026e25684a902b902660a7807b0ac2026405280950c0a065424c813d0202026c318817d052902960c8814e8133053c32a8027012b093405c40938266009a03dc07b01260294005409380f6029401382b100c501ee2ca80e500f6559a048c135004d01ee0138135007d014e05e813903b100e601c805303ed01a605782572c75014e01c85a9013a014c01c85a9013a07740ed403980f600e48b281e6807301ec03481db00722dbc094407b80d2076cb02812880d300e486f8a87025208040f38363071604aa01cc12900d2024401c81c1020e01ea01cc09100d2075c8e081a500ee036ca4e817303be079c09480030072021c55580510a7a162c24f806d1732017c414409180d20724931817480d304a408f8a8700d207240ba817f0122079c0fc836302ca0e2c0c7856f01262af409280eb2b4e14ca049c027077e031a048c0692f2e0722034ca8702524dbc0f3808706c601a40ce407b81fe47440f3404b84da012a035c6310c6a059c073406782e2077493c807680bf44cc829930b03190176048814c809704bc0af808900ba017c16482cb0112012c154405fa8b21524157405d811217642ee85d3004e0e92018c5370a4e0d442488420805f02ec3c2876d204e) (ReplayFast.packedGroup 5 0xdd2001c07900ea0484059811f009609341218061006e0c3c05480030049012e0af814f0119012618f8ff6808f01fc0284043830a0142020c31f014500de0ea8050806b03bc0284031833e0142016d1c100a10076174805080070b9c02840018046000c09b8000803302dc072810b034500461288016800304bc00180190002009c00880350392031c016807c8003006407a801d281600040a7401d803a03d4013807500f200c4059807b026500c607a80c3024205e407b802503e200da00ec0f50022006435b814f003a1954031401d8d6e021c0a74019854a0062008c01101360a92008c019003a00c40138121002100c604c8018803b014c00cc0cb00ee11ca00ac06500e6031c0188015009e00640248017054a03ac066401981d2033200ac0c7009e012c0328073003a1c7c0188015003200340508084803300c405880c7009e012c032801d058e0b34021826b21d60b3438f82c7008e155400c80fd008203c404e80ce808f0124079813c802b02c4063804f0096019400e82c70e3e0b34018804304d6005402b804d0aaa006407e80f1026a404c02080cf008e029a02bc04f00b901062aa801901e204e4a6b8370802b013c025806500e602c400e82c70e3e0b340638031008609ac0068057010a41f400a85912232148c0e881c92552010408280ca80af052c0a383a70631010e021949504a60164073850100d500c603286b4803b0e2c058806500e6013c00e806f056e031c0188043292a03a482686b100fa11ac09a81108063013c03782b700ca03b401880572b9500c6032804f002e00c40af401d8162019402780c7003a022404182b700ae018a044c04f003a03b40328073012e0adc0448062812f03b4039815f01130124042c231019900c614d82b700c500760328073009e010c00e815f056e02141188031026a5c4a042c04f027e00760328073009e012c00e846b0d62094c04284f709f23afa042c253018a032c23581490086138c03283a70612021421c912f026a048a042c2eb0a860cc200ec04300ca01cc118945900fa0074164403180fa00c2039c6032c2d019603280d101aa013c039406f81120f7c0af4065809e01bc032812d025206c4039c0b101d90196027819900e603ac10a806480e70214039806f0272025c02483d50276040c07d40858086025a037c04f033202e4027806f0092010c04f406f810a013c03780650462181c0698ebf253201bc00b8127060203b205cc04f017201240af40b980de022204fc1b1013d025e0378064810b01340378085009e025a032c04f03320192042c04d010a013c05c845f04621734af48168817301340378077809e))) (q (ReplayFast.packedGroup 4 0x249b78005015a000c00790f1008d0016000800b000600d40488011021200ac135800529ae011402481828023000404887190202007c001800f0c1204740e78631018d0036008801300020034063872b26de01c41b18361043607340f0858502fe55a49d380bb0dce010418c401380220034004936f015a0d8c038401180060044011838b027100460118003016e0d7c09a80010006068c00c810f0226037c01f803d042e029400980c8801b004400680c680230564001400d8002000c007808d00c2003400e805a801b01840184009800616a403340058002006c00694d68007008c0018027000a4dbc00481c9006a004403080428023000401c8267011e00ec78480aa800b00040018027000a0084008812501ea4dbc00a93dd0072007c00b8177016a15e4928924f21620b4200bd3dd0072007c87887f324a202ec2b7857105a20b14349808a802b02f487880ac802307249b7801101fe42ac0f04011815e56a4055400981ea00b2002c00900061a640138015003e00a435786b31bca18c430d812d09d603046bd8f790fe20012004d3230011000e06381210252005c00180110d61000e00f801700064dbc08f803925364a241af86cd277e0204057401780021a6403c8075024202cc10d8095002e00ac0af82b900aa09ac1d280250de6) (q (ReplayFast.packedGroup 1 0x16cc2da936f015e024c05a842f0dd24c3434095690076017c4148069018d001e003800b80ce000a004c001000a000c0198007005d001600680390002) (ReplayFast.packedGroup 0 0x18023026a002c0008009007e02940018005004601b400380bf07c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40240 : (runProg 6 (evenMask 217) (s40240,get4 s40240 0) p40240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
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
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4165 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h26 h30 h60 h64 h76 h78 h87 h88 h90 h91 h120 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u28 := (R u60 (R u26 (R u12 Z1429 12) 26) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u12 Z2252 12) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s40240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z906,Z4812,Z906,Z906⟩,⟨(R Z1858 u44 44),Z5837,(R Z1858 u44 44),(R Z1858 u44 44)⟩,⟨(R u113 Z2553 113),(R Z7255 u28 28),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3859,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1101,(R Z5141 u78 78),Z1101,Z1101⟩,⟨Z2017,(R Z6496 u28 28),Z2017,Z2017⟩,⟨Z2787,(R Z7377 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u87 Z345 87),Z4192,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u91 Z1388 91),Z5291,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2201,(R (R Z6868 u64 64) u128 128),Z2201,Z2201⟩,⟨(R u60 (R (R Z3076 u28 28) u44 44) 60),(R (R (R Z7596 u28 28) u64 64) u128 128),(R u60 (R (R Z3076 u28 28) u44 44) 60),(R u60 (R (R Z3076 u28 28) u44 44) 60)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z4613,(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5501,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u45 Z2335 45),(R Z7004 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3372,(R Z7777 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z970 91),Z4870,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1884,(R Z6038 u16 16),Z1884,Z1884⟩,⟨Z2626,(R (R Z7295 u16 16) u88 88),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1140,(R Z5163 u78 78),Z1140,Z1140⟩,⟨Z2054,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2054,Z2054⟩,⟨(R u87 Z2828 87),(R Z7414 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R Z377 u16 16),Z4276,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1477,Z5326,Z1477,Z1477⟩,⟨(R u107 Z2227 107),Z6910,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u109 Z3145 109),(R (R (R Z7642 u64 64) u88 88) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4685,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1657,Z5726,Z1657,Z1657⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3434,(R (R Z7829 u64 64) u128 128),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1017,(R Z5058 u78 78),Z1017,Z1017⟩,⟨Z1953,(R Z6238 u16 16),Z1953,Z1953⟩,⟨(R u49 Z2692 49),(R Z7325 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z276,Z4044,Z276,Z276⟩,⟨(R u87 Z1193 87),(R Z5192 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u120 Z2083 120),Z6762,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨Z2942,(R Z7449 u28 28),Z2942,Z2942⟩⟩,⟨⟨(R Z404 u88 88),Z4363,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1513,Z5411,Z1513,Z1513⟩,⟨(R u107 Z2273 107),(R Z6934 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3203,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R Z749 u16 16),(R Z4758 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1744,Z5756,Z1744,Z1744⟩,⟨(R u49 Z2490 49),(R Z7175 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1064 u23 23),(R Z5082 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1983,(R Z6288 u16 16),Z1983,Z1983⟩,⟨(R Z2757 u56 56),(R (R Z7344 u16 16) u30 30),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z309,(R Z4156 u78 78),Z309,Z309⟩,⟨(R Z1227 u56 56),Z5258,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z6792 u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R (R Z2996 u90 90) u124 124),(R (R (R Z7511 u64 64) u88 88) u128 128),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R (R (R Z506 u76 76) u78 78) u90 90),Z4556,(R (R (R Z506 u76 76) u78 78) u90 90),(R (R (R Z506 u76 76) u78 78) u90 90)⟩,⟨Z1575,Z5472,Z1575,Z1575⟩,⟨(R u109 Z2317 109),(R (R Z6970 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3261 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4782,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1784,Z5782,Z1784,Z1784⟩,⟨(R u113 Z2519 113),(R Z7217 u28 28),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3633,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z930 u90 90),Z4853,(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1866,Z5845,Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R Z7263 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3863,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1108,(R Z5147 u78 78),Z1108,Z1108⟩,⟨Z2026,(R (R Z6534 u28 28) u30 30),Z2026,Z2026⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z7386 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z354,Z4220,Z354,Z354⟩,⟨(R u91 Z1394 91),Z5301,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2205,(R (R Z6883 u64 64) u128 128),Z2205,Z2205⟩,⟨(R u45 Z3108 45),(R Z7603 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R (R u12 Z589 12) u28 28) u44 44),Z4624,(R (R (R u12 Z589 12) u28 28) u44 44),(R (R (R u12 Z589 12) u28 28) u44 44)⟩,⟨Z1614,Z5709,Z1614,Z1614⟩,⟨(R u45 Z2339 45),(R (R Z7015 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3380,(R Z7783 u30 30),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3683,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z982 91),Z4878,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1888,(R Z6066 u30 30),Z1888,Z1888⟩,⟨(R u60 Z2643 60),(R Z7302 u16 16),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z256,Z3886,Z256,Z256⟩,⟨(R Z1144 u88 88),(R Z5167 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2062,Z6713,Z2062,Z2062⟩,⟨(R u120 Z2872 120),(R (R Z7424 u28 28) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z381,Z4312,Z381,Z381⟩,⟨Z1495,Z5373,Z1495,Z1495⟩,⟨(R u107 Z2232 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3153,(R (R Z7648 u28 28) u88 88),Z3153,Z3153⟩⟩,⟨⟨(R u109 Z664 109),Z4692,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R Z1674 u128 128),Z5732,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨Z2435,(R (R Z7109 u30 30) u88 88),Z2435,Z2435⟩,⟨Z3451,(R (R Z7851 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3737,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1024,(R Z5065 u78 78),Z1024,Z1024⟩,⟨Z1962,(R Z6252 u16 16),Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z7330 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z286,(R Z4122 u78 78),Z286,Z286⟩,⟨(R (R u87 Z1197 87) u88 88),Z5203,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u120 Z2087 120),(R (R Z6767 u16 16) u88 88),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u26 Z2953 26),(R Z7456 u30 30),(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R u65 Z437 65),Z4515,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1517,Z5456,Z1517,Z1517⟩,⟨(R u45 Z2299 45),Z6940,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3207 u128 128),(R (R (R Z7687 u64 64) u88 88) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z758,(R Z4762 u78 78),Z758,Z758⟩,⟨Z1768,Z5762,Z1768,Z1768⟩,⟨(R u113 Z2506 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3799,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u87 Z1070 87),(R Z5091 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1987,(R Z6314 u30 30),Z1987,Z1987⟩,⟨(R u120 Z2764 120),(R (R Z7356 u16 16) u28 28),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z328,(R Z4165 u78 78),Z328,Z328⟩,⟨(R u91 Z1293 91),Z5266,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6809 u30 30),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4569,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5479,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2323 109),(R Z6976 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3318,(R Z7744 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4791,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1819 107),Z5801,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2525 49),(R (R Z7226 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z934 u90 90),Z4859,(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1875,Z5856,Z1875,Z1875⟩,⟨(R u49 Z2579 49),Z7276,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3873,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1126,(R Z5151 u78 78),Z1126,Z1126⟩,⟨Z2044,(R (R (R Z6568 u28 28) u64 64) u128 128),Z2044,Z2044⟩,⟨(R u120 Z2816 120),(R Z7395 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z360,Z4233,Z360,Z360⟩,⟨(R u91 Z1408 91),Z5312,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u43 Z2218 43),Z6895,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u45 Z3119 45),(R (R Z7617 u64 64) u128 128),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u45 Z622 45),Z4645,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u87 Z1618 87),Z5715,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2360 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3390,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3694,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z993,Z4888,Z993,Z993⟩,⟨(R u45 Z1905 45),(R (R Z6098 u64 64) u128 128),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2661 120),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z263,(R Z3980 u78 78),Z263,Z263⟩,⟨(R u87 Z1185 87),(R Z5173 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2075 u56 56),Z6725,(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z7432 u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z388,Z4332,Z388,Z388⟩,⟨Z1499,Z5377,Z1499,Z1499⟩,⟨(R u107 Z2236 107),(R Z6921 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7654 u30 30) u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4704,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1678,Z5741,Z1678,Z1678⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R Z7135 u28 28),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3456⟩⟩,⟨⟨⟨Z87,Z3760,Z87,Z87⟩,⟨Z1031,(R Z5071 u78 78),Z1031,Z1031⟩,⟨Z1969,(R (R Z6260 u16 16) u30 30),Z1969,Z1969⟩,⟨(R u113 Z2720 113),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4130 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1213,Z5212,Z1213,Z1213⟩,⟨(R u120 Z2091 120),(R Z6773 u16 16),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u60 (R u26 Z2962 26) 60),(R (R Z7467 u64 64) u128 128),(R u60 (R u26 Z2962 26) 60),(R u60 (R u26 Z2962 26) 60)⟩⟩,⟨⟨Z459,Z4528,Z459,Z459⟩,⟨Z1554,Z5462,Z1554,Z1554⟩,⟨(R u45 Z2309 45),(R (R Z6945 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3211,(R (R (R Z7696 u28 28) u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z775,Z4768,Z775,Z775⟩,⟨Z1772,Z5768,Z1772,Z1772⟩,⟨(R u113 Z2510 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3813,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1077,(R Z5095 u78 78),Z1077,Z1077⟩,⟨Z1991,(R Z6416 u30 30),Z1991,Z1991⟩,⟨(R u120 Z2772 120),(R (R Z7363 u16 16) u30 30),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u87 Z332 87),(R Z4170 u78 78),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u26 Z1315 26),Z5272,(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨(R Z2177 u44 44),(R (R Z6838 u64 64) u128 128),(R Z2177 u44 44),(R Z2177 u44 44)⟩,⟨(R u107 Z3037 107),(R Z7571 u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4582,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1601,Z5486,Z1601,Z1601⟩,⟨(R u109 Z2327 109),Z6988,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3327,(R Z7757 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4798,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1837,Z5810,Z1837,Z1837⟩,⟨(R u49 Z2529 49),(R Z7234 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3660,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z960 u27 27),Z4863,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1880,(R Z5966 u16 16),Z1880,Z1880⟩,⟨(R u113 Z2604 113),(R (R Z7286 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3878,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1130,(R Z5157 u78 78),Z1130,Z1130⟩,⟨Z2049,(R Z6594 u30 30),Z2049,Z2049⟩,⟨(R u120 (R u87 Z2820 87) 120),Z7406,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z369,Z4247,Z369,Z369⟩,⟨(R u91 Z1412 91),Z5320,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u43 Z2223 43),Z6904,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3137 109),(R (R Z7633 u28 28) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4656,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),Z5719,(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7036 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3395,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3710,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1001,Z4896,Z1001,Z1001⟩,⟨(R u109 Z1930 109),(R Z6198 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2678 u124 124),(R (R Z7320 u16 16) u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z270,Z4012,Z270,Z270⟩,⟨(R u87 Z1189 87),(R Z5181 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2079,(R Z6739 u30 30),Z2079,Z2079⟩,⟨(R u113 Z2921 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z397,Z4350,Z397,Z397⟩,⟨Z1506,Z5391,Z1506,Z1506⟩,⟨(R u107 Z2240 107),(R Z6928 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3191,(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),Z3191,Z3191⟩⟩,⟨⟨Z724,(R Z4751 u78 78),Z724,Z724⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5752,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2483,(R Z7143 u30 30),Z2483,Z2483⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3764,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1038 u88 88),(R Z5078 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1976,(R Z6274 u16 16),Z1976,Z1976⟩,⟨Z2734,(R (R Z7339 u16 16) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R Z299 u78 78),(R Z4147 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),Z5216,(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2095 120),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2989,Z7484,Z2989,Z2989⟩⟩,⟨⟨(R u12 Z474 12),Z4536,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨(R Z1569 u78 78),Z5466,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u109 Z2313 109),(R Z6962 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3236 u64 64),(R (R Z7722 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z813,Z4775,Z813,Z813⟩,⟨Z1779,Z5774,Z1779,Z1779⟩,⟨(R u113 Z2515 113),Z7196,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3521⟩⟩,⟨⟨⟨Z179,Z3825,Z179,Z179⟩,⟨Z1095,(R Z5101 u78 78),Z1095,Z1095⟩,⟨Z1995,(R (R Z6458 u30 30) u88 88),Z1995,Z1995⟩,⟨(R u120 Z2776 120),(R (R Z7368 u16 16) u30 30),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u87 Z336 87),(R Z4186 u78 78),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R (R u26 Z1328 26) u28 28) u30 30),Z5279,(R (R (R u26 Z1328 26) u28 28) u30 30),(R (R (R u26 Z1328 26) u28 28) u30 30)⟩,⟨Z2196,(R Z6849 u30 30),Z2196,Z2196⟩,⟨(R u107 (R u91 Z3045 91) 107),Z7584,(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u107 Z551 107),Z4592,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 Z1605 91),Z5493,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u45 Z2331 45),(R Z6999 u28 28),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3352,(R (R (R Z7765 u28 28) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z883,Z4806,Z883,Z883⟩,⟨Z1849,Z5826,Z1849,Z1849⟩,⟨(R u113 Z2549 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3619,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z921,Z4849,Z921,Z921⟩,⟨(R Z1859 u44 44),Z5838,(R Z1859 u44 44),(R Z1859 u44 44)⟩,⟨(R u113 Z2554 113),(R (R (R Z7256 u28 28) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z190,Z3860,Z190,Z190⟩,⟨Z1102,(R Z5142 u78 78),Z1102,Z1102⟩,⟨Z2018,(R Z6498 u30 30),Z2018,Z2018⟩,⟨Z2801,(R Z7381 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u87 Z346 87),Z4212,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u91 Z1389 91),Z5292,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2202,(R (R Z6873 u64 64) u128 128),Z2202,Z2202⟩,⟨(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R Z7598 u30 30),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R u12 Z567 12),Z4615,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u91 Z1610 91),Z5502,(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u45 Z2336 45),(R Z7005 u30 30),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3373,(R Z7778 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z971 91),Z4874,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1885,(R Z6040 u16 16),Z1885,Z1885⟩,⟨Z2628,(R Z7296 u16 16),Z2628,Z2628⟩⟩,⟨⟨Z244,Z3883,Z244,Z244⟩,⟨Z1141,(R Z5164 u78 78),Z1141,Z1141⟩,⟨Z2056,(R (R Z6700 u64 64) u128 128),Z2056,Z2056⟩,⟨(R u87 Z2833 87),Z7417,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z378 u16 16),Z4284,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1490 u30 30),Z5367,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2228 107),Z6911,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3147 109),(R (R (R Z7643 u28 28) u30 30) u88 88),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4687,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1663,Z5727,Z1663,Z1663⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7073 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3436,(R (R Z7832 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1018,(R Z5062 u78 78),Z1018,Z1018⟩,⟨Z1955,(R Z6244 u16 16),Z1955,Z1955⟩,⟨(R u49 Z2694 49),(R Z7326 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z277,Z4045,Z277,Z277⟩,⟨(R u87 Z1194 87),Z5193,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2084,(R (R Z6763 u64 64) u128 128),Z2084,Z2084⟩,⟨Z2946,(R Z7451 u28 28),Z2946,Z2946⟩⟩,⟨⟨(R Z405 u88 88),Z4364,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1514,Z5417,Z1514,Z1514⟩,⟨(R (R Z2294 u76 76) u124 124),(R Z6936 u28 28),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨Z3204,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z751,(R Z4759 u78 78),Z751,Z751⟩,⟨Z1754,Z5759,Z1754,Z1754⟩,⟨(R u49 Z2491 49),(R (R Z7176 u16 16) u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3489⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨(R Z1065 u23 23),(R Z5083 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1984,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1984,Z1984⟩,⟨(R Z2760 u56 56),(R Z7351 u16 16),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4158 u78 78),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1254,Z5261,Z1254,Z1254⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6794 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R Z2997 u90 90),(R Z7524 u28 28),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4560,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1576,Z5473,Z1576,Z1576⟩,⟨(R u109 Z2319 109),(R (R Z6972 u28 28) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3262 u128 128),(R (R Z7734 u28 28) u30 30),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R Z827 u78 78),Z4783,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),Z5788,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2520 113),(R Z7218 u30 30),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z931 u90 90),Z4854,(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1869,Z5846,Z1869,Z1869⟩,⟨(R u113 Z2558 113),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z194,Z3864,Z194,Z194⟩,⟨Z1111,(R Z5148 u78 78),Z1111,Z1111⟩,⟨Z2032,(R Z6554 u28 28),Z2032,Z2032⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z356,Z4224,Z356,Z356⟩,⟨(R u91 Z1395 91),Z5302,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2206,(R Z6885 u16 16),Z2206,Z2206⟩,⟨(R u45 Z3111 45),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z4628,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5710,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2356 109),Z7016,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3382,(R Z7785 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3684,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z4881,Z989,Z989⟩,⟨Z1889,(R Z6068 u30 30),Z1889,Z1889⟩,⟨(R u60 Z2648 60),(R Z7303 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z258,Z3934,Z258,Z258⟩,⟨(R Z1145 u88 88),(R Z5170 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2064,(R Z6715 u16 16),Z2064,Z2064⟩,⟨(R u120 Z2878 120),(R (R Z7425 u30 30) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z383,Z4329,Z383,Z383⟩,⟨Z1496,Z5374,Z1496,Z1496⟩,⟨(R u107 Z2233 107),(R Z6917 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3158,(R (R Z7650 u28 28) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z665 u78 78),Z4701,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1675 u88 88) u128 128),Z5733,(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7112 u88 88),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1025,(R Z5066 u78 78),Z1025,Z1025⟩,⟨Z1964,(R (R Z6254 u16 16) u28 28),Z1964,Z1964⟩,⟨(R u113 Z2714 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z289,(R Z4124 u78 78),Z289,Z289⟩,⟨(R (R u87 Z1198 87) u88 88),Z5206,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2088,(R (R Z6769 u16 16) u28 28),Z2088,Z2088⟩,⟨(R u60 Z2958 60),(R Z7457 u30 30),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u65 Z440 65),Z4516,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1518,Z5457,Z1518,Z1518⟩,⟨(R u45 Z2300 45),Z6942,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3208 u128 128),(R (R Z7688 u28 28) u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z772,(R Z4763 u78 78),Z772,Z772⟩,⟨Z1769,Z5763,Z1769,Z1769⟩,⟨(R u113 Z2507 113),(R Z7181 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3800,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 Z1071 87),(R Z5092 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1988,(R Z6316 u30 30),Z1988,Z1988⟩,⟨Z2769,(R (R Z7360 u16 16) u28 28),Z2769,Z2769⟩⟩,⟨⟨(R u87 Z329 87),(R Z4166 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u91 Z1296 91),Z5268,(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2155,(R (R Z6820 u30 30) u88 88),Z2155,Z2155⟩,⟨(R u60 (R u43 Z3007 43) 60),(R (R Z7563 u64 64) u128 128),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u90 90),Z4570,(R (R (R Z511 u76 76) u78 78) u90 90),(R (R (R Z511 u76 76) u78 78) u90 90)⟩,⟨(R (R Z1598 u23 23) u27 27),Z5480,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u109 Z2324 109),(R Z6980 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3319,(R (R (R Z7747 u28 28) u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4793,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1827 107),Z5805,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2526 49),(R (R Z7228 u28 28) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4860,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1876,Z5862,Z1876,Z1876⟩,⟨(R u49 Z2588 49),(R (R Z7277 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3874,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1127,(R Z5152 u78 78),Z1127,Z1127⟩,⟨Z2046,(R Z6569 u30 30),Z2046,Z2046⟩,⟨(R u120 (R u87 Z2817 87) 120),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z363,Z4234,Z363,Z363⟩,⟨(R u91 Z1409 91),Z5316,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u43 Z2219 43),(R (R Z6900 u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨(R u45 Z3121 45),Z7628,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u45 Z625 45),Z4647,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1625,Z5716,Z1625,Z1625⟩,⟨(R u109 Z2361 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3392,(R Z7792 u30 30),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3696,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z995,Z4889,Z995,Z995⟩,⟨(R u109 Z1918 109),(R (R Z6100 u64 64) u128 128),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2666 120),(R Z7307 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z267,Z3984,Z267,Z267⟩,⟨(R u87 Z1186 87),(R Z5176 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2076,(R (R Z6730 u64 64) u128 128),Z2076,Z2076⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R (R Z7433 u64 64) u88 88) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨Z390,Z4336,Z390,Z390⟩,⟨Z1500,Z5384,Z1500,Z1500⟩,⟨(R u107 Z2237 107),(R (R Z6923 u16 16) u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7655 u30 30) u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4706,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5742,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2476,(R (R (R Z7136 u28 28) u64 64) u128 128),Z2476,Z2476⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3761,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1035,(R Z5072 u78 78),Z1035,Z1035⟩,⟨Z1972,(R Z6266 u16 16),Z1972,Z1972⟩,⟨(R u113 Z2725 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z296,(R Z4132 u78 78),Z296,Z296⟩,⟨Z1215,Z5213,Z1215,Z1215⟩,⟨(R u120 Z2092 120),(R Z6774 u16 16),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u26 Z2964 26),(R (R Z7473 u64 64) u128 128),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u26 Z465 26),Z4530,(R u26 Z465 26),(R u26 Z465 26)⟩,⟨Z1560,Z5463,Z1560,Z1560⟩,⟨(R u45 Z2310 45),(R (R Z6958 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3232 u64 64),(R Z7699 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z776,Z4769,Z776,Z776⟩,⟨Z1774,Z5769,Z1774,Z1774⟩,⟨(R u113 Z2511 113),(R Z7192 u28 28),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3506⟩⟩,⟨⟨⟨Z164,Z3816,Z164,Z164⟩,⟨(R u87 Z1082 87),(R Z5096 u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1992,(R (R Z6446 u64 64) u128 128),Z1992,Z1992⟩,⟨(R u120 Z2773 120),(R (R Z7364 u16 16) u30 30),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z333,(R Z4172 u78 78),Z333,Z333⟩,⟨(R u26 Z1316 26),Z5275,(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨(R Z2178 u44 44),(R (R Z6839 u28 28) u30 30),(R Z2178 u44 44),(R Z2178 u44 44)⟩,⟨(R u107 (R u91 Z3041 91) 107),(R Z7576 u88 88),(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4584,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1602,Z5487,Z1602,Z1602⟩,⟨(R u109 Z2328 109),(R (R Z6991 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3328,(R (R (R Z7758 u28 28) u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4802,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1840,Z5816,Z1840,Z1840⟩,⟨(R u49 Z2530 49),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3671,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 (R u87 Z967 87) 91),Z4866,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1881,Z5972,Z1881,Z1881⟩,⟨(R u113 Z2605 113),(R (R Z7289 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3879,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z5158 u78 78),Z1131,Z1131⟩,⟨Z2050,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2050,Z2050⟩,⟨(R u120 Z2821 120),(R (R Z7410 u64 64) u128 128),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z372,Z4248,Z372,Z372⟩,⟨(R u91 Z1444 91),Z5321,(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u43 Z2224 43),(R Z6905 u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3139 109),(R (R Z7634 u30 30) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z633 45),Z4668,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),Z5720,(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7044 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3399,(R (R Z7814 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1002,Z4897,Z1002,Z1002⟩,⟨(R u109 Z1931 109),(R (R Z6230 u64 64) u128 128),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2681,(R Z7321 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z271,Z4016,Z271,Z271⟩,⟨(R u87 Z1190 87),(R Z5182 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2080,(R (R Z6747 u64 64) u128 128),Z2080,Z2080⟩,⟨(R u113 Z2924 113),(R (R Z7444 u28 28) u30 30),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4352,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1507,Z5403,Z1507,Z1507⟩,⟨(R u107 Z2241 107),(R Z6930 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3193,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R Z746 u16 16),(R Z4752 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1731,Z5753,Z1731,Z1731⟩,⟨(R Z2484 u128 128),(R (R (R Z7144 u30 30) u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3765,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1040 u88 88),(R Z5079 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1979,(R Z6278 u16 16),Z1979,Z1979⟩,⟨Z2751,(R (R Z7340 u16 16) u88 88),Z2751,Z2751⟩⟩,⟨⟨Z300,(R Z4148 u78 78),Z300,Z300⟩,⟨(R (R Z1224 u23 23) u56 56),Z5217,(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2097,Z6779,Z2097,Z2097⟩,⟨(R Z2993 u124 124),(R (R Z7485 u64 64) u128 128),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u26 (R u12 Z475 12) 26),Z4548,(R u26 (R u12 Z475 12) 26),(R u26 (R u12 Z475 12) 26)⟩,⟨(R (R Z1570 u78 78) u90 90),Z5467,(R (R Z1570 u78 78) u90 90),(R (R Z1570 u78 78) u90 90)⟩,⟨(R u109 Z2314 109),Z6964,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3237,(R (R Z7726 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z823,Z4776,Z823,Z823⟩,⟨Z1780,Z5777,Z1780,Z1780⟩,⟨(R u113 Z2516 113),Z7200,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3524⟩⟩,⟨⟨⟨Z180,Z3830,Z180,Z180⟩,⟨Z1096,(R Z5138 u78 78),Z1096,Z1096⟩,⟨Z1996,(R (R Z6460 u30 30) u88 88),Z1996,Z1996⟩,⟨Z2778,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u87 Z340 87),(R Z4187 u78 78),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R (R u26 Z1330 26) u28 28) u30 30),Z5283,(R (R (R u26 Z1330 26) u28 28) u30 30),(R (R (R u26 Z1330 26) u28 28) u30 30)⟩,⟨Z2197,(R Z6850 u30 30),Z2197,Z2197⟩,⟨(R u60 Z3054 60),(R (R Z7587 u64 64) u128 128),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z4596,(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u87 Z1606 87),Z5494,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2332 45),(R (R (R Z7000 u28 28) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3353,(R (R (R Z7768 u28 28) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u26 Z894 26),Z4807,(R u26 Z894 26),(R u26 Z894 26)⟩,⟨Z1850,Z5827,Z1850,Z1850⟩,⟨(R u113 Z2550 113),(R (R Z7248 u28 28) u30 30),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3620,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z922,Z4850,Z922,Z922⟩,⟨(R Z1861 u44 44),Z5841,(R Z1861 u44 44),(R Z1861 u44 44)⟩,⟨(R u113 Z2555 113),(R Z7259 u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3861,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1105,(R Z5143 u78 78),Z1105,Z1105⟩,⟨Z2020,(R (R Z6530 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2804,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨Z348,Z4214,Z348,Z348⟩,⟨(R u91 Z1390 91),Z5293,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2203,(R (R Z6877 u64 64) u128 128),Z2203,Z2203⟩,⟨(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R Z7599 u30 30),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3078 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4616,(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u91 Z1611 91),Z5508,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u45 Z2337 45),(R Z7007 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3375,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 (R u87 Z979 87) 91),Z4875,(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1886,(R Z6062 u28 28),Z1886,Z1886⟩,⟨(R u60 Z2636 60),(R (R Z7298 u16 16) u30 30),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z247,Z3884,Z247,Z247⟩,⟨(R Z1142 u88 88),(R Z5165 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2058,(R (R Z6710 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u120 Z2867 120),Z7419,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4288,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1493,Z5368,Z1493,Z1493⟩,⟨(R u107 Z2229 107),Z6913,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3150 109),(R (R Z7644 u28 28) u88 88),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4688,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1672 u88 88),Z5730,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R Z7081 u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3437,(R (R Z7842 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3733,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1019,(R Z5063 u78 78),Z1019,Z1019⟩,⟨Z1956,(R (R Z6246 u16 16) u88 88),Z1956,Z1956⟩,⟨(R u113 Z2708 113),(R Z7327 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z4047,Z283,Z283⟩,⟨(R (R u87 Z1195 87) u88 88),Z5197,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2085 120),(R Z6764 u16 16),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u60 Z2949 60),(R (R (R Z7452 u28 28) u64 64) u128 128),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z406,Z4513,Z406,Z406⟩,⟨Z1515,Z5454,Z1515,Z1515⟩,⟨(R u45 Z2297 45),(R Z6937 u30 30),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3205 u128 128),(R Z7683 u88 88),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z752,(R Z4760 u78 78),Z752,Z752⟩,⟨Z1755,Z5760,Z1755,Z1755⟩,⟨(R u49 Z2495 49),(R Z7177 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3491⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1067,(R Z5086 u78 78),Z1067,Z1067⟩,⟨Z1985,Z6296,Z1985,Z1985⟩,⟨(R u120 Z2762 120),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z323 u23 23),(R Z4160 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R Z1280 u27 27),Z5262,(R Z1280 u27 27),(R Z1280 u27 27)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6801,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z2998 u90 90) u124 124),(R (R (R Z7530 u28 28) u64 64) u128 128),(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u90 90),Z4564,(R (R (R Z508 u76 76) u78 78) u90 90),(R (R (R Z508 u76 76) u78 78) u90 90)⟩,⟨Z1582,Z5475,Z1582,Z1582⟩,⟨(R u109 Z2321 109),(R (R Z6973 u30 30) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3263,(R (R Z7739 u28 28) u30 30),Z3263,Z3263⟩⟩,⟨⟨(R Z828 u76 76),Z4784,(R Z828 u76 76),(R Z828 u76 76)⟩,⟨(R u107 Z1815 107),Z5790,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),Z7221,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3639,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,Z4857,Z932,Z932⟩,⟨Z1870,Z5852,Z1870,Z1870⟩,⟨Z2575,(R (R Z7271 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z195 1),Z3866,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1114,(R Z5149 u78 78),Z1114,Z1114⟩,⟨Z2038,(R Z6564 u28 28),Z2038,Z2038⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R (R Z7391 u16 16) u64 64) u128 128),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z357,Z4228,Z357,Z357⟩,⟨(R u91 Z1397 91),Z5305,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u43 Z2216 43),(R Z6889 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3113 45),(R (R Z7611 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),Z4632,(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44)⟩,⟨(R u91 (R u87 Z1616 87) 91),Z5711,(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2357 109),Z7020,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3385,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z990,Z4882,Z990,Z990⟩,⟨Z1890,Z6073,Z1890,Z1890⟩,⟨(R Z2651 u56 56),(R Z7304 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z261,Z3954,Z261,Z261⟩,⟨Z1146,(R Z5171 u78 78),Z1146,Z1146⟩,⟨Z2067,(R Z6719 u88 88),Z2067,Z2067⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z7428 u88 88),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨Z384,Z4330,Z384,Z384⟩,⟨Z1497,Z5375,Z1497,Z1497⟩,⟨(R u107 Z2234 107),(R Z6919 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3179 u64 64),(R (R (R (R Z7651 u28 28) u64 64) u88 88) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4702,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R (R Z1676 u88 88) u128 128),Z5736,(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R (R Z2457 u16 16) u44 44),(R (R (R Z7117 u64 64) u88 88) u128 128),(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3758,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1029,(R Z5067 u78 78),Z1029,Z1029⟩,⟨Z1965,(R (R Z6257 u16 16) u30 30),Z1965,Z1965⟩,⟨(R u113 Z2718 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z292,(R Z4126 u78 78),Z292,Z292⟩,⟨(R (R u87 Z1199 87) u88 88),Z5207,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u120 Z2089 120),(R (R Z6770 u16 16) u30 30),(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u60 (R u26 Z2959 26) 60),(R Z7459 u30 30),(R u60 (R u26 Z2959 26) 60),(R u60 (R u26 Z2959 26) 60)⟩⟩,⟨⟨(R u65 Z449 65),Z4520,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1547,Z5458,Z1547,Z1547⟩,⟨(R u45 Z2301 45),Z6943,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3209,(R Z7693 u28 28),Z3209,Z3209⟩⟩,⟨⟨Z773,(R Z4766 u78 78),Z773,Z773⟩,⟨Z1770,Z5766,Z1770,Z1770⟩,⟨(R u113 Z2508 113),(R Z7184 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3810,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1072 87),(R Z5093 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1989,(R (R Z6346 u64 64) u128 128),Z1989,Z1989⟩,⟨Z2770,(R (R (R (R Z7361 u16 16) u28 28) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨Z330,(R Z4167 u78 78),Z330,Z330⟩,⟨Z1299,Z5269,Z1299,Z1299⟩,⟨Z2175,(R Z6824 u88 88),Z2175,Z2175⟩,⟨(R u43 Z3011 43),(R (R Z7568 u28 28) u88 88),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z512,Z4571,Z512,Z512⟩,⟨(R u91 Z1599 91),Z5481,(R u91 Z1599 91),(R u91 Z1599 91)⟩,⟨(R u109 Z2325 109),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3322,(R Z7751 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4794,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1828 107),Z5806,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2527 49),(R (R Z7229 u30 30) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3654,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z958 u23 23) u27 27),Z4861,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1877,Z5868,Z1877,Z1877⟩,⟨(R u113 Z2602 113),Z7279,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3875,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1128,(R Z5155 u78 78),Z1128,Z1128⟩,⟨Z2047,(R Z6577 u30 30),Z2047,Z2047⟩,⟨(R u120 Z2818 120),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z365,Z4235,Z365,Z365⟩,⟨(R u91 Z1410 91),Z5317,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u43 Z2221 43),(R Z6901 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u45 Z3124 45),(R (R Z7629 u64 64) u128 128),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨(R u45 Z627 45),Z4648,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),Z5717,(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u109 Z2363 109),Z7032,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3393,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3707,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z996,Z4892,Z996,Z996⟩,⟨(R u109 Z1924 109),(R Z6170 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u120 Z2667 120),(R (R Z7308 u16 16) u88 88),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z268,Z3992,Z268,Z268⟩,⟨(R u87 Z1187 87),(R Z5177 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2077,(R Z6732 u16 16),Z2077,Z2077⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R Z7434 u28 28),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z392,Z4340,Z392,Z392⟩,⟨Z1501,Z5385,Z1501,Z1501⟩,⟨(R u107 Z2238 107),(R Z6925 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7656 u30 30) u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z696 u30 30),Z4708,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5745,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2479,(R Z7139 u30 30),Z2479,Z2479⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1036 u88 88),(R Z5073 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1973,(R Z6268 u16 16),Z1973,Z1973⟩,⟨(R u113 Z2726 113),(R (R Z7337 u16 16) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4145 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1218,Z5214,Z1218,Z1218⟩,⟨Z2093,(R Z6775 u16 16),Z2093,Z2093⟩,⟨(R u26 Z2965 26),(R (R Z7478 u64 64) u128 128),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨(R u26 (R u12 Z471 12) 26),Z4532,(R u26 (R u12 Z471 12) 26),(R u26 (R u12 Z471 12) 26)⟩,⟨(R (R Z1566 u78 78) u90 90),Z5464,(R (R Z1566 u78 78) u90 90),(R (R Z1566 u78 78) u90 90)⟩,⟨(R u45 Z2311 45),(R Z6959 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3234 u64 64),(R Z7703 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z811,Z4773,Z811,Z811⟩,⟨Z1775,Z5772,Z1775,Z1775⟩,⟨(R u113 Z2512 113),(R Z7193 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3517⟩⟩,⟨⟨⟨Z173,Z3817,Z173,Z173⟩,⟨(R u87 Z1083 87),(R Z5097 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1993,(R (R Z6448 u64 64) u128 128),Z1993,Z1993⟩,⟨(R u120 Z2774 120),(R (R Z7365 u16 16) u30 30),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4182 u78 78),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u26 Z1317 26),Z5276,(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨(R Z2179 u44 44),(R Z6841 u28 28),(R Z2179 u44 44),(R Z2179 u44 44)⟩,⟨(R u107 Z3042 107),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u43 Z525 43),Z4586,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5488,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨Z2329,(R Z6993 u28 28),Z2329,Z2329⟩,⟨Z3339,(R (R (R Z7762 u28 28) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4803,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1841,Z5822,Z1841,Z1841⟩,⟨(R u49 Z2531 49),(R Z7238 u28 28),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u87 Z968 87),Z4867,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1882,Z5976,Z1882,Z1882⟩,⟨(R u113 Z2616 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3880,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1138,(R Z5159 u78 78),Z1138,Z1138⟩,⟨Z2051,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2051,Z2051⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7411 u88 88),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4252,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R (R Z1465 u76 76) u90 90) u124 124),Z5322,(R (R (R Z1465 u76 76) u90 90) u124 124),(R (R (R Z1465 u76 76) u90 90) u124 124)⟩,⟨(R (R u43 Z2225 43) u44 44),(R Z6907 u28 28),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,⟨(R u109 Z3141 109),(R Z7637 u88 88),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u45 Z634 45),Z4672,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1652,Z5723,Z1652,Z1652⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7056 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3432,Z7821,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3713,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1005,Z4903,Z1005,Z1005⟩,⟨Z1939,(R (R Z6232 u64 64) u128 128),Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R (R Z7322 u16 16) u28 28),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z272,Z4020,Z272,Z272⟩,⟨(R u87 Z1191 87),(R Z5185 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u120 Z2081 120),(R Z6755 u30 30),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u113 Z2928 113),(R Z7445 u28 28),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4361,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1509,Z5406,Z1509,Z1509⟩,⟨(R u107 Z2269 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3201,(R Z7669 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R Z747 u16 16),(R Z4753 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1742,Z5754,Z1742,Z1742⟩,⟨(R Z2485 u128 128),(R (R Z7162 u64 64) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1042,(R Z5080 u78 78),Z1042,Z1042⟩,⟨Z1981,(R Z6280 u16 16),Z1981,Z1981⟩,⟨Z2754,(R (R Z7341 u16 16) u88 88),Z2754,Z2754⟩⟩,⟨⟨Z304,(R Z4150 u78 78),Z304,Z304⟩,⟨(R (R Z1225 u23 23) u56 56),Z5220,(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6781 u88 88),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R Z2994 u90 90) u124 124),(R (R Z7488 u64 64) u128 128),(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z476 26),Z4550,(R u26 Z476 26),(R u26 Z476 26)⟩,⟨(R (R Z1571 u78 78) u90 90),Z5468,(R (R Z1571 u78 78) u90 90),(R (R Z1571 u78 78) u90 90)⟩,⟨(R u109 Z2315 109),Z6967,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3258 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4778,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1781,Z5778,Z1781,Z1781⟩,⟨(R u113 Z2517 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3525⟩⟩,⟨⟨⟨Z186,Z3854,Z186,Z186⟩,⟨Z1098,(R Z5139 u78 78),Z1098,Z1098⟩,⟨Z2006,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2006,Z2006⟩,⟨Z2780,(R Z7372 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u87 Z342 87),(R Z4188 u78 78),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R (R u26 Z1333 26) u28 28) u30 30),Z5286,(R (R (R u26 Z1333 26) u28 28) u30 30),(R (R (R u26 Z1333 26) u28 28) u30 30)⟩,⟨Z2198,(R Z6851 u30 30),Z2198,Z2198⟩,⟨(R (R u60 (R Z3073 u44 44) 60) u64 64),(R Z7593 u28 28),(R (R u60 (R Z3073 u44 44) 60) u64 64),(R (R u60 (R Z3073 u44 44) 60) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4600,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1607 87),Z5497,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2333 45),(R Z7002 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3357,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3357,Z3357⟩⟩,⟨⟨(R u26 Z900 26),Z4808,(R u26 Z900 26),(R u26 Z900 26)⟩,⟨Z1853,Z5830,Z1853,Z1853⟩,⟨(R u113 Z2551 113),(R Z7251 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3632,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z928,Z4851,Z928,Z928⟩,⟨(R Z1862 u44 44),Z5842,(R Z1862 u44 44),(R Z1862 u44 44)⟩,⟨(R u113 Z2556 113),(R Z7261 u30 30),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3862,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1107,(R Z5146 u78 78),Z1107,Z1107⟩,⟨Z2021,(R (R Z6532 u64 64) u128 128),Z2021,Z2021⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z7383 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z353,Z4216,Z353,Z353⟩,⟨(R u91 Z1391 91),Z5298,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2204,(R (R Z6880 u64 64) u128 128),Z2204,Z2204⟩,⟨Z3105,(R Z7601 u30 30),Z3105,Z3105⟩⟩,⟨⟨(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),Z4620,(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44)⟩,⟨(R u87 Z1612 87),Z5708,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2338 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3378,(R Z7782 u30 30),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z35,Z35⟩,⟨(R u91 (R u87 Z980 87) 91),Z4877,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1887,(R Z6065 u30 30),Z1887,Z1887⟩,⟨(R u60 Z2642 60),(R Z7301 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z255,Z3885,Z255,Z255⟩,⟨(R Z1143 u88 88),(R Z5166 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2060,(R (R Z6712 u64 64) u128 128),Z2060,Z2060⟩,⟨(R u120 Z2869 120),(R (R Z7422 u64 64) u128 128),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z380,Z4296,Z380,Z380⟩,⟨Z1494,Z5371,Z1494,Z1494⟩,⟨(R u107 Z2230 107),Z6915,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u109 Z3151 109),(R (R Z7645 u28 28) u88 88),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4690,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5731,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7098 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3439,(R (R Z7845 u64 64) u128 128),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3735,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R Z5064 u78 78),Z1023,Z1023⟩,⟨Z1959,(R (R Z6248 u16 16) u88 88),Z1959,Z1959⟩,⟨(R u113 Z2712 113),(R Z7328 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z285,Z4048,Z285,Z285⟩,⟨(R (R u87 Z1196 87) u88 88),Z5202,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2086,(R Z6766 u16 16),Z2086,Z2086⟩,⟨(R u60 (R u26 Z2950 26) 60),(R Z7455 u30 30),(R u60 (R u26 Z2950 26) 60),(R u60 (R u26 Z2950 26) 60)⟩⟩,⟨⟨(R u65 Z434 65),Z4514,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1516,Z5455,Z1516,Z1516⟩,⟨(R u45 Z2298 45),Z6939,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R Z3206 u128 128),(R (R (R Z7684 u64 64) u88 88) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z753,(R Z4761 u78 78),Z753,Z753⟩,⟨Z1756,Z5761,Z1756,Z1756⟩,⟨(R u49 Z2505 49),(R (R Z7178 u16 16) u28 28),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3795,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R Z1068 u23 23),(R Z5087 u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1986,(R Z6312 u28 28),Z1986,Z1986⟩,⟨(R u120 Z2763 120),(R (R (R Z7353 u16 16) u28 28) u30 30),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z324 u23 23),(R Z4164 u78 78),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u91 Z1292 91),Z5263,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6805 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2999,(R Z7533 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4568,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1588,Z5476,Z1588,Z1588⟩,⟨(R u109 Z2322 109),(R Z6975 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3317,(R (R (R (R Z7740 u28 28) u30 30) u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4788,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u107 Z1818 107),Z5795,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2523 49),Z7223,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3641,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z933 u90 90),Z4858,(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1873,Z5855,Z1873,Z1873⟩,⟨(R u49 Z2576 49),Z7272,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3868,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1121 u30 30),(R Z5150 u78 78),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2043,(R (R (R Z6566 u28 28) u64 64) u128 128),Z2043,Z2043⟩,⟨(R u120 Z2815 120),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z359,Z4232,Z359,Z359⟩,⟨(R u91 Z1407 91),Z5306,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u43 Z2217 43),(R Z6892 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u45 Z3115 45),Z7614,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z618,Z4644,Z618,Z618⟩,⟨(R u91 Z1617 91),Z5712,(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u109 Z2358 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3388,(R Z7787 u30 30),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3690,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z992,Z4887,Z992,Z992⟩,⟨(R u45 Z1892 45),(R (R Z6097 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2660 120),(R Z7305 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z262,(R Z3978 u78 78),Z262,Z262⟩,⟨(R Z1147 u88 88),(R Z5172 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2072 u56 56),(R Z6722 u30 30),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7429 u88 88),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨Z386,Z4331,Z386,Z386⟩,⟨Z1498,Z5376,Z1498,Z1498⟩,⟨(R u107 Z2235 107),(R (R Z6920 u16 16) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7653 u30 30) u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4703,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1677 u88 88) u128 128),Z5738,(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z7119 u30 30),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1030,(R Z5068 u78 78),Z1030,Z1030⟩,⟨Z1967,(R (R Z6258 u16 16) u30 30),Z1967,Z1967⟩,⟨(R u113 Z2719 113),(R (R (R Z7333 u16 16) u28 28) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4128 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1212,Z5211,Z1212,Z1212⟩,⟨Z2090,(R Z6772 u16 16),Z2090,Z2090⟩,⟨(R u60 (R u26 Z2961 26) 60),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u60 (R u26 Z2961 26) 60),(R u60 (R u26 Z2961 26) 60)⟩⟩,⟨⟨Z455,Z4524,Z455,Z455⟩,⟨Z1549,Z5459,Z1549,Z1549⟩,⟨(R u45 Z2307 45),Z6944,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R Z3210 u128 128),(R Z7695 u28 28),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z774,(R Z4767 u78 78),Z774,Z774⟩,⟨Z1771,Z5767,Z1771,Z1771⟩,⟨(R u113 Z2509 113),(R Z7186 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3501⟩⟩,⟨⟨⟨Z160,Z3811,Z160,Z160⟩,⟨Z1076,(R Z5094 u78 78),Z1076,Z1076⟩,⟨Z1990,(R (R Z6348 u64 64) u128 128),Z1990,Z1990⟩,⟨(R u120 Z2771 120),(R (R Z7362 u16 16) u30 30),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z331,(R Z4168 u78 78),Z331,Z331⟩,⟨(R Z1305 u90 90),Z5271,(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨(R Z2176 u44 44),(R (R (R Z6828 u64 64) u88 88) u128 128),(R Z2176 u44 44),(R Z2176 u44 44)⟩,⟨(R u43 Z3016 43),(R (R Z7569 u30 30) u88 88),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4572,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u87 Z1600 87),Z5482,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u109 Z2326 109),(R Z6982 u28 28),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3325,(R (R (R Z7753 u28 28) u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4797,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1833,Z5809,Z1833,Z1833⟩,⟨(R u49 Z2528 49),(R Z7232 u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3656,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z959 u23 23),Z4862,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1879,Z5953,Z1879,Z1879⟩,⟨(R u113 Z2603 113),(R (R Z7282 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3876,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,(R Z5156 u78 78),Z1129,Z1129⟩,⟨Z2048,(R Z6586 u30 30),Z2048,Z2048⟩,⟨(R u120 Z2819 120),(R Z7399 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z366,Z4236,Z366,Z366⟩,⟨(R u91 Z1411 91),Z5318,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u43 Z2222 43),Z6902,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3134 109),(R (R Z7632 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4652,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5718,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R Z2381 u78 78),(R (R Z7033 u64 64) u128 128),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3394,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3708,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z999,Z4893,Z999,Z999⟩,⟨(R u109 Z1925 109),(R Z6172 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u120 Z2673 120),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z269,Z4008,Z269,Z269⟩,⟨(R u87 Z1188 87),(R Z5178 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u120 Z2078 120),(R Z6736 u88 88),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R Z7435 u30 30),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z394,Z4344,Z394,Z394⟩,⟨Z1503,Z5390,Z1503,Z1503⟩,⟨(R u107 Z2239 107),(R Z6926 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3189,(R (R Z7658 u30 30) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4732,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5746,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R Z2482 u128 128),(R Z7141 u30 30),(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1037 u88 88),(R Z5077 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1975,(R Z6269 u16 16),Z1975,Z1975⟩,⟨Z2731,(R (R Z7338 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R Z298 u78 78),(R Z4146 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1222 u23 23),Z5215,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 Z2094 120),(R Z6777 u16 16),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2978,(R (R Z7482 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨(R u12 Z472 12),Z4534,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R (R Z1568 u78 78) u90 90),Z5465,(R (R Z1568 u78 78) u90 90),(R (R Z1568 u78 78) u90 90)⟩,⟨(R u45 Z2312 45),(R Z6961 u28 28),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3235 u64 64),(R (R (R Z7704 u30 30) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z812,Z4774,Z812,Z812⟩,⟨Z1778,Z5773,Z1778,Z1778⟩,⟨(R u113 Z2513 113),Z7195,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3519⟩⟩,⟨⟨⟨Z174,Z3818,Z174,Z174⟩,⟨Z1093,(R Z5100 u78 78),Z1093,Z1093⟩,⟨Z1994,(R (R Z6454 u28 28) u88 88),Z1994,Z1994⟩,⟨(R u120 Z2775 120),(R (R Z7366 u16 16) u30 30),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z335,(R Z4184 u78 78),Z335,Z335⟩,⟨(R u26 Z1327 26),Z5277,(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2195,(R (R (R Z6847 u28 28) u64 64) u128 128),Z2195,Z2195⟩,⟨(R u107 (R u91 Z3044 91) 107),(R Z7578 u28 28),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u43 Z530 43),Z4588,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u91 Z1604 91),Z5492,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u45 Z2330 45),(R Z6997 u28 28),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3351,(R Z7764 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4804,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1847,Z5823,Z1847,Z1847⟩,⟨(R u49 Z2532 49),(R Z7239 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3674,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u87 Z969 87),Z4868,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1883,(R Z5995 u30 30),Z1883,Z1883⟩,⟨(R u113 Z2617 113),(R Z7294 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1139,(R Z5160 u78 78),Z1139,Z1139⟩,⟨Z2053,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2053,Z2053⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7413 u28 28),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4272,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1466,Z5325,Z1466,Z1466⟩,⟨(R u107 Z2226 107),(R Z6908 u30 30),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u109 Z3143 109),(R Z7639 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z638 45),Z4676,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1654,Z5725,Z1654,Z1654⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7062 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3433,(R (R Z7822 u64 64) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3715,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1008,(R Z5057 u78 78),Z1008,Z1008⟩,⟨Z1943,(R Z6236 u16 16),Z1943,Z1943⟩,⟨(R u49 Z2688 49),(R (R Z7323 u16 16) u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z273,Z4032,Z273,Z273⟩,⟨(R u87 Z1192 87),(R Z5186 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2082,Z6758,Z2082,Z2082⟩,⟨(R u113 Z2937 113),(R Z7446 u28 28),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4362,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1510,Z5410,Z1510,Z1510⟩,⟨(R u107 Z2270 107),Z6933,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3202,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3202,Z3202⟩⟩,⟨⟨(R Z748 u16 16),(R Z4757 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1743,Z5755,Z1743,Z1743⟩,⟨(R Z2486 u128 128),(R Z7173 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3773,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1063 u23 23),(R Z5081 u78 78),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1982,(R Z6286 u16 16),Z1982,Z1982⟩,⟨(R Z2756 u56 56),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z307,(R Z4152 u78 78),Z307,Z307⟩,⟨(R (R Z1226 u23 23) u56 56),Z5221,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6788,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R (R Z2995 u90 90) u124 124),(R Z7507 u88 88),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨(R u26 Z478 26),Z4552,(R u26 Z478 26),(R u26 Z478 26)⟩,⟨Z1572,Z5471,Z1572,Z1572⟩,⟨(R u109 Z2316 109),Z6969,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3260 u128 128),(R (R Z7731 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4779,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1782,Z5781,Z1782,Z1782⟩,⟨(R u113 Z2518 113),(R Z7215 u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3528⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3858,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1099,(R Z5140 u78 78),Z1099,Z1099⟩,⟨Z2008,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2008,Z2008⟩,⟨Z2785,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u87 Z343 87),Z4191,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u91 Z1387 91),Z5287,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2200,(R (R (R Z6855 u30 30) u64 64) u128 128),Z2200,Z2200⟩,⟨(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R Z7595 u28 28),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u44 44) 60) u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z4604,(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨Z1608,Z5498,Z1608,Z1608⟩,⟨(R u45 Z2334 45),(R Z7003 u30 30),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3359,(R Z7776 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u26 Z901 26),Z4811,(R u26 Z901 26),(R u26 Z901 26)⟩,⟨Z1856,Z5831,Z1856,Z1856⟩,⟨(R u113 Z2552 113),(R Z7253 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40240 ok40240)
